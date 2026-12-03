"""Publish reviewed bilingual release announcements from GitHub Actions."""
import base64
import json
import os
import re
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import HTTPRedirectHandler, Request, build_opener


REPO = "nater1002/AI-Math-Results"
WEB = f"https://github.com/{REPO}"
API = "https://api.github.com"
TAG = re.compile(r"(ALR-[0-9]{4,})-v(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)", re.ASCII)
LANGUAGES = {"EN": ("README.md", "ANNOUNCEMENT.md"), "中文": ("README.zh-CN.md", "ANNOUNCEMENT.zh-CN.md")}


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


def request_json(path, payload=None):
    if not path.startswith("/") or path.startswith("//"):
        raise ValueError("An API path is required")
    headers = {"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
               "Accept": "application/vnd.github+json", "Content-Type": "application/json"}
    request = Request(API + path, data=json.dumps(payload).encode() if payload is not None else None,
                      headers=headers)
    try:
        with build_opener(NoRedirect()).open(request, timeout=20) as response:
            return json.load(response)
    except HTTPError as error:
        error.close()
        if error.code == 404:
            raise FileNotFoundError("GitHub returned HTTP 404") from None
        raise RuntimeError(f"GitHub returned HTTP {error.code}") from None


def graphql(query, **variables):
    response = request_json("/graphql", {"query": query, "variables": variables})
    if response.get("errors"):
        errors = response["errors"]
        operation = next((op for op in ("createDiscussion", "updateDiscussion") if op + "(" in query),
                         "Discussion query")
        codes = {error.get("type") for error in errors}
        code = next((value for value in ("FORBIDDEN", "UNPROCESSABLE", "RATE_LIMITED", "NOT_FOUND")
                     if value in codes), "GRAPHQL_ERROR")
        messages = " ".join(error.get("message", "") for error in errors).lower()
        reason = next((label for label in ("resource not accessible by integration",
                                           "secondary rate limit", "submitted too quickly",
                                           "invalid", "cannot", "not permitted") if label in messages), "")
        raise RuntimeError(f"GitHub rejected {operation} ({code})" + (f": {reason}" if reason else ""))
    return response["data"]


def tagged_file(sha, path):
    data = request_json(f"/repos/{REPO}/contents/{path}?ref={sha}")
    if data["type"] != "file" or data["encoding"] != "base64":
        raise ValueError("Expected a regular UTF-8 file from the release commit")
    return base64.b64decode(data["content"]).decode("utf-8")


def approved_release(tag, result):
    release = request_json(f"/repos/{REPO}/releases/tags/{tag}")
    release_url = f"{WEB}/releases/tag/{tag}"
    if release["draft"] or release["tag_name"] != tag or not release["published_at"] or release["html_url"] != release_url:
        raise ValueError("Expected an already published ALR release")
    ref = request_json(f"/repos/{REPO}/git/ref/tags/{tag}")
    if ref["ref"] != f"refs/tags/{tag}":
        raise ValueError("GitHub returned a different tag reference")
    target = ref["object"]
    for _ in range(5):
        sha = target["sha"]
        if not re.fullmatch(r"[0-9a-f]{40}", sha):
            raise ValueError("Invalid release object")
        if target["type"] == "commit":
            break
        if target["type"] != "tag":
            raise ValueError("Release tag does not point to a commit")
        target = request_json(f"/repos/{REPO}/git/tags/{sha}")["object"]
    else:
        raise ValueError("Too many nested release tags")
    reports = {lang: tagged_file(sha, f"{result}/{filename}") for lang, (filename, _) in LANGUAGES.items()}
    if any(not re.search(r"\bL[123]\b", report) for report in reports.values()):
        raise ValueError("Expected the reviewed bilingual L1, L2, or L3 reports")
    backfill = Path(__file__).resolve().parent / "backfill" / tag
    try:
        bodies = {lang: tagged_file(sha, f"{result}/{filename}") for lang, (_, filename) in LANGUAGES.items()}
    except FileNotFoundError:
        if tag != "ALR-0001-v1.3.0" or (backfill / "release-sha.txt").read_text().strip() != sha:
            raise ValueError("Release is missing the reviewed bilingual announcement files") from None
        bodies = {lang: (backfill / filename).read_text() for lang, (_, filename) in LANGUAGES.items()}
    titles = {lang: report.splitlines()[0].removeprefix("# ").strip() for lang, report in reports.items()}
    if any(not title.startswith(result + " | ") for title in titles.values()):
        raise ValueError("Expected bilingual report titles for this result")
    if any(not body.strip() for body in bodies.values()):
        raise ValueError("Missing reviewed announcement text")
    base = f"{WEB}/tree/{tag}/{result}"
    return release_url, {lang: f"{result} [{lang}] {titles[lang].split(' | ', 1)[1]}" for lang in LANGUAGES}, {
        lang: body.strip().replace("{{RESULT}}", base).replace("{{RELEASE}}", release_url)
        for lang, body in bodies.items()}


def list_posts(result):
    query = """
      query($cursor:String) {
        repository(owner:"nater1002",name:"AI-Math-Results") {
          id discussionCategories(first:50) { nodes { id name } }
          discussions(first:100,after:$cursor) {
            nodes { id title url body viewerCanUpdate } pageInfo { hasNextPage endCursor }
          }
        }
      }
    """
    cursor = None
    found = {}
    while True:
        repo = graphql(query, cursor=cursor)["repository"]
        for node in repo["discussions"]["nodes"]:
            for lang in LANGUAGES:
                if node["title"].startswith(f"{result} [{lang}] "):
                    if lang in found:
                        raise RuntimeError(f"Multiple {lang} discussions already exist for {result}")
                    found[lang] = node
        page = repo["discussions"]["pageInfo"]
        if not page["hasNextPage"]:
            break
        next_cursor = page["endCursor"]
        if next_cursor == cursor:
            raise RuntimeError("GitHub returned a repeated Discussions cursor")
        cursor = next_cursor
    categories = {entry["name"]: entry["id"] for entry in repo["discussionCategories"]["nodes"]}
    category = categories.get("Announcements") or categories.get("General")
    if not category:
        raise RuntimeError("The public repository has no suitable Discussions category")
    return repo["id"], category, found


def versions(body, result):
    return {tag for tag in re.findall(rf"<!-- ({re.escape(result)}-v\d+\.\d+\.\d+) -->", body)
            if TAG.fullmatch(tag)}


def numeric_version(tag):
    return tuple(map(int, TAG.fullmatch(tag).groups()[1:]))


def post_url(node):
    url = node["url"]
    if not re.fullmatch(re.escape(WEB) + r"/discussions/[1-9]\d*", url):
        raise RuntimeError("Unexpected Discussion URL")
    return url


def publish(tag, result, titles, bodies):
    repo, category, posts = list_posts(result)
    history = set()
    for node in posts.values():
        old = versions(node["body"], result)
        if not old:
            raise RuntimeError("A matching Discussion exists without an ALR version marker")
        history.update(old)
    if any(numeric_version(old) > numeric_version(tag) for old in history):
        print("A newer version is already announced.")
        return

    create = """
      mutation($repo:ID!,$category:ID!,$title:String!,$body:String!) {
        createDiscussion(input:{repositoryId:$repo,categoryId:$category,title:$title,body:$body}) {
          discussion { id url body viewerCanUpdate }
        }
      }
    """
    update = """
      mutation($input:UpdateDiscussionInput!) {
        updateDiscussion(input:$input) { discussion { url body title } }
      }
    """
    marker = f"<!-- {tag} -->"
    for lang, title in titles.items():
        if lang not in posts:
            posts[lang] = graphql(create, repo=repo, category=category, title=title,
                                  body=f"{bodies[lang]}\n\n{marker}")["createDiscussion"]["discussion"]
        post_url(posts[lang])

    history.discard(tag)
    ordered = sorted(history, reverse=True, key=numeric_version)
    for lang, (other, link_label, past_label) in {
        "EN": ("中文", "中文公告", "Earlier releases"),
        "中文": ("EN", "English announcement", "此前版本"),
    }.items():
        node = posts[lang]
        body = f"{bodies[lang]}\n\n[{link_label}]({post_url(posts[other])})\n\n{marker}"
        if ordered:
            refs = " · ".join(f"[{old}]({WEB}/releases/tag/{old})" for old in ordered)
            markers = "\n".join(f"<!-- {old} -->" for old in ordered)
            body += f"\n\n{past_label}\n\n{refs}\n\n{markers}"
        title_changed = node.get("title", titles[lang]) != titles[lang]
        if node["body"].rstrip() != body or title_changed:
            if not node["viewerCanUpdate"]:
                print(f"Skipping unavailable edit to the {lang} Discussion: {post_url(node)}")
                continue
            fields = {"discussionId": node["id"], "body": body}
            if title_changed:
                fields["title"] = titles[lang]
            changed = graphql(update, input=fields)["updateDiscussion"]["discussion"]
            if changed["body"].rstrip() != body or changed["title"] != titles[lang] or post_url(changed) != post_url(node):
                raise RuntimeError("GitHub did not preserve the intended announcement")
        print(f"{lang}: {post_url(node)}")


def main():
    tag = os.environ["RELEASE_TAG"]
    match = TAG.fullmatch(tag)
    if not match or os.environ["GITHUB_REPOSITORY"] != REPO:
        raise ValueError("Expected a public AI-Math-Results release tag")
    result = match[1]
    release_url, titles, bodies = approved_release(tag, result)
    print(f"Verified published release: {release_url}")
    publish(tag, result, titles, bodies)


if __name__ == "__main__":
    try:
        main()
    except RuntimeError as error:
        print(f"::error title=Announcement publication::{error}", flush=True)
        raise SystemExit(1) from None

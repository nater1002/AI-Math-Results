#!/usr/bin/env python3
"""Rebuild and validate the complete original-count rank <=4 Lean proof.

No external computations or proof-generating programs are trusted. The actual
Lean source inputs, including finite certificate data, are all supplied.
Requires Python 3.11+ and Lean/Lake (via elan).
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parent
TARGET = "OrdowskiLowrankComplete"
CLAIM = "Ordowski224.at_most_four_prime_factors_original"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_MODULES = 94


def need(ok, description):
    if not ok:
        raise RuntimeError(description)


def output(*args, cwd=ROOT, stdin=None):
    return subprocess.check_output(
        list(args), cwd=cwd, text=True, input=stdin,
    ).strip()


def git_blob_identifier(data):
    return hashlib.sha1(
        b"blob " + str(len(data)).encode("ascii") + b"\0" + data
    ).hexdigest()


def source_check():
    with (ROOT / "SOURCE_BLOBS.tsv").open(newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    expected = {r["module"]: r["git_blob_sha1"] for r in rows}
    need(len(rows) == len(expected) == EXPECTED_MODULES, "unexpected source roster")
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    roots = config["lean_lib"][0]["roots"]
    need(set(roots) == set(expected) and len(roots) == EXPECTED_MODULES,
         "Lake root list disagrees with reviewed source roster")
    files, mathlib_imports, todo = {}, set(), [TARGET]
    while todo:
        name = todo.pop()
        if name in files:
            continue
        need(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) and name in expected,
             f"unlisted local import {name}")
        data = (ROOT / "proofs" / f"{name}.lean").read_bytes()
        need(git_blob_identifier(data) == expected[name], f"source mismatch: {name}")
        # These actual sources contain none of the prohibited tokens even in comments.
        need(not re.search(rb"\b(sorry|admit|axiom|native_decide)\b", data),
             f"unexpected proof bypass token in {name}")
        files[name] = data
        for dep in re.findall(r"^import ([A-Za-z0-9_.]+)\s*$",
                              data.decode("utf-8"), re.M):
            if dep.startswith("Mathlib."):
                mathlib_imports.add(dep)
            else:
                todo.append(dep)
    need(set(files) == set(expected), "unexpected import closure")
    print(f"Source closure verified: {len(files)} local modules.")
    lockfile = ROOT / "lake-manifest.json"
    pinned = lockfile.read_bytes()
    packages = json.loads(pinned)["packages"]
    revs = {p["name"]: p["rev"] for p in packages}
    need(revs.get("mathlib") == MATHLIB, "Mathlib pin mismatch")
    need(config["require"][0]["rev"] == MATHLIB, "Lake dependency pin mismatch")
    need((ROOT / "lean-toolchain").read_text().strip() ==
         "leanprover/lean4:v4.36.0", "Lean toolchain pin mismatch")
    print("Pinned lock and source integrity checks passed.")
    return expected, mathlib_imports, lockfile, pinned, packages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true",
                        help="Check source roster and pins only, not the proof")
    parser.add_argument("--cache", action="store_true",
                        help="Fetch the optional official Mathlib cache closure")
    args = parser.parse_args()

    expected, mathlib_imports, lockfile, pinned, packages = source_check()
    if args.sources_only:
        print("SOURCE CHECK ONLY: Lean has not been rebuilt by this invocation.")
        return

    # The public package can be replayed on an ordinary machine without any
    # private project, path or build output. Use only this project's own Lake env.
    os.environ.pop("LEAN_PATH", None)
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    lean_version = output("lean", "--version")
    need("version 4.36.0," in lean_version and LEAN_COMMIT in lean_version,
         lean_version)
    print(lean_version, output("lake", "--version"), sep="\n", flush=True)

    if args.cache:
        subprocess.run(
            ["lake", "exe", "cache", "get", *sorted(mathlib_imports)],
            cwd=ROOT, check=True,
        )

    # One full transitive target build covers every module in the reviewed
    # closure, not any optional older research files in the public directory.
    subprocess.run(
        ["lake", "build", "+OrdowskiLowrankComplete:olean"],
        cwd=ROOT, check=True,
    )
    need(lockfile.read_bytes() == pinned, "Lake rewrote the pinned manifest")
    for item in packages:
        need(item["type"] == "git", "unexpected dependency kind")
        dep = ROOT / ".lake/packages" / item["name"]
        need(output("git", "rev-parse", "HEAD", cwd=dep) == item["rev"],
             f"dependency revision mismatch: {item['name']}")
        need(not output("git", "status", "--porcelain", "--untracked-files=no",
                        cwd=dep), f"dirty tracked dependency: {item['name']}")
    for name in expected:
        need((ROOT / ".lake/build/lib/lean" / f"{name}.olean").is_file(),
             f"module not compiled: {name}")

    names = [
        "Ordowski224.at_most_two_prime_factors_original",
        "Ordowski224.three_prime_complete",
        "Ordowski224.four_prime_complete",
        CLAIM,
    ]
    command = f"import {TARGET}\n#check {CLAIM}\n" + "\n".join(
        f"#print axioms {name}" for name in names) + "\n"
    report = output("lake", "env", "lean", "-DwarningAsError=true",
                    "--stdin", stdin=command)
    print(report)
    for name in names:
        match = re.search(re.escape(name) +
                          r"'\s+depends on axioms:\s*\[([^\]]*)\]", report)
        need(match is not None, f"missing axiom report: {name}")
        used = {x.strip() for x in match[1].split(",") if x.strip()}
        need(used <= AXIOMS, f"unexpected axiom dependency: {name}: {used}")
        if name == CLAIM:
            need(used == AXIOMS, "final axiom set differs from reviewed receipt")
    print("PASS: complete original-count equivalence for n>1 and at most "
          "four distinct prime divisors. The unrestricted conjecture is open.")


if __name__ == "__main__":
    main()

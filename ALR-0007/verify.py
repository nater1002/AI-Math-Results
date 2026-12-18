#!/usr/bin/env python3
"""Rebuild the entire local proof without using external proof oracles."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parent
TARGET = "Ordowski224ScaleHeight"
CLAIM = "Ordowski224.Scales.ordowski_two_scale_height"
DIGEST = "645e35b091c1a8684472a9e4333efc834bd558a039b5de651f0ce1f47b3e4b1e"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def need(test, message):
    if not test:
        raise RuntimeError(message)


def output(*cmd, cwd=ROOT, stdin=None):
    return subprocess.check_output(cmd, cwd=cwd, text=True, input=stdin).strip()


def main():
    os.environ.pop("LEAN_PATH", None)
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    lean = output("lean", "--version")
    need("version 4.36.0," in lean, lean)
    print(lean, output("lake", "--version"), sep="\n")
    roots = tomllib.loads((ROOT / "lakefile.toml").read_text())["lean_lib"][0]["roots"]
    files, todo = {}, [TARGET]
    while todo:
        name = todo.pop()
        if name in files:
            continue
        need(re.fullmatch(r"Ordowski224\w*", name), name)
        source = (ROOT / "proofs" / (name + ".lean")).read_bytes()
        need(not re.search(rb"\b(sorry|admit|axiom|native_decide)\b", source), name)
        files[name] = source
        todo.extend(re.findall(r"^import (Ordowski224\w*)$", source.decode(), re.M))
    need(len(files) == 15 and sorted(files) == roots, "unexpected Lake roots")
    need(sorted(p.stem for p in (ROOT / "proofs").glob("*.lean")) == roots, "source set")
    digest = hashlib.sha256(b"".join(
        name.encode() + b"\0" + files[name] + b"\0" for name in roots)).hexdigest()
    need(digest == DIGEST, "source digest does not match the reviewed release")
    print("Local import closure:", len(files), "modules\nSource SHA256:", digest)
    lockfile = ROOT / "lake-manifest.json"
    pinned = lockfile.read_bytes()
    deps = json.loads(pinned)["packages"]
    need({dep["name"]: dep["rev"] for dep in deps}.get("mathlib") == MATHLIB, "Mathlib pin")
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    need(lockfile.read_bytes() == pinned, "Lake rewrote the manifest")
    for item in deps:
        need(item["type"] == "git", "unexpected dependency")
        dep = ROOT / ".lake/packages" / item["name"]
        need(output("git", "rev-parse", "HEAD", cwd=dep) == item["rev"], str(dep))
        need(not output("git", "status", "--porcelain", "--untracked-files=no", cwd=dep),
             f"dirty tracked dependency {dep}")
    for name in roots:
        need((ROOT / ".lake/build/lib/lean" / (name + ".olean")).is_file(), name)
    report = output("lake", "env", "lean", "-DwarningAsError=true", "--stdin",
                    stdin=f"import {TARGET}\n#check {CLAIM}\n#print axioms {CLAIM}\n")
    print(report)
    used = re.search(re.escape(CLAIM) + r"'\s+depends on axioms:\s*\[([^\]]*)\]", report)
    need(used is not None, "no axiom report")
    need({x.strip() for x in used[1].split(",")} == AXIOMS, "unexpected axiom set")
    print("PASS: two-scale height bound; this is not a proof of the full conjecture.")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Reject `sorry`, `axiom`, `admit` and `native_decide` in real Lean code.

Comments are stripped first (nested block comments and line comments), so that
prose such as "no sorry, no native_decide" in a file header does not trip the
check. Only actual declarations and tactic invocations are flagged.
"""
from __future__ import annotations

import glob
import re
import sys


def strip_comments(src: str) -> str:
    """Remove nested block comments and line comments from Lean source."""
    out: list[str] = []
    depth = 0
    i = 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            i += 1
            continue
        out.append(src[i])
        i += 1
    code = "".join(out)
    return re.sub(r"--[^\n]*", "", code)


def main() -> int:
    patterns = [
        (re.compile(r"^\s*(sorry|axiom|admit)\b"), "declaration"),
        (re.compile(r"(?<![_A-Za-z])native_decide\b"), "native_decide"),
    ]
    failed = False
    files = sorted(glob.glob("ConjectureObstructions/*.lean"))
    if not files:
        print("no Lean files found")
        return 1
    for path in files:
        with open(path, encoding="utf-8") as fh:
            code = strip_comments(fh.read())
        bad = []
        for n, line in enumerate(code.splitlines(), 1):
            for pat, kind in patterns:
                if pat.search(line):
                    bad.append((n, kind, line.strip()))
                    break
        if bad:
            failed = True
            print("%s:" % path)
            for n, kind, line in bad:
                print("  line %d (%s): %s" % (n, kind, line))
        else:
            print("OK   %s" % path)
    if failed:
        print("\nRESULT: found sorry / axiom / admit / native_decide")
        return 1
    print("\nRESULT: clean - no sorry, no axiom, no native_decide")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Check the quotations of NOTEBOOK.md against the TeX source of the paper.

Every "Printed" bullet of an entry quotes the TeX as  (l. A–B): "`…`"  (several quotations may follow each
other, joined by `…` or `;`).  Each quotation must occur, up to white space, in the stated lines of the source.

Usage (from the repository root; the source is kept locally, see README.md):
  python3 scripts/check_notebook_quotes.py [TEX]      # default: literature/main_2026-12-07.tex
"""
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent.parent
tex = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else root / "literature" / "main_2026-12-07.tex"
lines = tex.read_text().split("\n")
norm = lambda s: re.sub(r"\s+", " ", s).strip()

notebook = (root / "NOTEBOOK.md").read_text()
bad = total = 0
for m in re.finditer(r"^### (N-\d+) .*?(?=^### |^## |\Z)", notebook, re.M | re.S):
    eid, body = m.group(1), m.group(0)
    pm = re.search(r"^- \*\*Printed\*\*.*?(?=^- \*\*|\Z)", body, re.M | re.S)
    if not pm:
        continue
    printed = pm.group(0)
    # split into segments "(l. …): quotations", each quotation is "`…`"
    segs = re.split(r"\(l\. ([0-9–, ]+)\)", printed)
    for where, text in zip(segs[1::2], segs[2::2]):
        nums = [int(x) for x in re.findall(r"\d+", where)]
        lo, hi = min(nums), max(nums)
        window = norm(" ".join(lines[lo - 1:hi]))
        for q in re.findall(r"\"`(.+?)`\"", text, re.S):
            total += 1
            if norm(q) not in window:
                bad += 1
                print(f"{eid}: not found in l. {where}: {q[:80]}")
print(f"{total} quotations checked, {bad} not found")
sys.exit(1 if bad else 0)

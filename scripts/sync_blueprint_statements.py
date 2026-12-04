#!/usr/bin/env python3
"""Regenerate the "Lean statements" section of every blueprint doc from the final Lean files.

For each `blueprint/Mxx_*.md`, the section whose level-2 heading contains "Lean statements" (up to the next
level-1/2 heading outside code fences) is replaced by one ```lean block per Lean file of the module (table
FILES), quoting, in file order, every declaration with its docstring:

* theorems/lemmas: the statement, i.e. the text from the keyword up to the first top-level `:=`, followed by
  ` := …`;
* definitions, structures, instances: the whole declaration;
* `variable` lines, verbatim.

Usage (from the repository root):
  python3 scripts/sync_blueprint_statements.py           # rewrite the sections
  python3 scripts/sync_blueprint_statements.py --check   # exit 1 if a section is stale
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "WeightedL1"
DOCS = ROOT / "blueprint"

FILES = {
    "M01": ["Fourier.lean"],
    "M02": ["Weights.lean"],
    "M03": ["Toeplitz/OpNorm.lean", "Toeplitz/Basic.lean", "Toeplitz.lean"],
    "M04": ["Jets.lean"],
    "M05": ["Strip.lean"],
    "M06": ["TanSeries.lean"],
    "M07": ["CaratheodoryFejer/Schur.lean", "CaratheodoryFejer.lean"],
    "M08": ["Herglotz/Basic.lean", "Herglotz/TanJet.lean", "Herglotz/Circle.lean",
            "Herglotz/BoundedRe.lean"],
    "M09": ["ConjRecip.lean"],
    "M10": ["Arbitrary.lean"],
    "M11": ["Dirichlet.lean"],
    "M12": ["Rigidity.lean"],
    "M13": ["Equality/Common.lean", "Equality/Even.lean", "Equality/Odd.lean",
            "Equality/Corollary.lean"],
}

MODS = r"(?:(?:public|private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?" + MODS +
                  r"(theorem|lemma|def|abbrev|structure|instance|class|inductive)\b")
TOP = re.compile(r"^(/--|@\[|theorem|lemma|def|abbrev|structure|instance|class|inductive|private|"
                 r"protected|noncomputable|public|end\b|section|namespace|open|variable|/-!|omit|"
                 r"include|set_option|example|#)")
OPEN, CLOSE = "([{⟨", ")]}⟩"


def statement_end(text):
    """Index of the first top-level ` :=` (or `:=` at line start) in a theorem declaration."""
    depth = 0
    i = 0
    while i < len(text):
        ch = text[i]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return i
        i += 1
    return len(text)


def extract(path):
    lines = path.read_text().split("\n")
    out, i, n = [], 0, len(lines)
    while i < n:
        line = lines[i]
        if line.startswith("variable"):
            j = i + 1
            while j < n and lines[j].startswith(" "):
                j += 1
            out.append("\n".join(lines[i:j]))
            i = j
            continue
        doc_start = None
        if line.startswith("/--"):
            doc_start = i
            while "-/" not in lines[i]:
                i += 1
            i += 1
            line = lines[i] if i < n else ""
        m = DECL.match(line)
        if not m:
            i += 1
            continue
        start = doc_start if doc_start is not None else i
        j = i + 1
        while j < n and not (lines[j] and TOP.match(lines[j]) and not lines[j].startswith(" ")):
            j += 1
        body = "\n".join(lines[i:j]).rstrip()
        if m.group(1) in ("theorem", "lemma"):
            k = statement_end(body)
            body = body[:k].rstrip() + " := …"
        doc = "\n".join(lines[start:i]) + "\n" if start < i else ""
        out.append(doc + body)
        i = j
    return out


def section_for(mod):
    parts = [f"Generated from the final Lean files by `scripts/sync_blueprint_statements.py`; proofs "
             f"are elided (`:= …`).\n"]
    for rel in FILES[mod]:
        decls = extract(LEAN / rel)
        parts.append(f"### `WeightedL1/{rel}`\n\n```lean\n" + "\n\n".join(decls) + "\n```\n")
    return "\n".join(parts)


def replace_section(doc, new_body):
    lines = doc.split("\n")
    start = next(i for i, l in enumerate(lines)
                 if re.match(r"^##\s", l) and "Lean statements" in l)
    fence, end = False, len(lines)
    for i in range(start + 1, len(lines)):
        if lines[i].lstrip().startswith("```"):
            fence = not fence
        elif not fence and re.match(r"^#{1,2}\s", lines[i]):
            end = i
            break
    heading = lines[start]
    return "\n".join(lines[:start] + [heading, "", new_body] + lines[end:])


def main():
    check = "--check" in sys.argv
    stale = 0
    for mod in FILES:
        doc_path = next(DOCS.glob(f"{mod}_*.md"))
        doc = doc_path.read_text()
        new = replace_section(doc, section_for(mod))
        if new != doc:
            stale += 1
            if check:
                print(f"stale: {doc_path.name}")
            else:
                doc_path.write_text(new)
                print(f"updated: {doc_path.name}")
    if check:
        print("OK: all sections current" if stale == 0 else f"{stale} stale section(s)")
        sys.exit(1 if stale else 0)


if __name__ == "__main__":
    main()

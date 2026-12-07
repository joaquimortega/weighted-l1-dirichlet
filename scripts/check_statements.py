#!/usr/bin/env python3
"""Check that no declaration statement changed between a reference commit and a target tree.

Usage: python3 scripts/check_statements.py [REF] [TARGET_DIR]
  REF         git ref of the reviewed scaffold (default: scaffold-reviewed)
  TARGET_DIR  working tree to compare (default: repository root)

For every `theorem`/`lemma`/`def`/`abbrev`/`structure`/`instance` in `WeightedL1/**`
present at REF, the statement (text from the keyword to the first top-level `:=`, `where` or
`|`, whitespace-normalised, comments removed) must be identical in TARGET_DIR.  New declarations
are allowed; a declaration moved to another file with the same statement is accepted; removed or
changed ones are reported.  Exit code 1 if anything changed.

The declarations named after the paper's numbering were renamed when the paper was renumbered
(version of December 7, 2026); `RENAMED` maps the names at REF (numbering of the November 30
version) to the current ones, and statements are compared after this renaming.
"""
import pathlib, re, subprocess, sys

root = pathlib.Path(__file__).resolve().parent.parent
ref = sys.argv[1] if len(sys.argv) > 1 else "scaffold-reviewed"
target = pathlib.Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else root

KW = r"(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]*\]\s*)*(theorem|lemma|def|abbrev|structure|instance|class)\s+"
decl_re = re.compile(r"^" + KW + r"([^\s:(\[{]+)", re.M)


def strip_comments(s: str) -> str:
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)  # block and doc comments (non-nested is enough here)
    return re.sub(r"--[^\n]*", " ", s)


def statements(text: str) -> dict:
    text = strip_comments(text)
    out = {}
    ms = list(decl_re.finditer(text))
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(text)
        chunk = text[m.start():end]
        # cut at the first top-level ':=' / ' where' / leading '|' (pattern-matching defs)
        cut = len(chunk)
        for pat in (":=", "\nwhere", " where\n", "\n  |"):
            j = chunk.find(pat)
            if j != -1:
                cut = min(cut, j)
        key = m.group(2)
        out[key] = " ".join(chunk[:cut].split())
    return out


def files_at_ref():
    ls = subprocess.run(["git", "-C", str(root), "ls-tree", "-r", "--name-only", ref,
                         "WeightedL1"], capture_output=True, text=True, check=True)
    for path in ls.stdout.split():
        if path.endswith(".lean"):
            txt = subprocess.run(["git", "-C", str(root), "show", f"{ref}:{path}"],
                                 capture_output=True, text=True, check=True).stdout
            yield path, txt


# Old name prefix (numbering of the November 30 version, used at REF) -> current name prefix
# (numbering of the December 7 version).  The strip-map lemma (old Lemma B.1) has no number in the
# December 7 version, hence its descriptive name.
RENAMED: dict[str, str] = {
    "theorem1_1": "theorem1_3", "corollary1_2": "theorem1_2",
    "lemma2_1": "lemmaA_1", "lemma2_2": "lemmaA_2", "lemma2_3": "lemmaA_3",
    "theorem4_2": "theorem2_2", "proposition4_3": "proposition2_3", "proposition4_4": "proposition2_4",
    "lemma4_5": "lemma2_5", "lemma4_6": "lemma2_6", "corollary4_7": "corollary2_7",
    "proposition5_1": "proposition2_8", "lemma6_1": "lemma2_9",
    "lemma7_1": "lemma3_1", "corollary7_2": "corollary3_2", "lemma7_3": "lemma3_3",
    "lemma7_4": "lemma3_4", "lemma7_5": "lemma3_5", "lemma7_6": "lemma3_6", "lemma7_7": "lemma3_7",
    "lemmaB_1": "strip_conformal", "lemmaB_2": "lemmaB_1", "lemmaB_3": "lemmaB_2",
    "lemmaB_4": "lemmaB_3", "lemmaB_5": "lemmaB_4", "lemmaB_6": "lemmaB_5",
}
_renamed_re = re.compile(r"(?<![A-Za-z0-9_'])(" + "|".join(sorted(RENAMED, key=len, reverse=True))
                         + r")(?![0-9])")


def rename(s: str) -> str:
    """Apply `RENAMED` (in one pass) to a name or a statement of the reference tree."""
    return _renamed_re.sub(lambda m: RENAMED[m.group(1)], s)


# Approved removals/changes of non-main helper statements: those found false during implementation
# (recorded in NOTEBOOK.md) and those of the quality pass (duplicates removed, hypotheses dropped;
# recorded in blueprint/QUALITY_PASS.md).
APPROVED: dict[str, str] = {
    # Quality pass (blueprint/QUALITY_PASS.md), Q1: duplicates of Mathlib lemmas removed.
    "norm_toLp_sq": "Q1: one-line wrapper of Mathlib's EuclideanSpace.norm_sq_eq, used directly",
    "ofReal_norm_of_nonneg": "Q1: private copy of Mathlib's Complex.norm_of_nonneg'",
    # Quality pass, Q2: duplicates inside the project removed (one copy kept, in the lower module).
    "fourierCoeffR_fun_neg": "Q2: private copy of Fourier's fourierCoeffR_neg_fun (same statement)",
    "hasJet_polynomial_aux": "Q2: same statement as hasJet_polynomial, which now carries the proof",
    "taylorCoeff_const_add_sum_pow": "Q2: moved to Jets (public) so Herglotz's taylorCoeff_jetPoly follows from it",
    "taylorCoeff_tanHerglotz_pos": "Q2: alias of lemma2_6_pos (tanHerglotz unfolds), callers use lemma2_6_pos",
    "integral_l1Norm_Qθ": "Q2: restatement of lemma2_9 through the definition of Qθ (defeq)",
    "even_realTrig_eq": "Q2: same statement as ConjRecip's realTrig_centeredEven",
    "even_integral_abs_realTrig": "Q2: symmetric form of ConjRecip's l1Norm_eq_integral_abs_realTrig_even",
    "even_exists_realTrig_ne_zero": "Q2: copied block, now Fourier's exists_realTrig_ne_zero_of_l1Norm_eq",
    "odd_exists_realTrig_ne_zero": "Q2: copied block, now Fourier's exists_realTrig_ne_zero_of_l1Norm_eq",
    # Quality pass, Q3: hypotheses derived from the others dropped.
    "eq_const_mul_dirichlet_of_conjRecip": "Q3: hp (degree bound) dropped, derived from hpc by natDegree_le_of_conjRecip_eq",
    "even_norm_eta_eq_alpha": "Q3: hp (degree bound) dropped, derived from hpc by natDegree_le_of_conjRecip_eq",
    "even_coeff_ne_zero": "Q3: hp (degree bound) dropped, derived from hpc by natDegree_le_of_conjRecip_eq",
    "even_phase": "Q3: hp (degree bound) dropped, derived from hpc by natDegree_le_of_conjRecip_eq",
    "even_roots": "Q3: hp (degree bound) dropped, derived from hpc by natDegree_le_of_conjRecip_eq",
    "odd_realTrig_eq": "Q3: hp (degree bound) dropped, derived from hpc by natDegree_le_of_conjRecip_eq",
    "odd_integral_abs_realTrig": "Q3: hp (degree bound) dropped, derived from hpc by natDegree_le_of_conjRecip_eq",
    "odd_norm_eta_eq_alpha": "Q3: hp (degree bound) dropped, derived from hpc by natDegree_le_of_conjRecip_eq",
    "odd_phase": "Q3: hp (degree bound) dropped, derived from hpc by natDegree_le_of_conjRecip_eq",
    "odd_roots": "Q3: hp (degree bound) dropped, derived from hpc by natDegree_le_of_conjRecip_eq",
    "schurClass_tan_herglotz": "Q3: h0, h1 (0 ≤ σ̂(0) < 1) dropped: |Re H_*| ≤ 1 always gives |G| ≤ 1",
    "opNorm_toeplitz_tan_le_one": "Q3: h1 (σ̂(0) < 1) dropped, only schurClass_tan_herglotz used it",
    "exists_bounded_of_opNorm_le": "Q3: hρ (0 < ρ) dropped: ρ ≥ 0 follows from hc, ρ = 0 gives B = 0",
}

# Statements of the whole target tree, to recognise a declaration moved to another file (for
# instance when a long file is split): it counts as unchanged if its statement is identical there.
tree = {}
for p in sorted((target / "WeightedL1").rglob("*.lean")):
    for name, st in statements(p.read_text()).items():
        tree.setdefault(name, set()).add(st)

bad = 0
for path, old in files_at_ref():
    new_path = target / path
    if not new_path.exists():
        print(f"REMOVED FILE {path}")
        bad += 1
        continue
    olds = {rename(k): rename(v) for k, v in statements(old).items()}
    news = statements(new_path.read_text())
    for name, st in olds.items():
        if name in APPROVED:
            if name not in news or news[name] != st:
                print(f"approved change {path}: {name} ({APPROVED[name]})")
            continue
        if name not in news:
            if st in tree.get(name, set()):
                continue  # moved to another file, statement unchanged
            print(f"REMOVED {path}: {name}")
            bad += 1
        elif news[name] != st:
            print(f"CHANGED {path}: {name}\n  old: {st}\n  new: {news[name]}")
            bad += 1
print("OK: no statement changed" if bad == 0 else f"{bad} problem(s)")
sys.exit(1 if bad else 0)

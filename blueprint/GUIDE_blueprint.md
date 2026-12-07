# Guide for blueprint authors (one agent per group of modules)

You write, for each module assigned to you, (1) a blueprint document `blueprint/Mxx_Name.md` and
(2) a Lean scaffold (all statements, proofs `sorry`) that compiles.  Implementation agents
(cheaper models) will later prove every `sorry` from your document alone, so the document must be
**complete and detailed**: every step, every estimate with its constant, every case distinction,
every Mathlib lemma you expect to use (verified to exist).

Read first: `blueprint/README.md` (design, binding: §2 decisions, §5 shared interfaces),
`WeightedL1/Defs.lean`, `comparator/statements.lean` (pinned main statements), and the paper
`literature/main_2026-12-07.tex` (version of December 7, 2026; the snapshot is authoritative; cite
TeX line numbers.  The blueprint was first written against `literature/main_2026-11-30.tex`; see
`blueprint/NUMBERING.md`).

## Where you work

You work in your own git worktree (given in your task); run every command there, with absolute
paths.  Commit your work on your branch there, staging files by name (never `git add -A`), with a
message ending in the line

    Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>

Do not push.  Do not edit files owned by other modules or the root file `WeightedL1.lean`.
Every module file already exists as a skeleton with its final imports (README §3, §6) and the
shared *definitions* of README §5 (`HasJet`, `tanPoly`, `tanCoeff`, `herglotz`, `sigmaEven`,
`sigmaOdd`, `Qθ`); do not change those definitions or the imports without a request.  Other
owners write their modules **in parallel**: lemmas they will provide (README §5 names) do not
exist yet in your worktree.  Cite them by name in your doc ("Depends on"); your scaffold proofs
are `sorry` anyway, so you never need their proofs, and your statements should only need
`Defs.lean`, the shared definitions, and your own declarations.  Never create stubs or copies of
another owner's lemmas.  Only the coordinator edits `WeightedL1/Defs.lean`; propose changes in
"Requests".

**Never run `lake update` or `lake exe cache get`** (shared package store).  Build single files
with `lake build WeightedL1.<Module>` or check with `lake env lean WeightedL1/<File>.lean`.
Lean builds use a lot of memory: never start more than one `lake` process at a time.

## The document `Mxx_Name.md`

1. Header: paper pages and TeX lines; **Depends on** (module → Lean names used); **Provides**
   (Lean names used by others; README §5 names must be provided with exactly these names).
2. Overview: what is proved, how it differs from the paper (route changes become NOTEBOOK S/D items).
3. Detailed proofs, numbered, one subsection per Lean declaration (or group), each starting with
   the Lean name.  Write the mathematics fully: quantifiers, constants, the exact Mathlib lemmas
   (verify names with `grep -rn` in `.lake/packages/mathlib/Mathlib`), measurability and
   integrability side conditions, casts `ℝ → ℂ`, `ℕ → ℤ → ℝ`.  Where the paper says "clearly",
   "by continuity", "by orthogonality", do the computation.  Split long proofs into named helper
   lemmas (≤ ~60 lines of Lean each, by your estimate) and state each helper in the scaffold.
   Cheap agents will implement them: the finer the helpers, the better.
4. **Lean statements**: a verbatim copy of your scaffold files' statements (with docstrings).
5. **NOTEBOOK candidates**: every mistake, typo, gap, unclear step or simplification you found in
   your part of the paper, with TeX line numbers, printed form, correction and justification.
   Classify: E (erratum), G (gap/missing hypothesis), T (typo), S (simplification), D (divergence
   of the formalization).
6. **Requests**: anything you need from another module that is not in README §5, or changes to
   `Defs.lean`.

## The scaffold

- Files as in README §3; header, `module` system and docstring style as in `Defs.lean`;
  namespace `WL1`.  Use `public import` and `@[expose] public section` (or
  `public noncomputable section`) so that declarations are visible to importing modules.
- Every declaration of your document: definitions implemented (not `sorry`), theorems and lemmas
  with `sorry` proofs.  Statements must be **true** (watch Lean conventions: `x / 0 = 0`,
  `Real.sign 0 = 0`, natural subtraction, integrals of non-integrable functions are `0`,
  `iteratedDeriv` is global), **faithful to the paper** (or a NOTEBOOK entry), with **minimal
  hypotheses** (each hypothesis must be used by the proof you wrote).
- Main results: copy the docstring and statement from `comparator/statements.lean` **verbatim**
  into the file of README §3.  If you believe a pinned statement is wrong, keep it and explain in
  "Requests".
- `lake build` of your files must succeed with only `declaration uses 'sorry'` warnings (fix every
  other linter warning by changing the code, never with `set_option`).

## Final report (your last message)

Files written; main declarations (name + one line); open issues; NOTEBOOK candidates (one line
each); requests to other modules; whether everything compiles (last lines of the build output);
the commit hash.

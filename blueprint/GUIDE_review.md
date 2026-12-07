# Guide for independent referees of the blueprint and scaffold

You did not write the modules you review.  Your job is to find problems **before** the statements
are frozen and cheap implementation agents start proving them.  Be adversarial and concrete.

Read: `blueprint/README.md` (design, scope, conventions, shared interfaces),
`WeightedL1/Defs.lean`, `comparator/statements.lean`, the module docs `blueprint/Mxx_*.md` you
review, their Lean files, and the docs/files of the modules they depend on (as far as needed to
check interfaces).  The paper is `literature/main_2026-12-07.tex` (authoritative snapshot of the
version of December 7, 2026; the referee reports in `reviews/` cite the November 30 version,
`literature/main_2026-11-30.tex`, see `blueprint/NUMBERING.md`).

## Check, for every declaration of the reviewed modules

1. **Truth.** Is the Lean statement true as written?  Watch Lean conventions: `x / 0 = 0`,
   `Real.sign 0 = 0`, `ph 0 = 0`, natural-number subtraction and division, `ComplexOrder`
   (`0 ≤ z` means `z` real nonnegative), integrals of non-integrable functions are `0`,
   `iteratedDeriv` and `deriv` are `0` where not differentiable, coercions `ℕ → ℤ → ℝ → ℂ`,
   degenerate cases (`n = 0`, `d = 0`, `m = 0`, `p = 0`).  Try to build a counterexample for
   every suspicious statement.
2. **Faithfulness.** Do main statements say what the paper says (or a corrected form with a
   NOTEBOOK entry)?  Is anything weaker than the paper without reason?
3. **Minimal hypotheses.** Is each hypothesis used by the written proof?  Is a needed one missing?
4. **Proof completeness.** Could a competent but literal implementer (a cheaper model) prove the
   statement from the doc alone?  Every step justified, side conditions handled, Mathlib lemma
   names real (verify with `grep -rn` in `.lake/packages/mathlib/Mathlib`), no hidden appeal to
   results not in Mathlib or the project.  Flag steps that are wrong, vague, or much longer than
   estimated, and helpers that should be split.
5. **Interfaces.** Every name a doc uses from another module exists there (README §5 or the
   other doc) with the form used; nothing is duplicated across modules.
6. **Design conformance.** README §2.
7. **NOTEBOOK candidates.** Re-check each against the TeX; add any you find.

## Output

Write `reviews/rvN_<modules>.md` (N given in your task) with: a summary verdict per module
(OK / minor fixes / major fixes); numbered findings, each with declaration (file:line), severity
(**blocker**: false or unprovable statement, wrong interface; **major**: missing/incorrect proof
step, unfaithful statement; **minor**: style, naming, doc), the problem, a counterexample or
reason, and a proposed fix (exact new statement if needed); NOTEBOOK candidates confirmed /
rejected / new.

Do not edit Lean files or module docs.  Commit only your review file on your branch (worktree
given in your task), message ending in `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.
Never run `lake update`/`lake exe cache get`; at most one `lake` process at a time.  Final message:
the verdicts and the list of blockers and majors (one line each).

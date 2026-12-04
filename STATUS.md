# Status (2026-12-04, coordinator)

Done: blueprint M00–M13 + scaffold; referee reports rv1–rv7 (no blockers) merged; fix passes A, B, C, E, F merged.
Proved (no sorry): M01 Fourier, M02 Weights, M03 Toeplitz, M04 Jets, M05 Strip, M06 TanSeries (Lemma 7.4),
M07 Carathéodory–Fejér, M09 ConjRecip (Prop 5.1), M10 Arbitrary (Theorem 1.1).

In flight when the session paused:
- owner D fix pass on M08/M12 (branch bp/bp-D): drop `hH` of `integral_realTrig_mul_re_le`, `ha`/`hk` of
  `phaseChoice_re_mul_conj`/`weighted_sum_le_of_abs_re_le`; add `public import WeightedL1.TanSeries` to
  `Herglotz/Basic.lean` (approved, rv7 F1). Merge bp/bp-D when committed.
- implementer T13 on M11 Dirichlet (branch impl/T13, worktree wt/T13): verify with scratch/verify.sh, merge with
  scripts/merge_impl.sh.

Next:
1. After D merges: tag `scaffold-reviewed`; implement M08 (Herglotz/Basic+TanJet, Circle+BoundedRe), M12 Rigidity,
   M13 (Equality/Common+Even, Odd+Corollary) with sonnet agents (GUIDE_impl.md).
2. Comparator: `COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json`.
3. NOTEBOOK.md from the docs' NOTEBOOK sections + reviews (C-1..C-12 seed list).
4. fixed/: change list `fixed/changes.py` (tooling patch.py/build.sh ready, local only); add the 5 missing bib
   entries in fixed/bib_additions.bib; commit only fixed/weighted_l1_fixed.pdf.
5. formalization.yaml (v0.4, template ../../papers/Lean/MR1612330/formalization.yaml); Tau Ceti quality pass
   (rubrics saved in scratch/tauceti-review/, Q1–Q5 of its PR template); README.

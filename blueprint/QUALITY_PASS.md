## Quality pass (Tau Ceti filters)

Final pass (December 2026) over the completed formalization, with the checks Q1–Q5 of Tau Ceti's PR template
([`.github/pull_request_template.md`](https://github.com/TauCetiProject/TauCeti/blob/v4.36.0/.github/pull_request_template.md) of Tau Ceti `v4.36.0`) applied to every declaration of `WeightedL1/` except the frozen
definitions of `Defs.lean`.

**Measured facts (final tree).** 25 files in `WeightedL1/` with 8615 lines (8779 before the pass), plus the root
`WeightedL1.lean` (30 lines); longest file `TanSeries.lean` (791 lines). 564 theorems, 33 definitions and the
structure `IsRefPoly` (564 theorems before; 14 removed, 14 added); `#lint in WeightedL1` (scratch file
`import WeightedL1` / `import Batteries.Tactic.Lint`): "Found 0 errors in 598 declarations (plus 386
automatically generated ones) in WeightedL1 with 15 linters". `lake build WeightedL1` (Mathlib standard linter
set, `unusedVariables.analyzeTactics`): 0 errors, 0 warnings; `lake build WL1Solution` succeeds. No `sorry`,
`admit`, `axiom`, `native_decide`, `set_option` or `nolint` in `WeightedL1/` (`grep`). Every file is a `module`
with the copyright header and a module docstring (the root file got its header and docstring in this pass); the
"Implementation notes" that logged agent deviations were removed from seven module docstrings (one neutral
sentence kept in `Dirichlet.lean`); every declaration has a docstring. Longest declaration: 49 lines for
statement and proof (`herglotz_eq_add_remainder`), 50 with its docstring (`even_phase`, `odd_phase`,
`herglotz_eq_add_remainder`); longest proof body 46 lines (`differentiableOn_herglotz`); no declaration exceeds
50 lines by any of these measures (before: `phase_rigidity_aux` 83, `lemma2_6_pos` 67, `even_phase` 55
lines of statement and proof). `python3 scripts/check_statements.py scaffold-reviewed .`: "OK: no statement
changed" (only the 24 approved changes below). `python3 scripts/make_challenge.py` regenerates
`WL1Challenge.lean` and `comparator/config.json` unchanged (`git diff` empty); the 30 main statements and their
docstrings are untouched. `lake comparator` (rerun on the final tree): "Your solution is okay!" (log identical
to `comparator/last_run.log` up to timings).

**Tools.** Two scratch metaprograms (not in the repository): (1) an `exact?`-style search that tries *every*
library-search candidate of a statement (`apply` + `solve_by_elim`, as `exact?` does, but each candidate with
its own budget of 20000 heartbeats instead of 100000 for the whole search, and continuing after the first
success), reporting the Mathlib candidates and, separately, the project lemmas that close the statement (no
search hit the cap of 3000 candidates; the largest had 900; a candidate that exhausts its budget, at most 76
for one statement, counts as a non-hit); (2) a derivability check that, for every
hypothesis and instance argument of every theorem, removes it from the context and tries to recover it from
the others (`assumption`, `omega`, `positivity`, `linarith`, `simp_all`, `norm_num`, or a project lemma closed
by `solve_by_elim`; instances by `synthInstance`), and lists the binders that later binders or the conclusion
depend on (needed to state).

```
Quality pass:
- Q1 Mathlib duplicates: changed — norm_toLp_sq was a one-line wrapper of EuclideanSpace.norm_sq_eq and
  ofReal_norm_of_nonneg a copy of Complex.norm_of_nonneg' (both removed, approved), and three private
  helpers added during implementation were Complex.eq_re_of_ofReal_le (eq_ofReal_re_of_nonneg,
  ofReal_re_of_nonneg) and Complex.re_eq_norm (norm_eq_re_of_nonneg); the callers use the Mathlib lemmas.
  Checked by the all-candidates exact?-style search over the 148 theorems whose statements use only Mathlib
  notions and the 5 new ones (eq_of_norm_mul_add_ofReal_eq, norm_tan_le_one, tan_comp_of_abs_re_le,
  continuous_re_herglotzKernel, integral_mul_abs_cos_half), and by grep for suspected names (mk_coeff, sign
  measurability, sum_range_two_mul, isBigO_pow_pow_of_le): no other hit (candidates that ran out of their
  20000-heartbeat budget count as non-hits).
- Q2 Tau Ceti duplicates, on main and in open PRs: changed — looked for project lemmas closing another
  statement (the search above restricted to project lemmas, over all 564 theorems), identical statements,
  4-line code windows repeated across files, and sibling copies (Even/Odd, the two Herglotz bounds, the two
  Möbius scalar lemmas, the strict/non-strict tan lemmas). Removed: fourierCoeffR_fun_neg (=
  fourierCoeffR_neg_fun), hasJet_polynomial_aux (= hasJet_polynomial), taylorCoeff_tanHerglotz_pos (=
  lemma2_6_pos), integral_l1Norm_Qθ (= lemma2_9 up to the definition of Qθ), even_realTrig_eq (=
  realTrig_centeredEven), even_integral_abs_realTrig (= l1Norm_eq_integral_abs_realTrig_even); the copied
  even/odd_exists_realTrig_ne_zero became Fourier's exists_realTrig_ne_zero_of_l1Norm_eq;
  taylorCoeff_const_add_sum_pow moved to Jets and taylorCoeff_jetPoly follows from it; repeated blocks
  became continuous_re_herglotzKernel, oddCoeff_two_mul_add_one, even_hkn, integral_mul_abs_cos_half (the
  three proofs of (B.9) of the November 30 version, in the proof of its Lemma B.4, now Lemma B.3, whose
  proof the December 7 version omits) and Mathlib's Complex.eq_re_of_ofReal_le/re_eq_norm (the phaseChoice lemmas), and
  Dirichlet's half-angle helpers use Complex.exp_neg; le_one_add_re_herglotz follows from
  le_one_sub_re_herglotz by σ ↦ −σ (new herglotz_neg_fun), one_sub_conj_mul_ne_zero from
  one_add_conj_mul_ne_zero by a ↦ −a, tan_comp_of_abs_re_lt from tan_comp_of_abs_re_le. Kept:
  odd_realTrig_eq/odd_integral_abs_realTrig (bridge through oddCoeff_eq, not definitional), the
  one-direction lemmas of three iffs (used to prove them), and the parallel even/odd proofs of Lemmas
  7.5/7.7 (different signs σ_*, σ_n and coefficient maps); the only repeated windows left are shared
  hypothesis lists of statements (lemma3_3/alpha_eta_of_equality, phase_rigidity_aux/_series). No two
  definitions share a defining formula; tanHerglotz and tanTrigPhase name functions written inline in frozen
  statements (kept).
- Q3 Hypotheses: declined — some hypotheses stay without a counterexample (end of this line). Changed:
  derived, the degree bound hp follows from hpc (natDegree_le_of_conjRecip_eq) and was dropped from 10
  helpers of Equality/{Even,Odd,Corollary}; dropped, 0 ≤ σ̂(0) < 1 of schurClass_tan_herglotz (|Re H_*| ≤ 1
  always, new abs_re_herglotz_le_one), hence σ̂(0) < 1 of opNorm_toeplitz_tan_le_one, and 0 < ρ of
  exists_bounded_of_opNorm_le (ρ = 0 gives B = 0); all approved. Kept with counterexamples, e.g. hdeg of
  lemmaA_1_symm (n = 1, R = 1 + z + z²: β₁ = 1/3, β₀ = √3/π), hp of theorem1_3_weighted and corollary3_2
  (n = 1, p = 1 + z + εz², β₂(D₁) = −2/(3π)), hpar of lemma3_4 (N = 2, x = 0, v = (1, 1), u = (1, −1)),
  h0 of lemma2_6_pos (σ = −0.4 + 0.5 cos t + 0.02 cos 2t, α₂ < 0); full list in the table below.
  Declined: the 30 main statements are frozen, though some carry redundant hypotheses (hp of
  proposition2_8/lemma3_5/lemma3_7, hm of lemma3_5, hn of theorem1_2_unique, hR of lemmaA_1_symm, hσm of
  proposition2_4); hp of 7 helpers that carry the frozen hp of proposition2_8/lemma3_5 to its only use
  (dropping it would leave those main hypotheses unused); hσm/hσ of the Herglotz API (true for integrable
  σ and apparently, by junk values, for all σ: needs new proofs); the remaining hypotheses were checked
  only by the derivability search (no other hit) and the needed-to-state test, not one by one.
- Q4 Section variables: checked — only Toeplitz/OpNorm.lean has variable lines ({ι} [Fintype ι], then
  [DecidableEq ι] after the coordinate lemmas, needed to state opNorm); linter.unusedSectionVars and #lint
  unusedArguments report nothing.
- Q5 Proofs of at most 50 lines: changed — phase_rigidity_aux (83 lines → 31), lemma2_6_pos (67 → 32) and
  even_phase (55 → 48) were split into documented helpers (table below), lemma2_6 shortened (50 → 44); no
  declaration now exceeds 50 lines including its docstring (longest proof body 46 lines,
  differentiableOn_herglotz).
```

### Helper lemmas introduced by the Q5 splits

| Declaration | File | New helpers |
|---|---|---|
| `phase_rigidity_aux` | `TanSeries.lean` | `eq_of_norm_mul_add_ofReal_eq` (the scalar step `\|c₁u + ρ\| = c₁v + ρ`, `\|u\| ≤ v` ⇒ `u = v`), `coeff_compJet_incrSeries_eq` (coefficient `k` of a finite composition is `c₁u_k` plus a remainder depending only on lower coefficients), private `exists_pos_sum_coeff_pow_incrSeries` (the remainder is real and positive) |
| `lemma2_6_pos` | `Herglotz/TanJet.lean` | `taylorCoeff_tan_herglotz_zero_pos` (`α₀ > 0` when `σ̂(0) > 0`); the majorization block now uses `Complex.norm_of_nonneg'` |
| `even_phase` | `Equality/Even.lean` | private `norm_pi_div_two_mul_ph_le` (`\|(π/2) s ph w\| ≤ (π/2) Re s`), private `even_hkn` (shared with three other proofs) |

Other declarations added by the pass: `exists_realTrig_ne_zero_of_l1Norm_eq` (Fourier), `continuous_re_herglotzKernel`,
`herglotz_neg_fun` and `abs_re_herglotz_le_one` (Herglotz/Basic), `oddCoeff_two_mul_add_one` (ConjRecip),
`integral_mul_abs_cos_half` (Arbitrary), `norm_tan_le_one` and `tan_comp_of_abs_re_le` (Strip);
`taylorCoeff_const_add_sum_pow` moved from a private lemma of Equality/Common to Jets. Each was rechecked: Q1 search
for the Mathlib-only ones, project-lemma search and derivability check for all, `#lint`.

**Not applied.** The module docstrings keep their blueprint module ids (`# M06. …`) and pointers to
`blueprint/Mxx_*.md` (the design documents in this repository); the module-root files (`Herglotz.lean`, …) keep
imports that are also available transitively; `WL1.AnalyticAt.hasJet_taylorCoeff` lives in the namespace
`WL1.AnalyticAt`, so dot notation on `AnalyticAt` does not reach it (renaming a frozen declaration is not a
permitted change). The vendored Mathlib was not touched.

### Approved statement changes (`APPROVED` in `scripts/check_statements.py`)

| Declaration | File (at `scaffold-reviewed`) | Change |
|---|---|---|
| `norm_toLp_sq` | `Toeplitz/OpNorm.lean` | Q1: removed, one-line wrapper of `EuclideanSpace.norm_sq_eq` (used directly) |
| `ofReal_norm_of_nonneg` (private) | `Arbitrary.lean` | Q1: removed, copy of `Complex.norm_of_nonneg'` |
| `fourierCoeffR_fun_neg` (private) | `ConjRecip.lean` | Q2: removed, same statement as `fourierCoeffR_neg_fun` (Fourier) |
| `hasJet_polynomial_aux` | `Jets.lean` | Q2: removed, same statement as `hasJet_polynomial`, which now carries the proof |
| `taylorCoeff_const_add_sum_pow` (private) | `Equality/Common.lean` | Q2: moved to `Jets.lean` as a public lemma; `taylorCoeff_jetPoly` follows from it |
| `taylorCoeff_tanHerglotz_pos` | `Equality/Common.lean` | Q2: removed, alias of `lemma2_6_pos` (`tanHerglotz` unfolds) |
| `integral_l1Norm_Qθ` | `Arbitrary.lean` | Q2: removed, restatement of `lemma2_9` through the definition of `Qθ` |
| `even_realTrig_eq` | `Equality/Even.lean` | Q2: removed, same statement as `realTrig_centeredEven` |
| `even_integral_abs_realTrig` | `Equality/Even.lean` | Q2: removed, symmetric form of `l1Norm_eq_integral_abs_realTrig_even` |
| `even_exists_realTrig_ne_zero` | `Equality/Even.lean` | Q2: removed, copied block, now `exists_realTrig_ne_zero_of_l1Norm_eq` |
| `odd_exists_realTrig_ne_zero` | `Equality/Odd.lean` | Q2: removed, copied block, now `exists_realTrig_ne_zero_of_l1Norm_eq` |
| `eq_const_mul_dirichlet_of_conjRecip` | `Equality/Corollary.lean` | Q3: `hp` dropped (derived from `hpc`) |
| `even_norm_eta_eq_alpha`, `even_coeff_ne_zero`, `even_phase`, `even_roots` | `Equality/Even.lean` | Q3: `hp` dropped (derived from `hpc`) |
| `odd_realTrig_eq`, `odd_integral_abs_realTrig`, `odd_norm_eta_eq_alpha`, `odd_phase`, `odd_roots` | `Equality/Odd.lean` | Q3: `hp` dropped (derived from `hpc`) |
| `schurClass_tan_herglotz` | `Herglotz/Basic.lean` | Q3: `h0`, `h1` (`0 ≤ σ̂(0) < 1`) dropped |
| `opNorm_toeplitz_tan_le_one` | `Rigidity.lean` | Q3: `h1` (`σ̂(0) < 1`) dropped |
| `exists_bounded_of_opNorm_le` | `Rigidity.lean` | Q3: `hρ` (`0 < ρ`) dropped |

### Q3: hypotheses kept, with counterexamples (the statement is false without the hypothesis)

| Declaration | Hypothesis | Counterexample |
|---|---|---|
| `lemmaA_1_im` | `hR` (real coefficients) | `R = i`: `β₀(R) = −i` |
| `lemmaA_1_symm` | `hdeg` | `n = 1`, `R = 1 + z + z²`, `j = 0`: `β₁ = 1/3 ≠ β₀ = √3/π` |
| `lemmaA_1_symm` | `hsymm` | `n = 1`, `R = z`, `j = 0`: `β₁ = 1`, `β₀ = 0` |
| `lemmaA_2`, `theorem1_3_eq` | `hdeg` | `R = z`, `n = 0`: `‖R‖ = 1`, the sum is `0` |
| `theorem1_3_eq` | `hb` | `R = 1 − z`, `n = 1`: `β₀ = 2/π`, `β₁ = −2/π`, sum `0 ≠ 4/π` |
| `lemmaA_3` | `hR : R ≠ 0` | `R = 0`: `ε ↦ \|ε\|` is not differentiable at `0` |
| `lemmaB_5` | `u + εv ≠ 0` | `u = 0`, `v = 1`, `ε = 0` |
| `proposition2_3` | `hG` | `G ≡ 2`, `d = 0`, `c₀ = 2` |
| `proposition2_4` | `h1` | `σ ≡ 1`, `μ = 1`, `d = 0` |
| `proposition2_4` | `hσ` | `σ = 3 cos t`, `d = 1`, `μ = 0`, `q₁ = 3/2`: `\|Re H\| < 1`, `H(0) = 0` force `\|H'(0)\| ≤ 4/π < 3` |
| `corollary2_7` | `hσ` | `σ ≡ 10`, `T ≡ 1` |
| `lemma2_9` | `hp` | `p = z`, `n = 0`: left side `1/2`, right side `2/π` |
| `theorem1_3` | `hR` | `R = 1 − z`, `n = 1`: `β₁ = −2/π < 0` but `‖R‖ = ‖D₁‖ ≤ ‖p‖` (Corollary 3.2) |
| `theorem1_3_weighted`, `corollary3_2`, `theorem1_2_eq_iff` | `hp` | `n = 1`, `R = D₁`, `p = 1 + z + εz²`: `‖p‖ < ‖D₁‖` for small `ε > 0` (first variation `β₂(D₁) = −2/(3π)`; for `theorem1_2_eq_iff`, the `ε > 0` with `‖p‖ = ‖D₁‖`) |
| `lemma3_1_pos` | `hj : j ≤ n` | `β₂(D₁) = −2/(3π)` |
| `lemma3_3` | `hT` | `ξ = 0`: `T ≡ 0`, `η = 0`, `‖T_d(η)‖ = 0` |
| `lemma3_4` | `hpar` | `N = 2`, `x = 0`, `v = (1, 1)`, `u = (1, −1)` |
| `lemma3_4` | `hv1` | `N = 3`, `x = π/4`, `v = (0, 1, 1)`, `u = (0, 1, i)` |
| `lemma3_5` | `hp0` | `p = 0` |
| `lemma3_6` | `hc` | `m = 0`, `c = (1, 0, …)`: norms `1` and `0` |
| `lemmaB_2` | `hA` (positive entries) | `d = 1`, `A = I`, `B = diag(1, 0)` |
| `abs_re_herglotz_lt_one` | `h0` / `h1` | `σ ≡ −1` / `σ ≡ 1` (`\|Re H_*\| = 1`) |
| `lemma2_6_pos` | `h0` | `σ = −0.4 + 0.5 cos t + 0.02 cos 2t`, `k = 2`: `α₂ ≈ −0.038` |
| `taylorCoeff_tanHerglotz_eq` | `hk` (real `σ̂(k)`) | `σ = sin t`, `N = k = 1`: `α₁ = −iπ/4`, right side `0` |
| `tanCoeff_nonneg` | `hx : x ≤ π/2` | `x = 3π/4`, `r = 0`: `tan x = −1` |
| `exists_sum_norm_sq_eq_one_and_eq_opNorm` | `[Nonempty ι]` | `ι = Empty` |
| `opNorm_le_of_sum_norm_sq_le` | `hM : 0 ≤ M` | `A = 0`, `M = −1` |
| `eq_zero_of_ae_mul_eq_abs` | `hδ : 0 < δ` | `δ = 0`, `T ≡ g ≡ 1` |

**Declined (Q3).** Main statements cannot change; redundant hypotheses there: `hp` of `proposition2_8`,
`lemma3_5`, `lemma3_7` (follows from `hpc`); `hpc` of `proposition2_8` (the statement is a special case of
`theorem1_3_weighted`, which the paper proves from it); `hm` of `lemma3_5` (for `m = 0`, `p` is a nonzero
constant `= p(0) D₀`); `hn` of `theorem1_2_unique` (`n = 0` and `hp` force `a₁ = 0`, contradicting `h1`);
`hR` of `lemmaA_1_symm` (palindromy alone gives `R(e^{−it}) = e^{−int} R(e^{it})`, and `t ↦ 2π − t` maps
`β_{n−j}` to `β_j`); `hσm` of `proposition2_4` (a bounded `σ` is either a.e. equal on `[0, 2π]` to a
measurable `σ'` with `|σ'| ≤ 1` and the same `σ̂`, or not integrable, and then every `σ̂(k)` is `0` and
`H = 0` works).
The degree bound `hp` of `realTrig_centeredEven`/`Odd`, `l1Norm_eq_integral_abs_realTrig_even`/`odd`,
`proposition2_8_even`/`odd` and `lemma3_5_of_pos` follows from `hpc` but carries the frozen `hp` of
`proposition2_8` and `lemma3_5` to its only use (`centeredEven_eq_sum`/`centeredOdd_eq_sum`,
`exists_eq_const_mul_dirichlet`). The measurability and boundedness hypotheses `hσm`, `hσ` of the Herglotz
lemmas (`herglotz_eq_add_remainder`, `hasJet_herglotz`, `taylorCoeff_herglotz`, `differentiableOn_herglotz`, …)
can be weakened to integrability (and, through the junk value of non-integrable integrals, apparently dropped),
but this needs new dominated-convergence proofs, and they are the paper's standing hypotheses of §2.1.

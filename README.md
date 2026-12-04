# A weighted L¹ lower bound for polynomials — Lean 4 formalization

A Lean 4 / Mathlib formalization of the manuscript

> *A weighted L¹ lower bound for polynomials* (dated November 30, 2026).

Repository: <https://github.com/joaquimortega/weighted-l1-dirichlet> (private).

## What the paper proves

For a nonzero palindromic polynomial `R(z) = ∑_{j=0}^n b_j z^j` with `b_j = b_{n−j} ≥ 0`, define the weights
`β_j(R) = (2π)⁻¹ ∫₀^{2π} e^{ijt} conj(R(e^{it}))/|R(e^{it})| dt` (the first variation of `‖R‖_{L¹}` in the direction
`z^j`). With the normalized norm `‖p‖_{L¹} = (2π)⁻¹ ∫₀^{2π} |p(e^{it})| dt`:

- **Theorem 1.1.** `β_j(R) ≥ 0` for all `j` if and only if every `p = ∑_{j=0}^n a_j z^j` with `|a_j| ≥ b_j` has
  `‖p‖_{L¹} ≥ ‖R‖_{L¹}`; in that case every polynomial of degree `≤ n` satisfies the weighted inequality
  `‖p‖_{L¹} ≥ ∑_j β_j(R)|a_j|`, with equality for `p = R` — a finite-degree analogue of the Hardy–Littlewood–Fejér
  inequality.
- **Corollary 1.2.** The Dirichlet kernel `D_n(z) = 1 + z + ⋯ + z^n` minimizes the `L¹` norm among polynomials of
  degree `n` whose coefficients have modulus `≥ 1`; the minimizers are exactly `e^{iγ}D_n(e^{iτ}z)`; with
  `a_0 = a_1 = 1` the minimizer is unique.

**Method.** For conjugate reciprocal polynomials the inequality is a duality argument against a bounded real test
function with prescribed Fourier coefficients. The test function is the real part of `(4/π) arctan B`, where `B` is a
Schur-class function with prescribed Taylor coefficients, obtained from the Carathéodory–Fejér theorem after the
conformal map `w ↦ tan(πw/4)` from the strip `|Re w| < 1` to the disc and a coefficient-domination argument for the
Taylor series of `tan`. Arbitrary polynomials follow by averaging over the conjugate reciprocal family
`Q_θ = (e^{−iθ/2}p + e^{iθ/2}p*)/2`. The weights of `D_n` are computed explicitly
(`β_j(D_n) = tan(π(j − n/2)/(n+1)) / (π(j − n/2)) > 0`); the equality case uses the rigidity of the
Carathéodory–Fejér problem and a phase-rigidity lemma for the Taylor coefficients of `tan`.

## Status

- **Complete.** Every numbered result of §§1–7 and Appendices A–B is formalized and proved. The library
  `WeightedL1` (namespace `WL1`) has no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`, and builds with
  **no warnings** (Mathlib standard linter set; no linter suppressed).
- **The Carathéodory–Fejér theorem** (Theorem 4.2), which the paper only cites, is **proved** here, by the Schur
  algorithm (`WeightedL1/CaratheodoryFejer.lean`).
- **Main results** (`comparator/statements.lean`): 30 theorems, listed in `comparator/README.md`. They depend only on
  `propext`, `Classical.choice` and `Quot.sound`, and `lake comparator` accepts them against the self-contained
  statement file `WL1Challenge.lean` (`comparator/last_run.log`). The statements were fixed before the proofs were
  written and frozen after seven independent reviews (git tag `scaffold-reviewed`); no main statement changed
  afterwards.
- **Not formalized:** Remark 1.3 (Hardy's inequality and the asymptotics `‖D_n‖_{L¹} = (4/π²) log n + O(1)`,
  quoted from the literature) and the historical remarks of the introduction.

| Paper | Lean (`WL1.…`) |
|---|---|
| Theorem 1.1 | `theorem1_1`, `theorem1_1_weighted` (= Proposition 6.2), `theorem1_1_eq` |
| Corollary 1.2 (= Corollary 7.2 for the inequality) | `corollary7_2`, `corollary1_2_eq_iff`, `corollary1_2_unique` |
| Lemmas 2.1–2.3 | `lemma2_1_im`, `lemma2_1_symm`, `lemma2_1_norm_le`, `lemma2_2`, `lemma2_3` |
| Theorem 4.2 (Carathéodory–Fejér), Propositions 4.3, 4.4, Corollary 4.7 | `theorem4_2`, `proposition4_3`, `proposition4_4`, `corollary4_7` |
| Proposition 5.1, Lemma 6.1 | `proposition5_1`, `lemma6_1` |
| Lemmas 7.1, 7.3–7.7 | `lemma7_1`, `lemma7_1_pos`, `lemma7_3`, `lemma7_4`, `lemma7_5`, `lemma7_6`, `lemma7_7` |
| Lemmas B.1–B.6 | `lemmaB_1` … `lemmaB_6` |

Statement conventions (`WeightedL1/Defs.lean`): polynomials are `p : ℂ[X]` with an explicit degree bound `n`
(the conjugate reciprocal `p*` depends on `n`); the weights are complex-valued as in (1.2) and Lemma 2.1 proves them
real, so "`β_j ≥ 0`" is `0 ≤ beta R j` in `ComplexOrder` and sums use `(beta R j).re`; `R/|R|` is `ph ∘ R` with
`ph 0 = 0`; Taylor coefficients are `iteratedDeriv k F 0 / k!`; the operator norm of a matrix is that of
`Matrix.toEuclideanCLM`. Where the formalization is more general than the paper (minimal hypotheses), the docstring
says so: e.g. Corollary 4.7 without `σ̂(0) < 1`, Lemma 7.4 with `x < π/2`, Lemma 2.3 for every nonzero `R`.

## Errata at a glance

From `NOTEBOOK.md` (77 entries: 21 gaps, 11 typos, 29 simplifications, 16 formalization divergences; **no
erratum** — no statement of the paper is false):

- Theorem 4.2 (Carathéodory–Fejér) is only cited, and both cited references are missing from the bibliography
  (N-10, N-57); it is used in both directions.
- The positivity `α_k > 0` needed in Lemmas 7.5 and 7.7 is not justified (N-35); it follows from the nonnegative
  expansion (4.9). In the same lemmas Lemma 7.3 is applied without checking `T ≠ 0` (N-36), and Lemma 7.4 needs
  `|η_k| = α_k` also for even `k` (N-39).
- Corollary 4.7 holds without `σ̂(0) < 1`, which removes a separate case from Proposition 5.1 (N-17).
- Lemma 7.4 relies on unproved sign facts for the Taylor coefficients of `tan` (N-33); several analytic steps are
  implicit but true (N-16, N-18, N-30, N-47, N-48, N-51).
- Five cited bibliography keys are missing; the restated Lemmas 2.1–2.3 print as "Lemma A.1–A.3" (N-44, N-57).

A corrected version of the paper incorporating the notebook's changes with minimal edits is in
[`fixed/weighted_l1_fixed.pdf`](fixed/weighted_l1_fixed.pdf) (its TeX source, the version with the changes marked in
red, the change list and an independent audit are kept locally).

## Proof routes that differ from the paper

- **Carathéodory–Fejér by the Schur algorithm**: `T_d` is multiplicative on power series, Möbius maps of matrix
  contractions are contractions (`‖(1+āX)u‖² − ‖(X+a)u‖² = (1−|a|²)(‖u‖² − ‖Xu‖²)`), and Schwarz's lemma moves
  between levels `d+1` and `d`.
- **`H_*` as a Herglotz integral** `(2π)⁻¹∫ σ(t)(e^{it}+z)/(e^{it}−z) dt` instead of a power series; its jet comes
  from a finite geometric expansion.
- **Jets instead of power-series composition**: `HasJet F d c` (`F = ∑_{k≤d} c_k z^k + O(z^{d+1})`) with a calculus
  of sums, products, inverses and compositions; Lemma 4.6 expands `tan` at the constant terms; Lemma B.2 follows.
- **Lemma 7.4** by induction on `k` after rotating `u_1` to `v_1 > 0`, with the derivative polynomials of `tan`.
- **Lemma 7.6** with parity-split sums instead of a permutation of rows and columns; Lemma B.5 for periodic
  functions on `ℝ`.

## Layout

| Path | Content |
|---|---|
| `WeightedL1/Defs.lean` | statement-level definitions (imports only Mathlib; copied verbatim into `WL1Challenge.lean`) |
| `WeightedL1/**` | the formalization, one or more files per blueprint module (table below) |
| `blueprint/` | `README.md` (design, conventions, modules, dependency graph), one detailed doc per module (M01–M13), agent guides `GUIDE_*.md`, `QUALITY_PASS.md` |
| `reviews/` | independent referee reports on the blueprint and scaffold (`rv1`–`rv6` by module group, `rv7` on interfaces) |
| `comparator/`, `WL1Challenge.lean`, `WL1Solution.lean` | main statements, comparator configuration, axioms and log |
| `NOTEBOOK.md` | errata, gaps, simplifications and divergences, each with its TeX change |
| `fixed/weighted_l1_fixed.pdf` | the corrected paper |
| `formalization.yaml` | metadata ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4) |
| `scripts/` | statement-freeze check, challenge generator, worktree and merge helpers, comparator sandbox wrapper |

| Module | Lean | Content |
|---|---|---|
| M01 | `Fourier.lean` | circle integrals, orthogonality, polynomials on the circle, `L¹` norm API |
| M02 | `Weights.lean` | Lemmas 2.1–2.3, B.6 |
| M03 | `Toeplitz.lean`, `Toeplitz/` | Toeplitz matrices of power series, contractions, Möbius maps, Lemmas B.3, 7.6 |
| M04 | `Jets.lean` | jets at `0`, Taylor coefficients of analytic functions, Lemma B.2 |
| M05 | `Strip.lean` | complex `tan`/`arctan` between the strip and the disc, Lemma B.1 |
| M06 | `TanSeries.lean` | derivative polynomials of `tan`, jet majorization, Lemma 7.4 |
| M07 | `CaratheodoryFejer.lean`, `CaratheodoryFejer/` | Theorem 4.2 (Schur algorithm), Proposition 4.3 |
| M08 | `Herglotz.lean`, `Herglotz/` | `H_*`, Lemmas 4.5, 4.6, Proposition 4.4, Corollary 4.7 |
| M09 | `ConjRecip.lean` | `σ_*`, `σ_n`, centred trigonometric polynomials, Proposition 5.1 |
| M10 | `Arbitrary.lean` | `Q_θ`, Lemmas 6.1, B.4, Proposition 6.2, Theorem 1.1 |
| M11 | `Dirichlet.lean` | the Dirichlet kernel on the circle, Lemma 7.1, Corollary 7.2 |
| M12 | `Rigidity.lean` | Lemmas 7.3, B.5 |
| M13 | `Equality.lean`, `Equality/` | Lemmas 7.5, 7.7, Corollary 1.2 |

## Building

Lean `v4.36.0`, Mathlib `v4.36.0`:

```sh
lake exe cache get
lake build
lake comparator --config comparator/config.json   # see comparator/README.md
```

## Quality pass (Tau Ceti filters)

Final pass over the whole library (25 files, 8.6k lines, 564 theorems), with the checks Q1–Q5 of Tau Ceti's
pull-request template (`blueprint/QUALITY_PASS.md`): `lake build` with the Mathlib standard linter set gives 0
warnings; `#lint in WeightedL1` (15 linters) 0 errors; every file is a Lean `module` with a copyright header and a
module docstring; no declaration exceeds 50 lines; Mathlib and project duplicates removed (Q1, Q2); hypotheses
derivable from others dropped from helpers (Q3; `declined` for the 30 frozen main statements, several of which
keep a hypothesis that is derivable from the others, as in the paper — NOTEBOOK N-75–N-77);
`scripts/check_statements.py scaffold-reviewed` accepts only the
approved helper changes listed in its `APPROVED` table; the 30 main statements are unchanged and `lake comparator`
accepts them after the pass.

## Credits

Formalized with Claude (Anthropic) in Claude Code, directed by J. Ortega-Cerdà: a coordinating session, blueprint
and referee agents, and implementation by cheaper models in parallel git worktrees (`formalization.yaml`).
License: Apache-2.0.

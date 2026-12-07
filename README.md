# A weighted L¹ lower bound for polynomials — Lean 4 formalization

A Lean 4 / Mathlib formalization of the paper

> J. Gómez-Serrano, J. Ortega-Cerdà and Z. Tamura, *A weighted L¹ lower bound for polynomials*
> (version of December 7, 2026).

Repository: <https://github.com/joaquimortega/weighted-l1-dirichlet>.

**Numbering.** Statement, equation, section, page and line numbers in this repository, and the Lean names
derived from them (`theorem1_2`, `corollary2_7`, `lemma3_4`, …), are those of the version of December 7, 2026.
The formalization was written from the version of November 30, 2026, which has the same theorems in a different
order; [`blueprint/NUMBERING.md`](blueprint/NUMBERING.md) gives the correspondence of statements, equations,
sections and Lean names.

## What the paper proves

With the normalized norm `‖p‖_{L¹} = (2π)⁻¹ ∫₀^{2π} |p(e^{it})| dt`:

- **Theorem 1.2.** The Dirichlet kernel `D_n(z) = 1 + z + ⋯ + z^n` minimizes the `L¹` norm among polynomials of
  degree `n` whose coefficients have modulus `≥ 1`; the minimizers are exactly `e^{iγ}D_n(e^{iτ}z)`; with
  `a_0 = a_1 = 1` the minimizer is unique.
- **Theorem 1.3.** For a nonzero palindromic polynomial `R(z) = ∑_{j=0}^n b_j z^j` with `b_j = b_{n−j} ≥ 0`, define
  the weights `β_j(R) = (2π)⁻¹ ∫₀^{2π} e^{ijt} conj(R(e^{it}))/|R(e^{it})| dt` (the first variation of `‖R‖_{L¹}` in
  the direction `z^j`). Then `β_j(R) ≥ 0` for all `j` if and only if every `p = ∑_{j=0}^n a_j z^j` with
  `|a_j| ≥ b_j` has `‖p‖_{L¹} ≥ ‖R‖_{L¹}`; in that case every polynomial of degree `≤ n` satisfies the weighted
  inequality `‖p‖_{L¹} ≥ ∑_j β_j(R)|a_j|`, with equality for `p = R` — a finite-degree analogue of the
  Hardy–Littlewood–Fejér inequality.

**Method.** For conjugate reciprocal polynomials the inequality is a duality argument against a bounded real test
function with prescribed Fourier coefficients (§2.1, §2.2). The test function is the real part of
`(4/π) arctan B`, where `B` is a Schur-class function with prescribed Taylor coefficients, obtained from the
Carathéodory–Fejér theorem after the conformal map `w ↦ tan(πw/4)` from the strip `|Re w| < 1` to the disc and a
coefficient-domination argument for the Taylor series of `tan`. Arbitrary polynomials follow by averaging over the
conjugate reciprocal family `Q_θ = (e^{−iθ/2}p + e^{iθ/2}p*)/2` (§2.3). The weights of `D_n` are computed explicitly
(`β_j(D_n) = tan(π(j − n/2)/(n+1)) / (π(j − n/2)) > 0`, §3.1); the equality case uses the rigidity of the
Carathéodory–Fejér problem and a phase-rigidity lemma for the Taylor coefficients of `tan` (§3.2).

## Status

- **Complete.** Theorems 1.2 and 1.3 and every numbered result of §§2–3 and Appendices A–B are formalized and
  proved. The library `WeightedL1` (namespace `WL1`) has no `sorry`, `admit`, `axiom`, `native_decide` or
  `set_option`, and builds with **no warnings** (Mathlib standard linter set; no linter suppressed).
- **Proved here, cited or stated without proof in the paper:** the Carathéodory–Fejér theorem (Theorem 2.2,
  proved by the Schur algorithm, `WeightedL1/CaratheodoryFejer.lean`); the conformal equivalence
  `Φ(w) = tan(πw/4)` between the strip and the disc used in §2.1.2 (`strip_conformal`); Lemma A.1 ("trivial"),
  Lemma B.3 ("a direct computation") and Lemma B.4 ("immediate").
- **Main results** (`comparator/statements.lean`): 30 theorems, listed in `comparator/README.md`. They depend only on
  `propext`, `Classical.choice` and `Quot.sound`, and `lake comparator` accepts them against the self-contained
  statement file `WL1Challenge.lean` (`comparator/last_run.log`). The statements were fixed before the proofs were
  written and frozen after seven independent reviews (git tag `scaffold-reviewed`); no main statement changed
  afterwards (the renumbering of December 7 changed names and docstrings only; `scripts/check_statements.py`
  compares the statements with the frozen ones up to the renaming).
- **Not formalized:** the statements quoted from the literature in the introduction — Conjecture 1.1
  (Littlewood's conjecture) and the inequality (1.2), Remark 1.4 (Hardy's inequality and the asymptotics
  `‖D_n‖_{L¹} = (4/π²) log n + O(1)`) — and the historical remarks.

| Paper | Lean (`WL1.…`) |
|---|---|
| Theorem 1.2 (Corollary 3.2 is its inequality (1.3)) | `corollary3_2`, `theorem1_2_eq_iff`, `theorem1_2_unique` |
| Theorem 1.3 | `theorem1_3`, `theorem1_3_weighted` (= Proposition 2.10), `theorem1_3_eq` |
| Theorem 2.2 (Carathéodory–Fejér), Propositions 2.3, 2.4 | `theorem2_2`, `proposition2_3`, `proposition2_4` |
| Lemmas 2.5, 2.6, Corollary 2.7 | `lemma2_5`, `lemma2_6`, `lemma2_6_pos`, `corollary2_7` |
| Proposition 2.8, Lemma 2.9, Proposition 2.10 | `proposition2_8`, `lemma2_9`, `theorem1_3_weighted` |
| Lemma 3.1, Corollary 3.2 | `lemma3_1`, `lemma3_1_pos`, `corollary3_2` |
| Lemmas 3.3–3.7 | `lemma3_3`, `lemma3_4`, `lemma3_5`, `lemma3_6`, `lemma3_7` |
| Lemmas A.1–A.3 | `lemmaA_1_im`, `lemmaA_1_symm`, `lemmaA_1_norm_le`, `lemmaA_2`, `lemmaA_3` |
| Lemmas B.1–B.5 | `lemmaB_1` … `lemmaB_5` |
| the conformal map `Φ` of §2.1.2, (2.5) | `strip_conformal` |
| the definitions: `‖·‖_{L¹}`, `β_j(R)` (1.5), `R` (1.4), `p*`, `D_n`, the Schur class (Definition 2.1), `T_d(c)` | `l1Norm`, `beta`, `IsRefPoly`, `conjRecip`, `dirichlet`, `SchurClass`, `toeplitz`, `opNorm` |

Statement conventions (`WeightedL1/Defs.lean`): polynomials are `p : ℂ[X]` with an explicit degree bound `n`
(the conjugate reciprocal `p*` depends on `n`); the weights are complex-valued as in (1.5) and Lemma A.1 proves them
real, so "`β_j ≥ 0`" is `0 ≤ beta R j` in `ComplexOrder` and sums use `(beta R j).re`; `R/|R|` is `ph ∘ R` with
`ph 0 = 0`; Taylor coefficients are `iteratedDeriv k F 0 / k!`; the operator norm of a matrix is that of
`Matrix.toEuclideanCLM`; a bounded real function on the circle is a measurable `σ : ℝ → ℝ` with `|σ| ≤ 1`
everywhere.

## How the formalization differs from the text

`NOTEBOOK.md` records every difference, entry by entry (47 entries: 5 results proved here that the paper cites or
states without proof, 25 simplifications or strengthenings, 16 formalization divergences, 1 minor implicit step).
No statement of the paper is false, and no difference affects Theorems 1.2 and 1.3, which are formalized as
printed. In short:

- **Stronger statements.** Where a hypothesis of the paper is not needed, the Lean statement of an auxiliary
  result drops it and its docstring says so: for instance Lemma 3.4 for `0 ≤ x < π/2` (the paper: `x < π/4`),
  Lemma A.3 for every nonzero `R`, Lemma A.2 for every `R` of degree `≤ n`, Propositions 2.3 and 2.4 without
  the sign hypotheses that follow from the others.
- **Different proof routes** (all "trivial divergences" in the sense of the paper's AI statement):
  - *Carathéodory–Fejér by the Schur algorithm*: `T_d` is multiplicative on power series, Möbius maps of matrix
    contractions are contractions (`‖(1+āX)u‖² − ‖(X+a)u‖² = (1−|a|²)(‖u‖² − ‖Xu‖²)`), and Schwarz's lemma moves
    between levels `d+1` and `d`.
  - *`H_*` as a Herglotz integral* `(2π)⁻¹∫ σ(t)(e^{it}+z)/(e^{it}−z) dt` instead of a power series; its jet comes
    from a finite geometric expansion.
  - *Jets instead of power-series composition*: `HasJet F d c` (`F = ∑_{k≤d} c_k z^k + O(z^{d+1})`) with a calculus
    of sums, products, inverses and compositions; Lemma 2.6 expands `tan` at the constant terms; Lemma B.1 follows.
  - *Lemma 3.4* by induction on `k` after rotating `u_1` to `v_1 > 0`, with the derivative polynomials of `tan`
    (the paper: the recursion `(r+1)c_{r+1} = ∑ c_j c_{r−j}` from `tan′ = 1 + tan²`).
  - *Lemma 3.6* with parity-split sums instead of a permutation of rows and columns.
- **History.** The first edition of the notebook (77 entries on the version of November 30) listed gaps, typos
  and possible simplifications; the version of December 7 adopts 25 of its 58 remarks on the text and makes 9
  moot (table at the end of `NOTEBOOK.md`), and the remaining ones are the simplifications listed there.

## Layout

| Path | Content |
|---|---|
| `WeightedL1/Defs.lean` | statement-level definitions (imports only Mathlib; copied verbatim into `WL1Challenge.lean`) |
| `WeightedL1/**` | the formalization, one or more files per blueprint module (table below) |
| `blueprint/` | `README.md` (design, conventions, modules, dependency graph), `NUMBERING.md` (old ↔ new numbering), one detailed doc per module (M01–M13), agent guides `GUIDE_*.md`, `QUALITY_PASS.md` |
| `reviews/` | independent referee reports on the blueprint and scaffold (`rv1`–`rv6` by module group, `rv7` on interfaces); written before the renumbering, see `reviews/README.md` |
| `comparator/`, `WL1Challenge.lean`, `WL1Solution.lean` | main statements, comparator configuration, axioms and log |
| `NOTEBOOK.md` | differences between the formalization and the text; record of the remarks on the earlier version |
| `formalization.yaml` | metadata ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4) |
| `scripts/` | statement-freeze check, challenge generator, blueprint statement sync, worktree and merge helpers, comparator sandbox wrapper |

| Module | Lean | Content |
|---|---|---|
| M01 | `Fourier.lean` | circle integrals, orthogonality, polynomials on the circle, `L¹` norm API |
| M02 | `Weights.lean` | Lemmas A.1–A.3, B.5 |
| M03 | `Toeplitz.lean`, `Toeplitz/` | Toeplitz matrices of power series, contractions, Möbius maps, Lemmas B.2, 3.6 |
| M04 | `Jets.lean` | jets at `0`, Taylor coefficients of analytic functions, Lemma B.1 |
| M05 | `Strip.lean` | complex `tan`/`arctan` between the strip and the disc (`strip_conformal`) |
| M06 | `TanSeries.lean` | derivative polynomials of `tan`, jet majorization, Lemma 3.4 |
| M07 | `CaratheodoryFejer.lean`, `CaratheodoryFejer/` | Theorem 2.2 (Schur algorithm), Proposition 2.3 |
| M08 | `Herglotz.lean`, `Herglotz/` | `H_*`, Lemmas 2.5, 2.6, Proposition 2.4, Corollary 2.7 |
| M09 | `ConjRecip.lean` | `σ_*`, `σ_n`, centred trigonometric polynomials, Proposition 2.8 |
| M10 | `Arbitrary.lean` | `Q_θ`, Lemmas 2.9, B.3, Proposition 2.10, Theorem 1.3 |
| M11 | `Dirichlet.lean` | the Dirichlet kernel on the circle, Lemma 3.1, Corollary 3.2 |
| M12 | `Rigidity.lean` | Lemmas 3.3, B.4 |
| M13 | `Equality.lean`, `Equality/` | Lemmas 3.5, 3.7, Theorem 1.2 |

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

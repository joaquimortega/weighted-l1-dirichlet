# Blueprint: *A weighted L¹ lower bound for polynomials* in Lean

Numbering old → new (version of November 30 → version of December 7): see [`NUMBERING.md`](NUMBERING.md).

Source: the version of December 7, 2026, by J. Gómez-Serrano, J. Ortega-Cerdà and Z. Tamura,
snapshot `literature/main_2026-12-07.tex` (1857 lines; sha256 in `literature/SHA256SUMS`).
**The snapshot is the authoritative source**; all TeX line numbers below refer to it.  Page
numbers refer to the PDF built from it (28 pages; build it with `latexmk -pdf` in a scratch copy
if you need page renders).  The blueprint was first written against the version of November 30,
2026 (snapshot `literature/main_2026-11-30.tex`, 1989 lines); all references have been converted
to the December 7 numbering.
Numbering: Theorem 1.2, Theorem 1.3, Remark 1.4, the definition of `p*` (§1, "Main ideas of the
proof"), Definition 2.1, Theorem 2.2 (Carathéodory–Fejér), Propositions 2.3, 2.4, Lemmas 2.5, 2.6,
Corollary 2.7, Proposition 2.8, Lemma 2.9, Proposition 2.10, Lemma 3.1, Corollary 3.2,
Lemmas 3.3–3.7, Appendix A (Lemmas A.1–A.3 and the proofs of A.2, A.3; the December 7 version
omits the proof of A.1), Lemmas B.1–B.5, and the conformal map `Φ(w) = tan(πw/4)` of §2.1.2, (2.5)
(used there without proof; Lemma B.1 of the November 30 version).

Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`), prebuilt in `.lake/packages` (a symlink to a
shared store).  **Never run `lake update`, `lake exe cache get` or anything that writes into
`.lake/packages`**: the store is shared with other projects.

## 1. Scope

Everything in §§1–3 and the appendices is in scope and is proved: Theorem 1.3, Theorem 1.2, all
lemmas, propositions and corollaries, including the classical **Carathéodory–Fejér theorem**
(Theorem 2.2), which the paper only cites; it is proved here by the Schur algorithm (module M07).
Not formalized: Conjecture 1.1 (Littlewood's conjecture, quoted from the literature), Remark 1.4
(Hardy's inequality and the asymptotics `‖D_n‖ = (4/π²) log n + O(1)` are quoted from the
literature) and the historical remarks of the introduction.

## 2. Design decisions (binding)

1. **Definitions** used in main statements live in `WeightedL1/Defs.lean` (imports only Mathlib;
   copied verbatim into the comparator challenge file).  Only the owner of M00 (the coordinator)
   edits it; propose changes in your doc ("Requests").  Read it now: `ph`, `l1Norm`, `beta`,
   `IsRefPoly`, `conjRecip`, `dirichlet`, `fourierCoeffR`, `realTrig`, `SchurClass`, `taylorCoeff`,
   `toeplitz`, `opNorm`, `strip`.
2. **Polynomials** are `p : ℂ[X]` with an explicit degree bound `n` (`p.natDegree ≤ n`); `a_j` is
   `p.coeff j`.  `p*` is `conjRecip n p`.  The circle is `t ↦ exp (↑t * I)`, `t ∈ [0, 2π]`, and
   all circle integrals are `∫ t in (0 : ℝ)..2 * π` normalized by `(2 * π)⁻¹`.
3. **Weights** `beta R j : ℂ` are complex-valued, as in (1.5); Lemma A.1 proves them real.  Main
   statements use `(beta R j).re` inside sums and `0 ≤ beta R j` (`ComplexOrder`: real and
   nonnegative) for "`β_j(R) ≥ 0`".  `R/|R|` is `ph ∘ R` (`ph 0 = 0`).
4. **Real functions on the circle** (`σ`, `σ_*`, `σ_n`, `g`): plain `σ : ℝ → ℝ`, `Measurable σ`,
   `∀ t, |σ t| ≤ 1` (everywhere), interval integrals over `[0, 2π]`; `2π`-periodicity is assumed
   only where shifts are used.  No `L^∞`/`AddCircle` classes.  Fourier coefficients:
   `fourierCoeffR σ k` (`k : ℤ`, complex).  Hypotheses "`σ̂(k) ≥ 0`" use `ComplexOrder`.
5. **Taylor coefficients.** At statement level: `taylorCoeff F k = iteratedDeriv k F 0 / k!`.
   Internally there is **one** notion of "agrees to order `d`" (module M04):
   ```
   def HasJet (F : ℂ → ℂ) (d : ℕ) (c : ℕ → ℂ) : Prop :=
     (fun z => F z - ∑ k ∈ Finset.range (d + 1), c k * z ^ k) =O[𝓝 0] fun z => z ^ (d + 1)
   ```
   (a big-O statement: no power-series composition is ever needed).  For `F` analytic at `0`,
   `HasJet F d c ↔ ∀ k ≤ d, taylorCoeff F k = c k` (`hasJet_iff_taylorCoeff`).  Algebra of jets
   is done with `PowerSeries ℂ`: a jet `c` is identified with `PowerSeries.mk c`; products are
   products of power series (only coefficients `≤ d` matter).
6. **Matrices**: `toeplitz d c : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ`, norm `opNorm` (the
   operator norm of `Matrix.toEuclideanCLM`; Mathlib's scoped `Matrix.Norms.L2Operator` instance
   gives the same number, `Matrix.cstar_norm_def`, and may be opened locally in proofs).
7. **Phase rigidity etc. are algebraic.**  Taylor coefficients of `tan` at a real point `x` are
   `tanPoly r` evaluated at `tan x`, divided by `r!`, where `tanPoly 0 = X`,
   `tanPoly (r+1) = derivative (tanPoly r) * (1 + X^2)` has nonnegative coefficients (M06).  The
   composition `tan ∘ F` has the jet `∑_{r ≤ d} (tan^{(r)}(F 0)/r!) (f - F 0)^r` (M04 `HasJet.comp`).
8. **No axioms, no `sorry` in finished work, no `native_decide`, no `set_option` of linters.**
   Linter warnings are fixed in the code (Mathlib standard set, see `lakefile.toml`).
9. **Files**: every file is a Lean `module` (`module`, `public import …`,
   `@[expose] public section` / `public noncomputable section` as needed), with the Mathlib-style
   copyright header of `Defs.lean` and a module docstring; namespace `WL1`; lines ≤ 100 chars;
   declarations ≤ ~100 lines (split into named helpers); files ≤ 1500 lines.
10. **Main statements**: `comparator/statements.lean` contains the exact docstring + statement of
    every main result.  Each must appear **verbatim** (docstring and statement up to ` :=`) in
    exactly one project file (the module listed below).  Do not reformat them.

## 3. Modules

| Id | File(s) `WeightedL1/…` | Content | Main results | Depends on |
|---|---|---|---|---|
| M00 | `Defs.lean` | statement-level definitions | — | Mathlib |
| M01 | `Fourier.lean` | circle integrals, orthogonality, polynomials on the circle, `l1Norm` API, centred trig polynomials, shifts | — | M00 |
| M02 | `Weights.lean` | Lemmas A.1–A.3, B.5 (Appendix A) | `lemmaA_1_im`, `lemmaA_1_symm`, `lemmaA_1_norm_le`, `lemmaA_2`, `lemmaA_3`, `lemmaB_5` | M01 |
| M03 | `Toeplitz.lean` | Toeplitz matrices as a ring hom from power series, contractions, domination, Möbius maps of contractions, Lemmas B.2, 3.6 | `lemmaB_2`, `lemma3_6` | M00 |
| M04 | `Jets.lean` | `HasJet` calculus, Taylor coefficients of analytic functions, Lemma B.1 | `lemmaB_1` | M00 |
| M05 | `Strip.lean` | complex `tan`/`arctan` between the strip and the disc, the conformal map `Φ` of §2.1.2 (Lemma B.1 of the November 30 version) | `strip_conformal` | M00 |
| M06 | `TanSeries.lean` | `tanPoly`, derivatives of `tan`, positivity, jet majorization (core of Lemma 2.6), Lemma 3.4 | `lemma3_4` | M04 |
| M07 | `CaratheodoryFejer.lean` | Theorem 2.2 (Schur algorithm), Proposition 2.3 | `theorem2_2`, `proposition2_3` | M03, M04 |
| M08 | `Herglotz.lean` | `herglotz σ` (= `H_*`), Fourier coefficients of analytic functions on circles, Lemmas 2.5, 2.6, Proposition 2.4, Corollary 2.7 | `proposition2_4`, `corollary2_7` | M01, M04–M07 |
| M09 | `ConjRecip.lean` | `σ_*`, `σ_n`, centred trigonometric polynomials `T`, `V`, Proposition 2.8 | `proposition2_8` | M01, M02, M08 |
| M10 | `Arbitrary.lean` | `Q_θ`, Lemma 2.9, Lemma B.3, Proposition 2.10, Theorem 1.3 | `lemma2_9`, `lemmaB_3`, `theorem1_3`, `theorem1_3_weighted`, `theorem1_3_eq` | M02, M09 |
| M11 | `Dirichlet.lean` | the Dirichlet kernel on the circle, its signs, Lemma 3.1, Corollary 3.2 | `lemma3_1`, `lemma3_1_pos`, `corollary3_2` | M01, M02, M10 |
| M12 | `Rigidity.lean` | Lemma 3.3, Lemma B.4 | `lemma3_3`, `lemmaB_4` | M01, M05, M07, M08 |
| M13 | `Equality.lean` | Lemmas 3.5, 3.7, Theorem 1.2 | `lemma3_5`, `lemma3_7`, `theorem1_2_eq_iff`, `theorem1_2_unique` | M03, M06, M08–M12 |

A module may be split into several files `WeightedL1/<Module>/<Part>.lean` (keep `<Module>.lean`
as the file importing the parts).  The root file `WeightedL1.lean` imports every module.

**Blueprint owners.**  A: M01, M02.  B: M03, M07.  C: M04, M05, M06.  D: M08, M12.  E: M09, M10.
F: M11, M13.

## 4. Mathematical route (summary; details in the module docs)

* **Theorem 2.2 (Carathéodory–Fejér) by the Schur algorithm**, induction on `d`, both directions
  together.  Ingredients: (i) `toeplitz d` is multiplicative: `T_d(fg) = T_d(f) T_d(g)` for power
  series (Cauchy product); (ii) for a matrix `X` with `‖X‖ ≤ 1` and `|a| < 1`, the Möbius transform
  `(X + a)(1 + āX)⁻¹` is a contraction, by the identity
  `‖(1 + āX)u‖² − ‖(X + a)u‖² = (1 − |a|²)(‖u‖² − ‖Xu‖²)`; (iii) `T_{d+1}(0, c'_0, …, c'_d)` has
  the same norm as `T_d(c')`; (iv) Schwarz's lemma (`Complex.norm_dslope_le_div_of_mapsTo_ball`)
  and the maximum modulus principle.  If `|c_0| = 1`, both sides force `c_k = 0` for `k ≥ 1`.
  If `|c_0| < 1`, `F ↦ (F − c_0)/(z(1 − c̄_0 F))` and `G ↦ (zG + c_0)/(1 + c̄_0 zG)` move between
  level `d + 1` and level `d`.
* **Lemma 2.5** via the Herglotz integral `H_*(z) = (2π)⁻¹ ∫ σ(t) (e^{it}+z)/(e^{it}−z) dt`
  (equal to `σ̂(0) + 2∑ σ̂(k) z^k`): `Re((e^{it}+z)/(e^{it}−z)) = (1−|z|²)/|e^{it}−z|² > 0`, with
  mean `1`, so `|Re H_*| ≤ 1`, strictly by `0 ≤ σ̂(0) < 1`.  The jet of `H_*` comes from the finite
  geometric expansion of the kernel (no series manipulation).
* **Lemma 2.6** via jets: `tan ∘ (π/4 · h)` has jet `∑_r t_r(πμ/4) (π/4 (h − μ))^r` with
  `t_r(x) = tanPoly r (tan x) / r!`; coefficientwise majorization by the same expression for `H_*`
  (`|t_r(πμ/4)| ≤ t_r(πσ̂(0)/4)` since `|μ| ≤ σ̂(0)`, `tanPoly r` has nonnegative coefficients).
* **Corollary 2.7**: `(2π)⁻¹ ∫ H(re^{it}) e^{−ikt} dt = taylorCoeff H k · r^k` (`k ≥ 0`) and `0`
  (`k < 0`) for `H` analytic on `𝔻`, `0 < r < 1` (`Complex.hasSum_taylorSeries_on_ball`, termwise
  integration); then orthogonality and `r → 1`.  The case `σ̂(0) = 1` (where Proposition 2.4 does
  not apply) is trivial: `σ = 1` a.e., and `|ξ₀| = |T̂(0)| ≤ ‖T‖_{L¹}`.
* **Lemma 3.4** by induction on `k` after rotating `u_1` to `v_1 > 0`: the `k`-th coefficient is
  `c_1 u_k + ρ_k(u_1, …, u_{k−1})`, and `ρ_k ≥ c_k v_1^k > 0` forces `u_k = v_k` (rotated).

## 5. Shared internal interfaces (names are binding; exact forms are fixed by the owner's doc)

These are used across owners.  The owner states them in the scaffold; users cite them by name.
If you need a different form, write a request.  All in namespace `WL1`.

**M01 (owner A)** — `Fourier.lean`
* `integral_exp_int_mul (k : ℤ) : ∫ t in (0 : ℝ)..2 * π, exp (↑k * ↑t * I) = if k = 0 then (2 * π : ℂ) else 0`.
* `eval_circle (hp : p.natDegree ≤ n) (t : ℝ) : p.eval (exp (↑t * I)) = ∑ j ∈ range (n + 1), p.coeff j * exp (↑j * ↑t * I)`.
* `norm_coeff_le_l1Norm (p : ℂ[X]) (j : ℕ) : ‖p.coeff j‖ ≤ l1Norm p`.
* `l1Norm_C_mul`, `l1Norm_neg`, `l1Norm_sub_le` (`|‖p‖ − ‖q‖| ≤ ‖p − q‖`), `l1Norm_add_le`,
  `l1Norm_nonneg`, `l1Norm_pos (hp : p ≠ 0)`.
* `l1Norm_comp_rotate (p : ℂ[X]) (τ : ℝ) : l1Norm (p.comp (C (exp (↑τ * I)) * X)) = l1Norm p` and
  `eval_comp_rotate`.
* `conjRecip_eval_circle (hp : p.natDegree ≤ n) : (conjRecip n p).eval (exp (↑t * I)) = exp (↑n * ↑t * I) * conj (p.eval (exp (↑t * I)))`,
  `coeff_conjRecip`, `natDegree_conjRecip_le`, `conjRecip_conjRecip`, `l1Norm_conjRecip`.
* `fourierCoeffR_shift (hσ : Function.Periodic σ (2 * π)) (θ : ℝ) (k : ℤ) : fourierCoeffR (fun t => σ (t + θ)) k = exp (↑k * ↑θ * I) * fourierCoeffR σ k`.
* `fourierCoeffR_neg`: `fourierCoeffR σ (-k) = conj (fourierCoeffR σ k)`; `norm_fourierCoeffR_le`.
* `integral_realTrig_mul (d) (ξ₀) (ξ) {σ} (hσ : IntervalIntegrable σ volume 0 (2 * π)) :
  (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * σ t =
  ξ₀ * (fourierCoeffR σ 0).re + 2 * ∑ k ∈ Finset.Icc 1 d, (ξ k * conj (fourierCoeffR σ k)).re`
  (Fourier orthogonality; for bounded measurable `σ` use `intervalIntegrable_of_abs_le`), and
  `abs_integral_mul_le (hab : a ≤ b) (hT : IntervalIntegrable T volume a b) (hσ : ∀ t, |σ t| ≤ M) :
  |∫ t in a..b, T t * σ t| ≤ M * ∫ t in a..b, |T t|`.
* `intervalIntegrable_…` helpers as needed.

**M03 (owner B)** — `Toeplitz.lean`
* `toeplitz_mul (f g : PowerSeries ℂ) : toeplitz d (fun k => PowerSeries.coeff k (f * g)) = toeplitz d (fun k => PowerSeries.coeff k f) * toeplitz d (fun k => PowerSeries.coeff k g)`.
* `opNorm_le_one_iff`, `opNorm_toeplitz_le_of_norm_le` (entrywise domination: `‖c k‖ ≤ ‖a k‖` and
  `a k` real nonneg for `k ≤ d` ⇒ `opNorm (toeplitz d c) ≤ opNorm (toeplitz d a)`),
  `opNorm_toeplitz_smul`, `opNorm_toeplitz_congr` (only coefficients `≤ d` matter).
* `lemmaB_2`, `lemma3_6`.

**M04 (owner C)** — `Jets.lean`
* `HasJet` (definition above); `HasJet.congr_coeff`, `HasJet.congr_eventuallyEq`, `HasJet.unique`,
  `HasJet.mono`, `HasJet.apply_zero`, `hasJet_const`, `hasJet_id`, `hasJet_polynomial`,
  `HasJet.add`, `HasJet.sub`, `HasJet.const_mul`, `HasJet.mul` (power-series form),
  `HasJet.inv` (constant term `≠ 0`), `HasJet.mul_X` (`z · G` shifts the jet), `HasJet.comp`
  (with `ψ` analytic at `F 0`), `hasJet_iff_taylorCoeff`, `AnalyticAt.hasJet_taylorCoeff`,
  `lemmaB_1`.

**M05 (owner C)** — `Strip.lean`
* `strip_conformal`; `differentiableOn_arctan_ball`, `arctan_tan_eq` (on `|Re w| < π/2`),
  `abs_re_arctan_lt (hz : ‖z‖ < 1) : |(arctan z).re| < π / 4`,
  `norm_tan_lt_one (hw : |w.re| < π / 4) : ‖tan w‖ < 1`,
  `exists_abs_re_arctan_le (hρ : ρ < 1) : ∃ M < π / 4, ∀ z, ‖z‖ ≤ ρ → |(arctan z).re| ≤ M`.

**M06 (owner C)** — `TanSeries.lean`
* `tanPoly : ℕ → ℂ[X]` (or `ℕ[X]`), `iteratedDeriv_tan` (`cos z ≠ 0`), `tanCoeff (x : ℝ) (r : ℕ) : ℝ`,
  `tanCoeff_nonneg`, `tanCoeff_pos` (`0 < x < π/2`), `tanCoeff_zero_even`, `tanCoeff_zero_odd_pos`,
  `abs_tanCoeff_le` (`|x| ≤ y < π/2`), `hasJet_tan_comp` (jet of `tan ∘ F` with real `F 0`),
  majorization lemmas, `tanJet_odd` (odd jets stay odd), `lemma3_4`.

**M07 (owner B)** — `theorem2_2`, `proposition2_3`; `SchurClass.mul_const`, scaling helpers.

**M08 (owner D)** — `Herglotz.lean`
* `herglotz (σ : ℝ → ℝ) (z : ℂ) : ℂ` (in `Herglotz/Basic.lean`); `hasJet_herglotz`, `taylorCoeff_herglotz`
  (the jet `σ̂(0), 2σ̂(1), …`); `lemma2_5` (analytic on `𝔻`, `|Re| < 1`, `tan(π/4 · H_*)`
  in `𝒮`, jet `σ̂(0), 2σ̂(1), …`); `lemma2_6` (`0 ≤ α_k`, `|η_k| ≤ α_k`, `k ≤ d`);
  `lemma2_6_pos` (`α_k > 0` when `σ̂(k) > 0`, resp. `σ̂(0) > 0` for `k = 0`);
  `circleCoeff_eq_taylorCoeff` (Fourier coefficients of `t ↦ H(re^{it})`);
  `integral_realTrig_mul_re_of_jet` (the computation (2.17) for any `H` analytic on `𝔻` with the
  given jet); `proposition2_4`, `corollary2_7`.

**M09 (owner E)** — `ConjRecip.lean`
* `sigmaEven (m : ℕ) (R : ℂ[X]) (t : ℝ) : ℝ` (`σ_*`), `sigmaOdd (n : ℕ) (R : ℂ[X]) (t : ℝ) : ℝ`
  (`σ_n`), their measurability, bounds, periodicity and Fourier coefficients
  (`fourierCoeffR_sigmaEven`: `= beta R (m + k)` for `k ≤ m`; `fourierCoeffR_sigmaOdd`: `= beta R ((n+k)/2)`
  for odd `k ≤ n`, `0` for even `k`); the centred trigonometric polynomials as `realTrig`
  (`realTrig_centeredEven`, `realTrig_centeredOdd`) with their `L¹` identities; `proposition2_8`.

**M10 (owner E)** — `Arbitrary.lean`
* `Qθ (n : ℕ) (p : ℂ[X]) (θ : ℝ) : ℂ[X]`, `conjRecip_Qθ`, `coeff_Qθ`, `continuous_l1Norm_Qθ`,
  `lemma2_9` (stated with the explicit formula of `Q_θ`, as pinned), `lemmaB_3`,
  `theorem1_3_weighted`, `theorem1_3`, `theorem1_3_eq`.

**M11 (owner F)** — `Dirichlet.lean`: `dirichlet_eval_circle`, `sigmaEven_dirichlet`,
`sigmaOdd_dirichlet` (explicit signs), `lemma3_1`, `lemma3_1_pos`, `corollary3_2`.

**M12 (owner D)** — `Rigidity.lean`: `lemma3_3`, `lemmaB_4`.

**M13 (owner F)** — `Equality.lean`: `lemma3_5`, `lemma3_7`, `theorem1_2_eq_iff`,
`theorem1_2_unique`.

## 6. Dependency graph

(Actual imports: `Dirichlet` imports `Arbitrary`; `Equality` imports `Dirichlet` and `Rigidity`;
`Herglotz/Basic` imports `TanSeries`.  A `private` declaration still clashes with an imported
public one of the same name, so every helper name must be unique across the library.)

```
M00 ─┬─ M01 ─┬─ M02 ─┬───────────── M09 ── M10 ─┬─ M11 ─┐
     │       │       └───────────────────────────┘       │
     ├─ M03 ─┴───────── M07 ──┐                │
     ├─ M04 ─┬─ M06 ──────────┼─ M08 ─┬─ M09   ├─ M13
     │       └─────── M07     │       └─ M12 ──┘
     └─ M05 ──────────────────┘
```

## 7. Workflow

1. Blueprint + scaffold (owners A–F, in parallel, `GUIDE_blueprint.md`).
2. Independent referee reports (`GUIDE_review.md`, `reviews/`), fix pass, then the scaffold is
   frozen (git tag `scaffold-reviewed`; `scripts/check_statements.py`).
3. Implementation by cheaper agents in git worktrees (`GUIDE_impl.md`).
4. Comparator, notebook, corrected paper, `formalization.yaml`, quality pass (Tau Ceti filters).

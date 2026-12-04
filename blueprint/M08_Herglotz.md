# M08 — Analytic functions with bounded real part (`WeightedL1/Herglotz*.lean`)

Paper: §4.3 "Analytic functions with bounded real part", pp. 6–8, TeX lines 367–584:
Proposition 4.4 (`prop:real_strip`, lines 376–386, proof 502–526), Lemma 4.5
(`lem:construct_G`, lines 389–443), Lemma 4.6 (`lem:construct_G_2`, lines 445–499),
Corollary 4.7 (`cor:real_strip`, lines 528–584).  Used in §5 (Proposition 5.1, lines 585–700)
and in §7 (Lemma 7.3, lines 989–1078; Lemmas 7.5, 7.7, lines 1157–1489).

Owner: D.  Blueprint of `WeightedL1/Herglotz.lean` (module file, only imports) and its four parts

| file | content | doc § |
|---|---|---|
| `WeightedL1/Herglotz/Basic.lean` | `herglotz` (moved here verbatim), kernel, expansion, jet, analyticity, `|Re H_*| < 1`, Schur class, **Lemma 4.5** | §3 |
| `WeightedL1/Herglotz/TanJet.lean` | jet majorization for `tan`, **Lemma 4.6**, positivity, truncation | §4 |
| `WeightedL1/Herglotz/Circle.lean` | Fourier coefficients of `H(re^{it})`, computation (4.17), phase choice, `r → 1` | §5 |
| `WeightedL1/Herglotz/BoundedRe.lean` | `arctan` back to the strip, **Proposition 4.4**, **Corollary 4.7** | §6 |

The four parts can be implemented in parallel: `Circle` depends only on M01 (`Fourier`), `TanJet`
and `BoundedRe` only on the *statements* of the earlier parts.

## Depends on

* Mathlib (names verified with `#check` against the pinned Mathlib; see each proof).
* **M00** `Defs.lean`: `ph`, `fourierCoeffR`, `realTrig`, `SchurClass`, `taylorCoeff`, `toeplitz`,
  `opNorm`.
* **M01** `Fourier.lean` (owner A): `integral_exp_int_mul`, `norm_fourierCoeffR_le` (form assumed:
  `(hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) (k : ℤ) : ‖fourierCoeffR σ k‖ ≤ 1`; a 6-line
  fallback is given in §3.0), and, if provided, `continuous_realTrig` /
  `realTrig` periodicity (fallback: `by unfold realTrig; fun_prop`, §3.0).  **Not** used:
  `integral_realTrig_mul` (the pairing (4.17) is computed directly from the circle coefficients of
  `H`, so no assumption on its hypotheses is needed).
* **M04** `Jets.lean` (owner C): `HasJet` (definition), `HasJet.const_mul`,
  `hasJet_iff_taylorCoeff` (form assumed: `(hF : AnalyticAt ℂ F 0) : HasJet F d c ↔ ∀ k ≤ d,
  taylorCoeff F k = c k`), `HasJet.congr_coeff`, `HasJet.apply_zero`, `HasJet.comp`, `lemmaB_2`
  (pinned).
* **M05** `Strip.lean` (owner C): `norm_tan_lt_one (hw : |w.re| < π / 4) : ‖tan w‖ < 1`,
  `abs_re_arctan_lt (hz : ‖z‖ < 1) : |(arctan z).re| < π / 4`, `differentiableOn_arctan_ball`
  (assumed: `DifferentiableOn ℂ Complex.arctan (ball 0 1)`), `arctan_tan_eq` (assumed:
  `|w.re| < π / 2 → arctan (tan w) = w`; Mathlib fallback `Complex.arctan_tan`).
* **M06** `TanSeries.lean` (owner C): `tanPoly`, `tanCoeff` (definitions), `hasJet_tan_comp`,
  `tanCoeff_nonneg`, `abs_tanCoeff_le`, the power-series majorization lemmas (only inside the proof
  of `exists_hasJet_tan_majorant`, §4.1; see Requests).
* **M07** `CaratheodoryFejer.lean` (owner B): `proposition4_3` (pinned).

## Provides

README §5 names (all in namespace `WL1`):

* `herglotz` (definition, unchanged, now in `Herglotz/Basic.lean`);
* `lemma4_5` (the four claims), and its parts `differentiableOn_herglotz`,
  `abs_re_herglotz_lt_one`, `analyticAt_tan_jetPoly`, `schurClass_tan_herglotz`; the jet
  `hasJet_herglotz` and `taylorCoeff_herglotz`;
* `lemma4_6` (`0 ≤ α_k`, `|η_k| ≤ α_k`, `k ≤ d`), `lemma4_6_pos` (`α_0 > 0` if `σ̂(0) > 0`,
  `α_k > 0` if `σ̂(k) > 0`);
* `circleCoeff_eq_taylorCoeff` (and `circleCoeff_neg_eq_zero`);
* `integral_realTrig_mul_re_of_jet` (the computation (4.17) for any `H` analytic on `𝔻`);
* `proposition4_4`, `corollary4_7` (pinned).

Additional names for other owners:

* **for M13 (owner F, Lemmas 7.5, 7.7)**: `schurClass_tan_herglotz` (`G ∈ 𝒮`, gives
  `‖T_m(α)‖ ≤ 1` with `theorem4_2`), `lemma4_6`, `lemma4_6_pos`, `taylorCoeff_tan_herglotz_zero`
  (`α_0 = tan(π σ̂(0)/4)`), `taylorCoeff_tan_herglotz_eq_trunc` and
  `taylorCoeff_tan_herglotz_eq_real` (paper lines 1221, 1442: "truncating `H_*` at degree `m` does
  not change `α_0, …, α_m`", the second one directly in the shape of `lemma7_4`'s
  `tan (x + ∑ i ∈ Icc 1 N, (v i : ℂ) * z ^ i)` with `x = π σ̂(0)/4`, `v i = π σ̂(i)/2`);
  `phaseChoice_mu_eq` (`σ̂(0) ph(ξ₀) = ↑(Re σ̂(0) · ξ₀/|ξ₀|)`), `phaseChoice_norm_q_le`;
* **for M09 (owner E, Proposition 5.1)**: `corollary4_7`;
* **for M12 (this owner)**: `taylorCoeff_arctan_eq_of_taylorCoeff_eq`,
  `differentiableOn_arctan_comp`, `weighted_sum_le_of_abs_re_le`, `phaseChoice_*`,
  `fourierCoeffR_zero_eq_ofReal`;
* generic helpers usable by anyone: `intervalIntegrable_ofReal_mul_of_abs_le_one`,
  `intervalIntegrable_mul_of_abs_le_one`, `cos_ne_zero_of_abs_re_lt_pi_div_two`,
  `analyticAt_tan_comp_of_cos_ne_zero`, `realTrig_eq_sum_exp`, `abs_le_integral_abs_realTrig`,
  `le_of_forall_Ioo_sum_pow_le`.

## 1. Overview

**What is proved.**  For `σ : ℝ → ℝ` measurable with `|σ| ≤ 1` everywhere:

1. The Herglotz integral `H_*(z) = (2π)⁻¹ ∫₀^{2π} σ(t) (e^{it}+z)/(e^{it}−z) dt` is analytic on
   `𝔻` with jet `σ̂(0), 2σ̂(1), …, 2σ̂(d)` at `0` for every `d`; if `0 ≤ σ̂(0) < 1` then
   `|Re H_*| < 1` on `𝔻` and `G = tan(π/4 · H_*) ∈ 𝒮` (Lemma 4.5).
2. The Taylor coefficients `α_k` of `G` and `η_k` of `b = tan(π/4 · h)`,
   `h = μ + 2 ∑_{k=1}^d q_k z^k`, satisfy `0 ≤ α_k`, `|η_k| ≤ α_k` (`k ≤ d`) when `|μ| ≤ σ̂(0)`,
   `|q_k| ≤ σ̂(k)` (Lemma 4.6); `α_k > 0` when `σ̂(k) > 0`.
3. Proposition 4.4: there is `H` analytic on `𝔻`, `|Re H| < 1`, with the jet `μ, 2q_1, …, 2q_d`.
4. Corollary 4.7: `σ̂(0)|ξ₀| + 2 ∑ σ̂(k)|ξ_k| ≤ ‖T‖_{L¹}` for `T = ξ₀ + 2 Re ∑ ξ_k e^{ikt}`,
   **without** the hypothesis `σ̂(0) < 1` (pinned statement).

**Differences from the paper** (NOTEBOOK items in §8):

* (D) `H_*` is *defined* as the Herglotz integral (README §5 `herglotz`), not as the power series
  (4.6).  Its expansion is the finite geometric expansion of the kernel with an explicit
  remainder `≤ 2|z|^{d+1}/(1 − |z|)` (`herglotz_eq_add_remainder`, `norm_herglotz_sub_le`); no
  series and no interchange of sum and integral appear anywhere.  Analyticity: differentiation
  under the integral sign (`differentiableOn_herglotz`).
* (S) `|Re H_*| < 1`: instead of the a.e. argument of line 438 we use the quantitative bound
  `Re K ≥ (1−|z|)/(1+|z|)` of the Poisson kernel (Mathlib `le_re_herglotzRieszKernel`):
  `1 ∓ Re H_*(z) ≥ (1−|z|)/(1+|z|) · (1 ∓ σ̂(0)) > 0`.  Mean `1` of the Poisson kernel: Mathlib's
  Poisson formula with `f ≡ 1`.
* (D) Lemma 4.6 is proved with jets around the constant terms (expansion of `tan` at `πμ/4` and
  at `πσ̂(0)/4`), as in README §4, not by composing the Maclaurin series of `tan` with `H_*`.  The
  combinatorial core is `exists_hasJet_tan_majorant` (stated here, proved from M06's lemmas).
* (D) Corollary 4.7: the Fourier coefficients of `t ↦ H(re^{it})` come from Cauchy's integral
  formula (identification of `cauchyPowerSeries` with the Taylor series) and Cauchy's theorem
  (`circleCoeff_eq_taylorCoeff`, `circleCoeff_neg_eq_zero`), not from termwise integration of the
  tail `∑_{k ≥ d+1} δ_k r^k e^{ikt}`.  The pairing (4.17) is done on `T · H` (complex) and then the
  real part is taken (`integral_realTrig_mul_circle`, `integral_realTrig_mul_re_of_jet`).
* (S) Corollary 4.7 holds without `σ̂(0) < 1`: if `σ̂(0) = 1` then `|σ̂(k)| ≤ 1 − Re σ̂(0) = 0`
  for `k ≠ 0` (`norm_fourierCoeffR_le_one_sub_re`, one estimate, no a.e. argument), and the claim is
  `|ξ₀| ≤ ‖T‖_{L¹}`.
* (S) Minimal hypotheses: Lemma 4.5 (1), (2), (4) need only `0 ≤ σ̂(0) < 1`; (3) needs only
  `|μ| < 2`; Lemma 4.6 does not need `σ̂(0) < 1`.
* The common core of Corollary 4.7 and Lemma 7.3 is `weighted_sum_le_of_abs_re_le`: if `H` is
  analytic on `𝔻` with `|Re H| ≤ M` and the jet given by the phase choice (4.13), then
  `σ̂(0)|ξ₀| + 2∑ σ̂(k)|ξ_k| ≤ M ‖T‖_{L¹}` (pairing with `Re H(re^{it})`, then `r → 1`).

## 2. Notation and conventions used below

* `K(t,z) := (exp (↑t * I) + z) / (exp (↑t * I) - z)` (the Herglotz–Riesz kernel; Mathlib's
  `herglotzRieszKernel 0 z (exp (↑t * I))` after `sub_zero`), `u := z * exp (-(↑t * I))`.
* `c^σ k := if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k` (jet of `H_*`).
* `h z := ↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k`, `b z := Complex.tan (↑π / 4 * h z)`,
  `G z := Complex.tan (↑π / 4 * herglotz σ z)`; `η = taylorCoeff b`, `α = taylorCoeff G`.
* `T t := realTrig d ξ₀ ξ t`; `‖T‖ := (2 * π)⁻¹ * ∫ t in (0:ℝ)..2 * π, |T t|`.
* Indices: `k : ℕ` is coerced to `ℤ` in `fourierCoeffR σ k`; `((k : ℤ) : ℂ) = (k : ℂ)` is
  `Int.cast_natCast` (use `push_cast`).
* **ComplexOrder** (`open scoped ComplexOrder`): `Complex.le_def : z ≤ w ↔ z.re ≤ w.re ∧ z.im =
  w.im`, `Complex.lt_def`, `Complex.nonneg_iff : 0 ≤ z ↔ 0 ≤ z.re ∧ 0 = z.im`,
  `Complex.zero_le_real`, `Complex.zero_lt_real`, `Complex.real_le_real`.  Recurrent facts:
  - `0 ≤ a → a = ↑a.re`: `Complex.ext (by simp) (by simp [← (Complex.nonneg_iff.1 ha).2])`.
  - `↑|μ| ≤ σ̂(0)` gives `0 ≤ σ̂(0)` (`le_trans (Complex.zero_le_real.2 (abs_nonneg μ)) hμ`) and
    `|μ| ≤ (σ̂ 0).re` (`(Complex.le_def.1 hμ).1`, `Complex.ofReal_re`).
  - `σ̂(0) < 1 → (σ̂ 0).re < 1`: `(Complex.lt_def.1 h1).1` (with `Complex.one_re`).
  - `(‖w‖ : ℂ) ≤ a` for `a` real is `‖w‖ ≤ a.re ∧ 0 = a.im` (`Complex.le_def`, `Complex.ofReal_im`).
  - `ℂ` with `ComplexOrder` is a strict ordered commutative ring (scoped instance), so
    `mul_le_mul_of_nonneg_left`, `mul_pos`, `Finset.sum_le_sum`, `Finset.single_le_sum` apply.
* `taylorCoeff F 0 = F 0`: `simp [taylorCoeff]` (`iteratedDeriv_zero`, `Nat.factorial_zero`).
* Analyticity from differentiability: `DifferentiableOn.analyticAt (hd : DifferentiableOn ℂ f s)
  (hz : s ∈ 𝓝 z)`, `Differentiable.analyticAt`; `Metric.ball_mem_nhds 0 one_pos`.
* Membership `↑r * exp (↑t * I) ∈ ball 0 1` for `0 ≤ r < 1`: `mem_ball_zero_iff`, `norm_mul`,
  `Complex.norm_real`, `Real.norm_eq_abs`, `abs_of_nonneg`, `Complex.norm_exp_ofReal_mul_I`.

## 3. Part 1: `Herglotz/Basic.lean`

### 3.0 Shared facts used repeatedly (no new declaration unless named)

* **`|Re σ̂(0)| ≤ 1`.**  From M01 `norm_fourierCoeffR_le hσm hσ 0` and `Complex.abs_re_le_norm`.
  Fallback if M01's form differs: by `fourierCoeffR_zero_eq_ofReal` (§3.6) `σ̂(0)` is real and
  equal to `(2π)⁻¹ ∫ σ`; `|∫₀^{2π} σ| ≤ ∫₀^{2π} |σ| ≤ 2π`
  (`intervalIntegral.abs_integral_le_integral_abs (by positivity)`,
  `intervalIntegral.integral_mono_on` against the constant `1`, `intervalIntegral.integral_const`).
* **`realTrig` is continuous and `2π`-periodic.**  If M01 does not export these (requested),
  prove inline: `(by unfold realTrig; fun_prop : Continuous (realTrig d ξ₀ ξ))`; periodicity
  `realTrig d ξ₀ ξ (t + 2π) = realTrig d ξ₀ ξ t`: unfold, `push_cast`, and for each `k`
  `exp (↑k * (↑t + 2π) * I) = exp (↑k * ↑t * I) * exp (↑k * (2 * ↑π * I))` (`← Complex.exp_add`,
  `ring_nf`) with `Complex.exp_nat_mul_two_pi_mul_I k = 1`.

### 3.1 `intervalIntegrable_ofReal_mul_of_abs_le_one`, `intervalIntegrable_mul_of_abs_le_one`

`σ` measurable, `|σ| ≤ 1`, `f` continuous on `[[a, b]]` ⇒ `t ↦ σ t * f t` interval integrable.

1. `IntervalIntegrable (fun t => (σ t : ℂ)) volume a b`:
   `intervalIntegrable_const (c := (1 : ℂ)) |>.mono_fun hmeas hle` (`IntervalIntegrable.mono_fun
   (hf : IntervalIntegrable f μ a b) (hgm : AEStronglyMeasurable g (μ.restrict (Ι a b)))
   (hle : (fun x => ‖g x‖) ≤ᵐ[μ.restrict (Ι a b)] fun x => ‖f x‖)`), with
   `hmeas := (by fun_prop : Measurable fun t => (σ t : ℂ)).aestronglyMeasurable` (`hσm` in
   context; or `(Complex.measurable_ofReal.comp hσm).aestronglyMeasurable`) and
   `hle := ae_of_all _ fun t => by simpa [Complex.norm_real] using hσ t` (`‖(σ t : ℂ)‖ = |σ t|`,
   `‖(1:ℂ)‖ = 1`).
2. `IntervalIntegrable.mul_continuousOn (hf : IntervalIntegrable f μ a b)
   (hg : ContinuousOn g [[a, b]]) : IntervalIntegrable (fun x => f x * g x) μ a b`.

The real version is identical with `σ` instead of `(σ ·  : ℂ)` (`Real.norm_eq_abs`).

### 3.2 `one_sub_norm_le_norm_exp_sub`, `exp_mul_I_sub_ne_zero`

`norm_sub_norm_le (exp (↑t * I)) z : ‖e‖ - ‖z‖ ≤ ‖e - z‖` and
`Complex.norm_exp_ofReal_mul_I t : ‖exp (↑t * I)‖ = 1`.  Then `1 - ‖z‖ > 0` gives
`0 < ‖exp (↑t * I) - z‖` and `norm_pos_iff.mp`.

### 3.3 `herglotzKernel_expand`

Statement: for `‖z‖ < 1`, with `u = z * exp (-(↑t * I))`,
`K(t,z) = 1 + 2 * ∑ k ∈ Icc 1 d, z ^ k * exp (-(↑k * ↑t * I)) + 2 * u ^ (d + 1) / (1 - u)`.

Set `w := exp (↑t * I)`.  Facts: `w ≠ 0` (`Complex.exp_ne_zero`); `exp (-(↑t * I)) = w⁻¹`
(`Complex.exp_neg`); `‖u‖ = ‖z‖` (`norm_mul`, and `‖exp (-(↑t * I))‖ = 1` after
`-(↑t * I) = ↑(-t) * I` by `push_cast; ring`); hence `1 - u ≠ 0` (else `‖u‖ = 1`) and `w - z ≠ 0`
(§3.2).  For each `k`, `z ^ k * exp (-(↑k * ↑t * I)) = u ^ k`: `exp (-(↑k * ↑t * I)) =
exp (-(↑t * I)) ^ k` by `← Complex.exp_nat_mul` and `ring_nf` in the exponent, then `mul_pow`.

So the claim is `K = 1 + 2 ∑_{k=1}^d u^k + 2u^{d+1}/(1 − u)`.  Prove the auxiliary identity
`∀ d, u / (1 - u) = ∑ k ∈ Icc 1 d, u ^ k + u ^ (d + 1) / (1 - u)` by induction on `d`:
`d = 0`: `Finset.Icc_self`/`Finset.Icc_eq_empty` (`Icc 1 0 = ∅`), `pow_one`;
step: `Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1)` and
`u^{d+1}/(1−u) = u^{d+1} + u^{d+2}/(1−u)` (`field_simp; ring`).  Finally
`K = (w + z)/(w − z) = 1 + 2u/(1 − u)`: multiply numerator and denominator by `w⁻¹`
(`z = u * w`), `field_simp; ring`.  (~30 lines.)

### 3.4 `le_re_herglotzKernel`

Mathlib `le_re_herglotzRieszKernel {R : ℝ} {w c z : ℂ} (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
(R - ‖w - c‖) / (R + ‖w - c‖) ≤ ((z - c + (w - c)) / (z - c - (w - c))).re` with `R := 1`,
`c := 0`, `z := exp (↑t * I)` (`mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I t)`),
`w := z` (`mem_ball_zero_iff.2 hz`), then `simpa only [sub_zero] using this`.

### 3.5 `integral_re_herglotzKernel`

`(2π)⁻¹ ∫₀^{2π} Re K(t,z) dt = 1` for `‖z‖ < 1`.  Mathlib's Poisson formula
`DiffContOnCl.circleAverage_re_herglotzRieszKernel_smul' (hf : DiffContOnCl ℂ f (ball c R))
(hw : w ∈ ball c R) : circleAverage (fun ζ => ((ζ - c + (w - c)) / (ζ - c - (w - c))).re • f ζ) c R
= f w` with `f := fun _ => (1 : ℂ)` (`diffContOnCl_const`), `c := 0`, `R := 1`, `w := z`.
Unfold `Real.circleAverage_def : circleAverage f c R = (2 * π)⁻¹ • ∫ θ in 0..2 * π,
f (circleMap c R θ)`; `circleMap_zero : circleMap 0 R θ = ↑R * exp (↑θ * I)` with
`Complex.ofReal_one, one_mul`; `sub_zero`; `Complex.real_smul`, `mul_one`.  The integrand is then
`((Re K(θ,z) : ℝ) : ℂ)`; pull the cast out with `intervalIntegral.integral_ofReal`, rewrite
`(2π)⁻¹ • (x : ℂ) = ((2π)⁻¹ * x : ℝ)` and conclude with `Complex.ofReal_eq_one` (or
`exact_mod_cast`).

### 3.6 `fourierCoeffR_zero_eq_ofReal`, `herglotz_zero`

* `fourierCoeffR σ 0 = ↑((2π)⁻¹ * ∫₀^{2π} σ)` (no hypotheses): unfold `fourierCoeffR`;
  `simp only [Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]`;
  `intervalIntegral.integral_ofReal` (unconditional); `push_cast` (`(2π : ℂ)⁻¹ = ↑((2π)⁻¹)`).
* `herglotz σ 0 = fourierCoeffR σ 0`: unfold both; `congr 1`;
  `intervalIntegral.integral_congr fun t _ => ?_`; the integrands are `σ t * ((w + 0)/(w − 0))`
  and `σ t * exp (-(↑(0:ℤ) * ↑t * I))`, both `= σ t` (`add_zero, sub_zero, div_self
  (Complex.exp_ne_zero _)`, `Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero`).

### 3.7 `herglotz_eq_add_remainder`

`H_*(z) = σ̂(0) + 2∑_{k=1}^d σ̂(k) z^k + (2π)⁻¹ ∫ σ(t)·(2u^{d+1}/(1−u)) dt` for `‖z‖ < 1`.

1. Unfold `herglotz`; rewrite the integrand with `intervalIntegral.integral_congr` and
   `herglotzKernel_expand t hz d` (note `uIcc` membership is irrelevant: the identity holds for all
   `t`).
2. Pointwise, `σ t * (1 + 2 ∑_k z^k e_k(t) + R t) = σ t * 1 + ∑_k (2 * z ^ k) * (σ t * e_k t) +
   σ t * R t`, `e_k t := exp (-(↑k * ↑t * I))`, `R t := 2 * u^{d+1}/(1 − u)`
   (`mul_add`, `Finset.mul_sum`, `Finset.sum_congr rfl fun k _ => by ring`).
3. Split the integral: `intervalIntegral.integral_add` (twice), `intervalIntegral.integral_finsetSum`,
   `intervalIntegral.integral_const_mul`.  Integrability of every piece:
   `intervalIntegrable_ofReal_mul_of_abs_le_one hσm hσ hf` with `hf` the continuity of
   `t ↦ 1`, `t ↦ e_k t` (`fun_prop`) and `t ↦ R t` (`Continuous.div` by `fun_prop`, denominator
   `1 - u t ≠ 0` from §3.3).  For the finite sum use `intervalIntegral.integral_finsetSum` with the
   integrability of each `(2 * z ^ k) * (σ t * e_k t)` (`.const_mul`).
4. Identify `(2π)⁻¹ ∫ σ t * e_k t = fourierCoeffR σ k`: `simp [fourierCoeffR]` / `push_cast`
   (`((k:ℤ):ℂ) = (k:ℂ)`), and `(2π)⁻¹ ∫ σ t * 1 = fourierCoeffR σ 0` (§3.6 style).
5. Distribute `(2π : ℂ)⁻¹` (`mul_add`, `Finset.mul_sum`) and close with `ring`/`Finset.sum_congr`.

(~45 lines; a private helper for step 4 is convenient.)

### 3.8 `norm_herglotz_sub_le`

By §3.7 the left side is `‖(2π : ℂ)⁻¹ * ∫ σ t * R t‖`.  `norm_mul`; `‖(2 * π : ℂ)⁻¹‖ = (2π)⁻¹`
(`norm_inv`, `Complex.norm_real`/`Complex.norm_ofNat`, `abs_of_pos Real.pi_pos`);
`intervalIntegral.norm_integral_le_of_norm_le_const (h : ∀ x ∈ Ι a b, ‖f x‖ ≤ C) :
‖∫ x in a..b, f x‖ ≤ C * |b - a|` with `C := 2 * ‖z‖ ^ (d + 1) / (1 - ‖z‖)`: for every `t`,
`‖σ t * R t‖ = |σ t| * (2 * ‖u‖ ^ (d+1) / ‖1 - u‖) ≤ 1 * (2 * ‖z‖^(d+1) / (1 - ‖z‖))` using
`‖u‖ = ‖z‖`, `1 - ‖z‖ ≤ ‖1 - u‖` (`norm_sub_norm_le 1 u`, `norm_one`), `div_le_div_of_nonneg_left`
and `hσ t`.  Finally `(2π)⁻¹ * (C * |2π - 0|) = C` (`sub_zero`, `abs_of_pos Real.two_pi_pos`,
`field_simp`).

### 3.9 `hasJet_herglotz`, `hasJet_jetPoly`, `taylorCoeff_jetPoly`

**Re-indexing** (private helper, used twice): for `f : ℕ → ℂ`,
`∑ k ∈ range (d + 1), f k = f 0 + ∑ k ∈ Icc 1 d, f k`: `Finset.range_eq_Ico`,
`Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d) f`, `Finset.Ico_add_one_right_eq_Icc`.
Hence `∑_{k ≤ d} c^σ_k z^k = σ̂(0) + 2 ∑_{k ∈ Icc 1 d} σ̂(k) z^k` (for `k ∈ Icc 1 d`, `k ≠ 0`,
`if_neg`, `Finset.mul_sum`, `pow_zero, mul_one` for `k = 0`).

* `hasJet_herglotz`: unfold `HasJet`; `Asymptotics.IsBigO.of_bound 4`; `filter_upwards
  [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz`; then `‖z‖ < 1/2`
  (`mem_ball_zero_iff`), rewrite the sum, apply `norm_herglotz_sub_le hσm hσ (by linarith) d` and
  `2‖z‖^{d+1}/(1 − ‖z‖) ≤ 4 ‖z‖^{d+1} = 4 ‖z ^ (d+1)‖` (`div_le_iff₀` with `1 − ‖z‖ ≥ 1/2`,
  `norm_pow`).
* `hasJet_jetPoly`: the function `z ↦ (a + 2∑ q_k z^k) − ∑_{k ≤ d} c_k z^k` is identically `0`
  (same re-indexing), so rewrite it to `fun _ => 0` (`funext`) and use
  `Asymptotics.isBigO_zero _ _`.
* `taylorCoeff_jetPoly`: the polynomial function is entire (`by fun_prop : Differentiable ℂ _`),
  so `Differentiable.analyticAt _ 0`; then `(hasJet_iff_taylorCoeff hA).1 (hasJet_jetPoly a q d) k
  hk` (M04).

### 3.10 `differentiableOn_herglotz` (Lemma 4.5 (1))

Template: Mathlib `hasDerivAt_circleAverage_herglotzRieszKernel_smul`
(`Mathlib/Analysis/Complex/Poisson.lean`) and Tau Ceti `differentiableOn_herglotzTransform`
(same structure, measure on the circle).  Fix `z₀ ∈ ball 0 1`, `ε := (1 - ‖z₀‖)/2 > 0`,
`s := ball z₀ ε`.  For `z ∈ s`: `‖z‖ < ‖z₀‖ + ε = 1 − ε < 1` (`norm_le_norm_add_norm_sub'`) and
for all `t`, `ε ≤ 1 − ‖z‖ ≤ ‖exp (↑t * I) − z‖` (§3.2).  Put
`F z t := (σ t : ℂ) * ((exp (↑t * I) + z) / (exp (↑t * I) - z))`,
`F' z t := (σ t : ℂ) * (2 * exp (↑t * I) / (exp (↑t * I) - z) ^ 2)` and apply
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0)
(b := 2 * π) (bound := fun _ => 2 / ε ^ 2) (Metric.ball_mem_nhds z₀ hε)`:

* `hF_meas`: `Filter.Eventually.of_forall fun z => (by fun_prop : Measurable (F z)).
  aestronglyMeasurable` (with `hσm` in context; `ℂ` has measurable `+`, `*`, `/`);
* `hF_int`: `intervalIntegrable_ofReal_mul_of_abs_le_one hσm hσ` with continuity of the kernel at
  `z₀` (`Continuous.div`, denominator `≠ 0` by `exp_mul_I_sub_ne_zero`);
* `hF'_meas`: as `hF_meas`;
* `h_bound`: `ae_of_all _ fun t _ z hz => ...`: `‖F' z t‖ = |σ t| * 2 * 1 / ‖e − z‖² ≤ 2/ε²`
  (`norm_mul`, `norm_div`, `norm_pow`, `Complex.norm_exp_ofReal_mul_I`, `gcongr` with
  `ε ≤ ‖e − z‖`);
* `bound_integrable`: `intervalIntegrable_const`;
* `h_diff`: for `z ∈ s`, `e − z ≠ 0`, and
  `(((hasDerivAt_id' z).const_add e).div ((hasDerivAt_id' z).const_sub e) hne).const_mul (σ t : ℂ)`
  has derivative `σ t * ((1 * (e − z) − (e + z) * (−1)) / (e − z)²)`; conclude with
  `HasDerivAt.congr_deriv` and `ring` (`= σ t * (2e/(e − z)²)`).

The output `.2 : HasDerivAt (fun z => ∫ t in 0..2π, F z t) _ z₀`; then `.const_mul ((2 * π : ℂ)⁻¹)`
is `HasDerivAt (herglotz σ) _ z₀` (`herglotz σ` unfolds to `fun z => (2π)⁻¹ * ∫ F z t`), and
`.differentiableAt.differentiableWithinAt`.  (~50 lines; the kernel derivative can be a private
helper.)

### 3.11 `taylorCoeff_herglotz`

`hA := (differentiableOn_herglotz hσm hσ).analyticAt (Metric.ball_mem_nhds 0 one_pos)`;
`(hasJet_iff_taylorCoeff hA).1 (hasJet_herglotz hσm hσ k) k le_rfl`.

### 3.12 `re_herglotz_eq_integral`

Unfold `herglotz`.  `(2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ)` (`push_cast`), `Complex.re_ofReal_mul`.
`Re ∫ f = ∫ Re f`: `intervalIntegral.intervalIntegral_re (hf : IntervalIntegrable f μ a b) :
∫ x in a..b, RCLike.re (f x) ∂μ = RCLike.re (∫ x in a..b, f x ∂μ)` (with `RCLike.re_to_complex`;
or `Complex.reCLM.intervalIntegral_comp_comm hf` and `Complex.reCLM_apply`), integrability from
§3.1 (kernel continuous since `‖z‖ < 1`).  Pointwise `(↑(σ t) * K).re = σ t * K.re`
(`Complex.re_ofReal_mul`, `intervalIntegral.integral_congr`).

### 3.13 `le_one_sub_re_herglotz`, `le_one_add_re_herglotz`

Fix `‖z‖ < 1`; `P t := Re K(t,z)` (continuous in `t`), `p := (1 − ‖z‖)/(1 + ‖z‖)`,
`a₀ := (σ̂ 0).re = (2π)⁻¹ ∫ σ` (take `re` of `fourierCoeffR_zero_eq_ofReal`, `Complex.ofReal_re`).
Known: `(2π)⁻¹ ∫ P = 1` (§3.5), `Re H_*(z) = (2π)⁻¹ ∫ σ P` (§3.12), `p ≤ P t` (§3.4).

Claim (−): `p (1 − a₀) ≤ 1 − Re H_*(z)`.  Both sides differ from the two sides of
`(2π)⁻¹ ∫ σ t * (P t − p) ≤ (2π)⁻¹ ∫ (P t − p)` by the same quantity:
`(2π)⁻¹ ∫ (P − p) = 1 − p` and `(2π)⁻¹ ∫ σ (P − p) = Re H_*(z) − p a₀`
(`intervalIntegral.integral_sub`, `intervalIntegral.integral_mul_const` for `∫ σ t * p`,
`intervalIntegral.integral_const`, `smul_eq_mul`, `(2π)⁻¹ * (2π) = 1`).  The inequality is
`intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ 2 * π) hi₁ hi₂ (fun t _ => ?_)`
with pointwise `σ t * (P t − p) ≤ 1 * (P t − p)` (`mul_le_mul_of_nonneg_right`,
`(abs_le.1 (hσ t)).2 : σ t ≤ 1`, `sub_nonneg.2 (le_re_herglotzKernel t hz)`), multiplied by
`(2π)⁻¹ ≥ 0`.  Integrability: `hi₁` from `intervalIntegrable_mul_of_abs_le_one hσm hσ` (`P − p`
continuous), `hi₂` continuous.  Then `linarith`.

Claim (+): same with `−σ t * (P t − p) ≤ P t − p` (from `−1 ≤ σ t`), giving
`p (1 + a₀) ≤ 1 + Re H_*(z)`.  (Each ~30 lines; a shared private helper computing
`(2π)⁻¹ ∫ σ (P − p) = Re H_*(z) − p a₀` avoids duplication.)

### 3.14 `abs_re_herglotz_lt_one` (Lemma 4.5 (2))

`z ∈ ball 0 1 ⇒ ‖z‖ < 1`; `p > 0` (`div_pos`); `0 ≤ a₀` (`(Complex.nonneg_iff.1 h0).1`),
`a₀ < 1` (`(Complex.lt_def.1 h1).1`, `Complex.one_re`).  By §3.13,
`1 − Re H ≥ p (1 − a₀) > 0` and `1 + Re H ≥ p (1 + a₀) > 0` (`mul_pos`); `abs_lt.2 ⟨_, _⟩` by
`linarith`.

### 3.15 `cos_ne_zero_of_abs_re_lt_pi_div_two`, `analyticAt_tan_comp_of_cos_ne_zero`

* Suppose `Complex.cos w = 0`; `Complex.cos_eq_zero_iff : cos θ = 0 ↔ ∃ k : ℤ, θ = (2 * k + 1) * π
  / 2` gives `k`; taking real parts (`congrArg Complex.re`, after `push_cast` the right side is
  `↑((2 * k + 1) * π / 2)`, `Complex.ofReal_re`) `w.re = (2k + 1)π/2`.  `|(2k+1 : ℝ)| ≥ 1`
  (`Int.one_le_abs (by omega : 2 * k + 1 ≠ 0)` cast to `ℝ` with `exact_mod_cast`), so
  `|w.re| = |2k+1| π/2 ≥ π/2` (`abs_mul`, `abs_div`, `abs_of_pos Real.pi_pos`), contradiction.
* `U := {w | Complex.cos w ≠ 0}` is open (`isOpen_ne_fun Complex.continuous_cos continuous_const`);
  `tan` is differentiable on `U` (`fun w hw => (Complex.differentiableAt_tan.2 hw).
  differentiableWithinAt`), hence analytic at `f z₀` (`DifferentiableOn.analyticAt
  (hU.mem_nhds hc)`); conclude with `AnalyticAt.comp` (`fun z => tan (f z)` is `tan ∘ f`,
  `Function.comp_def`).

### 3.16 `schurClass_tan_herglotz` (Lemma 4.5 (4))

For `z ∈ ball 0 1` put `w := ↑π / 4 * herglotz σ z`.  `w.re = π/4 * (herglotz σ z).re`
(`↑π / 4 = ((π / 4 : ℝ) : ℂ)` by `push_cast`, `Complex.re_ofReal_mul`), so
`|w.re| < π/4` by §3.14 (`abs_mul`, `abs_of_pos`, `mul_lt_mul_of_pos_left`).
* Differentiability: `DifferentiableAt ℂ Complex.tan w` (`Complex.differentiableAt_tan.2` with
  `cos_ne_zero_of_abs_re_lt_pi_div_two` since `π/4 < π/2`), composed with
  `((differentiableOn_herglotz hσm hσ).const_mul _) z hz` via
  `DifferentiableAt.comp_differentiableWithinAt`.
* Bound: `(norm_tan_lt_one hw).le` (M05).

### 3.17 `analyticAt_tan_jetPoly` (Lemma 4.5 (3))

`f z := ↑π / 4 * (↑μ + 2 * ∑ k ∈ Icc 1 d, q k * z ^ k)` is entire (`fun_prop`), so analytic at
`0`.  `f 0 = ↑(π / 4 * μ)`: the sum vanishes at `0` (`Finset.sum_eq_zero` with
`zero_pow (by omega : k ≠ 0)` for `k ∈ Icc 1 d`, `Finset.mem_Icc`).  `|π/4 · μ| < π/2` from
`|μ| < 2`, so `cos (f 0) ≠ 0` (§3.15) and §3.15 gives the claim.

### 3.18 `lemma4_5`

`h0 := le_trans (Complex.zero_le_real.2 (abs_nonneg μ)) hμ`; `|μ| ≤ a₀ < 1 < 2` (§2).
`⟨differentiableOn_herglotz hσm hσ, abs_re_herglotz_lt_one hσm hσ h0 h1,
analyticAt_tan_jetPoly (by linarith) q d, schurClass_tan_herglotz hσm hσ h0 h1⟩`.
(The jet claim of README §5 is `hasJet_herglotz` / `taylorCoeff_herglotz`.)

## 4. Part 2: `Herglotz/TanJet.lean`

### 4.1 `exists_hasJet_tan_majorant` (core of Lemma 4.6)

Statement: `HasJet F d c`, `HasJet G d a`, `c 0 = ↑x`, `a 0 = ↑y`, `|x| ≤ y < π/2`,
`↑‖c k‖ ≤ a k` (ComplexOrder) for `1 ≤ k ≤ d` ⇒ `∃ e₁ e₂`, jets of `tan ∘ F`, `tan ∘ G` with
`↑‖e₁ k‖ ≤ e₂ k` (`k ≤ d`) and `↑(1 + tan² y) * a k ≤ e₂ k` (`1 ≤ k ≤ d`).

This is the statement M08 needs from M06 (README §3: "jet majorization (core of Lemma 4.6)").  If
M06 provides it verbatim (requested), the proof is that lemma.  Otherwise:

*Mathematics.*  For a real point `x` with `|x| < π/2` (so `cos x ≠ 0`) write
`t_r(x) := tanCoeff x r = tanPoly r (tan x) / r!` (the Taylor coefficients of `tan` at `x`).
Put `P := PowerSeries.mk c − C (c 0)`, `Q := PowerSeries.mk a − C (a 0)` (constant terms
removed).  By M06 `hasJet_tan_comp` (README §2.7: the jet of `tan ∘ F` is
`∑_{r ≤ d} t_r(F 0) (f − F 0)^r`):
`e₁ k := PowerSeries.coeff k (∑ r ∈ range (d + 1), C (t_r(x) : ℂ) * P ^ r)`, and `e₂` likewise
with `y`, `Q`.  (`F 0 = c 0` is `HasJet.apply_zero`.)  If M06's coefficient sequence includes
`c k`, `k > d`, first replace `c`, `a` by their truncations `if k ≤ d then c k else 0`
(`HasJet.congr_coeff`); coefficients of index `≤ d` of products only involve indices `≤ d` anyway.

1. *Powers are majorized.*  For all `r` and `k ≤ d`:
   `(‖coeff k (P ^ r)‖ : ℂ) ≤ coeff k (Q ^ r)`, in particular `coeff k (Q ^ r)` is real `≥ 0`.
   Induction on `r`.  `r = 0`: both are `coeff k 1 = if k = 0 then 1 else 0`
   (`PowerSeries.coeff_one`).  Step: `PowerSeries.coeff_mul` writes
   `coeff k (P * P^r) = ∑_{(i,j) ∈ antidiagonal k} coeff i P * coeff j (P^r)`; `norm_sum_le`,
   `norm_mul`, and termwise `‖coeff i P‖ ≤ coeff i Q` (`i = 0`: both `0`; `1 ≤ i ≤ k ≤ d`:
   `coeff i P = c i`, `coeff i Q = a i`, hypothesis `hca`), `‖coeff j P^r‖ ≤ coeff j Q^r`
   (induction, `j ≤ k ≤ d`), all right-hand sides `≥ 0`; combine with `mul_le_mul` and
   `Finset.sum_le_sum` in ComplexOrder, or after mapping everything to `ℝ` with `Complex.re`
   (whichever M06's majorization lemmas provide).
2. *Coefficients of `tan`.*  `|t_r(x)| ≤ t_r(y)` (M06 `abs_tanCoeff_le`, `|x| ≤ y < π/2`) and
   `0 ≤ t_r(y)` (M06 `tanCoeff_nonneg`, `0 ≤ y`).
3. *Majorization.*  `e₁ k = ∑_r t_r(x) · coeff k (P^r)` (`map_sum`, `PowerSeries.coeff_C_mul`);
   `‖e₁ k‖ ≤ ∑_r |t_r(x)| ‖coeff k P^r‖ ≤ ∑_r t_r(y) coeff k Q^r = e₂ k`.
4. *Linear term.*  For `1 ≤ k ≤ d` (so `d ≥ 1`, `1 ∈ range (d + 1)`), every term of
   `e₂ k = ∑_r t_r(y) coeff k Q^r` is `≥ 0`, hence `e₂ k ≥ t_1(y) · coeff k Q = t_1(y) a_k`
   (`Finset.single_le_sum`, `pow_one`, `coeff k Q = a k` as `k ≠ 0`).  Finally
   `t_1(y) = 1 + tan² y`: `tanPoly 1 = derivative X * (1 + X ^ 2)` (`Polynomial.derivative_X`,
   `one_mul`), `aeval (tan y) (1 + X ^ 2) = 1 + tan y ^ 2` (`map_add`, `map_one`, `map_pow`,
   `Polynomial.aeval_X`), `Nat.factorial_one`, `div_one`.

(Split into private helpers: step 1 (~30 lines), steps 2–3 (~25), step 4 (~20).)

### 4.2 `analyticAt_tan_herglotz`

`f := fun z => ↑π / 4 * herglotz σ z` is analytic at `0`
(`analyticAt_const.mul ((differentiableOn_herglotz hσm hσ).analyticAt (Metric.ball_mem_nhds 0
one_pos))`).  `f 0 = ↑π / 4 * σ̂(0)` (`herglotz_zero`) `= ↑(π/4 · a₀)` (`fourierCoeffR_zero_eq_ofReal`),
`|π/4 · a₀| ≤ π/4 < π/2` (§3.0), so `cos (f 0) ≠ 0` (§3.15) and
`analyticAt_tan_comp_of_cos_ne_zero`.

### 4.3 `lemma4_6`

Let `a₀ := (σ̂ 0).re`.  From `hμ`: `σ̂ 0 = ↑a₀` and `|μ| ≤ a₀` (§2); `a₀ ≤ 1` (§3.0).

* `F := fun z => ↑π / 4 * h z`, `c k := ↑π / 4 * (if k = 0 then ↑μ else 2 * q k)`:
  `HasJet F d c := (hasJet_jetPoly (↑μ) q d).const_mul (↑π / 4)` (M04 `HasJet.const_mul`; form
  assumed `HasJet F d c → HasJet (fun z => a * F z) d (fun k => a * c k)`).
* `G' := fun z => ↑π / 4 * herglotz σ z`, `a k := ↑π / 4 * c^σ k`:
  `(hasJet_herglotz hσm hσ d).const_mul (↑π / 4)`.
* `x := π / 4 * μ`, `y := π / 4 * a₀`.  `hc0 : c 0 = ↑x` (`if_pos rfl`, `push_cast`);
  `ha0 : a 0 = ↑y` (`σ̂ 0 = ↑a₀`, `push_cast`); `hxy`: `|π/4 · μ| = π/4 |μ| ≤ π/4 a₀`
  (`abs_mul`, `abs_of_pos`, `mul_le_mul_of_nonneg_left`); `hy : π/4 · a₀ ≤ π/4 < π/2`;
  `hca`: for `k ∈ Icc 1 d` (`k ≠ 0`): `‖↑π/4 * (2 * q k)‖ = π/2 · ‖q k‖`
  (`norm_mul`, `Complex.norm_real`, `Complex.norm_ofNat`, `abs_of_pos Real.pi_pos`), and
  `↑(π/2 · ‖q k‖) = ↑(π/2) * ↑‖q k‖ ≤ ↑(π/2) * σ̂ k = ↑π/4 * (2 * σ̂ k)`
  (`mul_le_mul_of_nonneg_left (hq k hk) (Complex.zero_le_real.2 (by positivity))`, `push_cast`,
  `ring`).
* `obtain ⟨e₁, e₂, h₁, h₂, hle, -⟩ := exists_hasJet_tan_majorant hF hG hc0 ha0 hxy hy hca`.
* `taylorCoeff b k = e₁ k` and `taylorCoeff G k = e₂ k` for `k ≤ d` by `hasJet_iff_taylorCoeff`
  with `analyticAt_tan_jetPoly (|μ| < 2) q d` and `analyticAt_tan_herglotz hσm hσ` (the jets are
  stated for `fun z => Complex.tan (F z)`, which is `b` after beta reduction: use `show` or
  `simp only []`).
* Conclusion for `k ≤ d`: `⟨(Complex.zero_le_real.2 (norm_nonneg _)).trans (hle k hk), hle k hk⟩`
  after rewriting.

### 4.4 `taylorCoeff_tan_herglotz_zero`

`simp [taylorCoeff, herglotz_zero]` (`iteratedDeriv_zero`, `Nat.factorial_zero`, `div_one`).

### 4.5 `lemma4_6_pos`

`a₀ := (σ̂ 0).re`, `σ̂ 0 = ↑a₀`, `0 ≤ a₀ ≤ 1` (h0, §3.0).
1. `0 < σ̂ 0 → 0 < α_0`: `α_0 = tan (↑π / 4 * ↑a₀) = ↑(Real.tan (π/4 · a₀))`
   (§4.4, `push_cast`, `← Complex.ofReal_tan`); `0 < a₀` (`Complex.lt_def` /
   `Complex.zero_lt_real`), `0 < π/4 · a₀ < π/2`; `Complex.zero_lt_real.2
   (Real.tan_pos_of_pos_of_lt_pi_div_two _ _)`.
2. `k ∈ Icc 1 d`, `0 < σ̂ k ⇒ 0 < α_k`: apply `exists_hasJet_tan_majorant` with `F := G :=
   G'` (§4.3), `c := a`, `x := y := π/4 · a₀` (`|y| ≤ y` as `y ≥ 0`), and `hca`: for
   `j ∈ Icc 1 d`, `a j = ↑(π/2) * σ̂ j` is a nonnegative real (by `hk j`), so `↑‖a j‖ = a j`
   (`Complex.ext`, `Complex.norm_real`, `abs_of_nonneg`).  It yields `e₂` with
   `HasJet (tan ∘ G') d e₂` and `↑(1 + tan² y) * a k ≤ e₂ k`.  `α_k = e₂ k`
   (`hasJet_iff_taylorCoeff`, `analyticAt_tan_herglotz`).  And
   `0 < ↑(1 + tan² y) * (↑(π/2) * σ̂ k)` (`mul_pos`, `Complex.zero_lt_real.2 (by positivity)`,
   the given `0 < σ̂ k`).  Conclude with `lt_of_lt_of_le`.

### 4.6 `taylorCoeff_tan_herglotz_eq_trunc`

M04 `lemmaB_2 (h₁ : AnalyticAt ℂ F₁ 0) (h₂ : AnalyticAt ℂ F₂ 0) (h : ∀ k ≤ d, taylorCoeff F₁ k =
taylorCoeff F₂ k) (hψ : AnalyticAt ℂ ψ (F₁ 0)) : ∀ k ≤ d, taylorCoeff (ψ ∘ F₁) k =
taylorCoeff (ψ ∘ F₂) k` with `F₁ := herglotz σ`, `F₂ := fun z => σ̂ 0 + 2 * ∑ j ∈ Icc 1 d,
σ̂ j * z ^ j`, `ψ := fun w => Complex.tan (↑π / 4 * w)`:
* `h₁`: from `differentiableOn_herglotz`; `h₂`: entire (`fun_prop`);
* `h`: both sides equal `if k = 0 then σ̂ 0 else 2 * σ̂ k` (`taylorCoeff_herglotz`,
  `taylorCoeff_jetPoly (σ̂ 0) (fun j => fourierCoeffR σ j) d hk`);
* `hψ`: `ψ` is analytic at `F₁ 0 = σ̂ 0 = ↑a₀` (`herglotz_zero`) by
  `analyticAt_tan_comp_of_cos_ne_zero (analyticAt_const.mul analyticAt_id)` and §3.15
  (`|π/4 · a₀| ≤ π/4`).
`ψ ∘ F₁` is definitionally `fun z => Complex.tan (↑π / 4 * herglotz σ z)` (`Function.comp_def`).

### 4.7 `taylorCoeff_tan_herglotz_eq_real`

Rewrite with §4.6, then `congr 1; funext z`.  Using `σ̂ 0 = ↑(σ̂ 0).re` (h0) and
`σ̂ i = ↑(σ̂ i).re` for `i ∈ Icc 1 d` (hk; `Finset.sum_congr rfl`):
`↑π/4 * (↑a₀ + 2 * ∑ ↑b_i * z^i) = ↑(π/4 · a₀) + ∑ ↑(π/2 · b_i) * z^i` by `push_cast`,
`mul_add`, `Finset.mul_sum`, `Finset.sum_congr rfl fun i _ => by ring`.

## 5. Part 3: `Herglotz/Circle.lean`

Throughout `H` is differentiable on `ball 0 1` and `h t := H (↑r * exp (↑t * I))`.

### 5.1 `continuous_comp_circle_of_differentiableOn`

`hH.continuousOn.comp_continuous (by fun_prop) (fun t => ?_)` (`ContinuousOn.comp_continuous
(hg : ContinuousOn g s) (hf : Continuous f) (hs : ∀ x, f x ∈ s) : Continuous (g ∘ f)`), membership
`‖↑r * exp (↑t * I)‖ = r < 1` (§2, `0 ≤ r`).

### 5.2 `circleCoeff_eq_taylorCoeff`

`(2π)⁻¹ ∫₀^{2π} H(r e^{it}) e^{−ikt} dt = taylorCoeff H k · r^k`, `0 < r < 1`.  Route (Mathlib
only; the integral formula for the coefficients is Tau Ceti's `TauCeti.coeff_cauchyPowerSeries`
in `TauCeti/Analysis/Complex/PowerSeries/FourierCoeff.lean`, whose 12-line proof is reproduced in
step 2 — no vendoring needed).

1. *Identify the Cauchy series with the Taylor series.*  `R : NNReal := ⟨r, hr0.le⟩`.
   `hd : DifferentiableOn ℂ H (closedBall 0 R) := hH.mono (closedBall_subset_ball hr1)`.
   `hps := (hd.hasFPowerSeriesOnBall (by exact_mod_cast hr0)).hasFPowerSeriesAt :
   HasFPowerSeriesAt H (cauchyPowerSeries H 0 R) 0` (`DifferentiableOn.hasFPowerSeriesOnBall
   {R : ℝ≥0} (hd : DifferentiableOn ℂ f (closedBall c R)) (hR : 0 < R)`).
   `hA := hH.analyticAt (Metric.ball_mem_nhds 0 one_pos)`; `hA.hasFPowerSeriesAt :
   HasFPowerSeriesAt H (FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n H 0 /
   n.factorial)) 0` (`AnalyticAt.hasFPowerSeriesAt`).  `hps.eq_formalMultilinearSeries
   hA.hasFPowerSeriesAt` (`HasFPowerSeriesAt.eq_formalMultilinearSeries`) and
   `FormalMultilinearSeries.coeff_ofScalars` give
   `(cauchyPowerSeries H 0 R).coeff k = taylorCoeff H k`.
2. *Coefficient as an integral* (private helper, Tau Ceti `coeff_cauchyPowerSeries` with `c = 0`):
   `(cauchyPowerSeries H 0 R).coeff k = (2π : ℂ)⁻¹ • ∫ θ in 0..2π, circleMap 0 R θ ^ (-(k : ℤ)) •
   H (circleMap 0 R θ)`.  Proof: `h := (cauchyPowerSeries H 0 R).apply_eq_pow_smul_coeff (n := k)
   (z := 1)` (`FormalMultilinearSeries.apply_eq_pow_smul_coeff : (p n fun _ => z) = z ^ n •
   p.coeff n`), `one_pow, one_smul` at `h`; `cauchyPowerSeries_apply : (cauchyPowerSeries f c R n
   fun _ => w) = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (w / (z - c)) ^ n • (z - c)⁻¹ • f z`;
   unfold `circleIntegral` (`∫ θ in 0..2π, deriv (circleMap c R) θ • f (circleMap c R θ)`),
   `deriv_circleMap : deriv (circleMap c R) θ = circleMap 0 R θ * I`, `circleMap_sub_center`,
   `zpow_neg`, `zpow_natCast`, `circleMap_ne_center (hR : R ≠ 0)`; the integrand becomes
   `I • (circleMap 0 R θ ^ (-(k:ℤ)) • H (circleMap 0 R θ))` and `(2πI)⁻¹ • I = (2π)⁻¹`
   (`intervalIntegral.integral_smul`, `field_simp`).
3. *Back to `e^{−ikθ}`.*  `circleMap_zero : circleMap 0 R θ = ↑R * exp (↑θ * I)`;
   `(↑r * e^{iθ}) ^ (-(k:ℤ)) = (↑r ^ k)⁻¹ * exp (-(↑k * ↑θ * I))` (`zpow_neg`, `zpow_natCast`,
   `mul_pow`, `mul_inv`, `← Complex.exp_nat_mul`, `Complex.exp_neg`, `ring_nf` in the exponent).
   Pull out the constant (`intervalIntegral.integral_const_mul`, `smul_eq_mul`): so
   `taylorCoeff H k = (↑r ^ k)⁻¹ * ((2π)⁻¹ * ∫ h t * e^{−ikt})`; multiply by `↑r ^ k ≠ 0`
   (`pow_ne_zero`, `Complex.ofReal_ne_zero.2 hr0.ne'`).  (~35 lines total.)

### 5.3 `circleCoeff_neg_eq_zero`

Route of Tau Ceti `DiffContOnCl.intervalIntegral_circleMap_zpow_smul_eq_zero` (Mathlib only).
Write `k = n + 1` (`obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩`).  `g z := z ^ n * H z`
is differentiable on `closedBall 0 r ⊆ ball 0 1`, hence `DiffContOnCl ℂ g (ball 0 r)`
(`DifferentiableOn.diffContOnCl` after `closure_ball 0 hr0.ne'`), and
`DiffContOnCl.circleIntegral_eq_zero hr0.le : ∮ z in C(0, r), g z = 0` (Cauchy–Goursat).  Unfold
`circleIntegral`, `deriv_circleMap`, `circleMap_zero`: the integrand is
`(↑r e^{iθ} I) * ((↑r e^{iθ}) ^ n * H (↑r e^{iθ})) = (I * ↑r ^ (n+1)) * (h θ * exp (↑(n+1) * ↑θ *
I))` (`mul_pow`, `← Complex.exp_nat_mul`, `pow_succ`, `ring`).  So
`(I * ↑r ^ (n+1)) * ∫ h θ e^{i(n+1)θ} = 0` (`intervalIntegral.integral_const_mul`), and
`I * ↑r ^ (n+1) ≠ 0` gives the claim (`mul_eq_zero`, `Complex.I_ne_zero`).  (~25 lines.)

### 5.4 `realTrig_eq_sum_exp`

Unfold `realTrig`; `push_cast`; `Complex.re_eq_add_conj : (z.re : ℂ) = (z + conj z) / 2` for
`S := ∑ ξ_k e^{ikt}`, so `↑(2 * S.re) = S + conj S`; `conj S = ∑ conj ξ_k * conj e^{ikt}`
(`map_sum`, `map_mul`); `conj (exp (↑k * ↑t * I)) = exp (-(↑k * ↑t * I))`
(`← Complex.exp_conj`, `map_mul`, `Complex.conj_natCast`, `Complex.conj_ofReal`,
`Complex.conj_I`, `ring_nf`); `Finset.sum_add_distrib`.

### 5.5 `integral_realTrig_mul_circle`

`(2π)⁻¹ ∫ ↑T(t) · h t = ξ₀ · a₀ + ∑_{k=1}^d conj ξ_k · a_k r^k`, `a_k := taylorCoeff H k`.

1. Pointwise (§5.4): `↑T t * h t = ↑ξ₀ * h t + ∑_k (ξ k * (h t * e^{ikt}) + conj (ξ k) * (h t *
   e^{−ikt}))` (`add_mul`, `Finset.sum_mul`, `ring`).
2. Integrate: `intervalIntegral.integral_add`, `intervalIntegral.integral_finsetSum`,
   `intervalIntegral.integral_add`, `intervalIntegral.integral_const_mul`; all integrands are
   continuous (§5.1 and `fun_prop`), so `Continuous.intervalIntegrable _ 0 (2π)`.
3. Evaluate: `(2π)⁻¹ ∫ h = a₀` (§5.2 with `k = 0`: `Nat.cast_zero, zero_mul, neg_zero,
   Complex.exp_zero, mul_one, pow_zero`); `∫ h e^{ikt} = 0` (§5.3, `k ≥ 1` from `Finset.mem_Icc`);
   `(2π)⁻¹ ∫ h e^{−ikt} = a_k r^k` (§5.2).
4. Distribute `(2π)⁻¹` (`mul_add`, `Finset.mul_sum`) and `Finset.sum_congr rfl` + `ring`.
(~40 lines.)

### 5.6 `integral_realTrig_mul_re_of_jet`

`(2π)⁻¹ ∫ T(t) · Re h(t) dt = Re ((2π : ℂ)⁻¹ ∫ ↑T(t) · h t dt)`: pointwise
`(↑(T t) * h t).re = T t * (h t).re` (`Complex.re_ofReal_mul`), `intervalIntegral.intervalIntegral_re`
(integrable: continuous), `(2π : ℂ)⁻¹ = ↑((2π)⁻¹)` and `Complex.re_ofReal_mul`.  By §5.5 with
`a₀ = ↑μ`, `a_k = 2 q_k` (`hH0`, `hHk` under `Finset.sum_congr rfl`):
`Re(ξ₀ μ + ∑ conj ξ_k (2 q_k) r^k) = ξ₀ μ + 2 ∑ Re(ξ_k conj q_k) r^k`: `Complex.re_sum`,
`↑r ^ k = ↑(r ^ k)` (`Complex.ofReal_pow`), `(2 : ℂ) = ↑(2:ℝ)`, `Complex.re_mul_ofReal`,
`Complex.re_ofReal_mul`, and `(conj ξ * q).re = (ξ * conj q).re` (`← Complex.conj_re`, `map_mul`,
`Complex.conj_conj`, `mul_comm`); `Finset.mul_sum`.

### 5.7 `integral_realTrig_mul_re_le`

Pointwise `T t * (h t).re ≤ |T t| * |(h t).re| ≤ M * |T t|` (`le_abs_self`, `abs_mul`,
`mul_le_mul_of_nonneg_left (hM _ hmem) (abs_nonneg _)`, `mul_comm`), where `hmem : h`'s argument
`∈ ball 0 1` (§2, `0 ≤ r < 1`).  `intervalIntegral.integral_mono_on (by positivity) hi₁ hi₂`
(continuous integrands; `realTrig` continuity §3.0), `intervalIntegral.integral_const_mul`, and
`mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2π)⁻¹)`; `ring` to reorder.

### 5.8 `abs_le_integral_abs_realTrig`

Apply §5.5 to `H := fun _ => (1 : ℂ)` (`differentiableOn_const`), `r := 1/2`: `taylorCoeff
(fun _ => 1) k = if k = 0 then 1 else 0` (`iteratedDeriv_const`), so
`(2π : ℂ)⁻¹ ∫ ↑T(t) = ↑ξ₀` (`mul_one`, the sum vanishes since `k ≠ 0` on `Icc 1 d`).  With
`intervalIntegral.integral_ofReal` and `Complex.ofReal_inj`: `(2π)⁻¹ ∫ T = ξ₀`.  Then
`|ξ₀| = (2π)⁻¹ |∫ T| ≤ (2π)⁻¹ ∫ |T|` (`abs_mul`, `abs_of_pos`,
`intervalIntegral.abs_integral_le_integral_abs (by positivity : (0:ℝ) ≤ 2 * π)`).

### 5.9 `le_of_forall_Ioo_sum_pow_le`

`f r := A + 2 * ∑ k ∈ Icc 1 d, b k * r ^ k` is continuous (`fun_prop`), so
`Tendsto f (𝓝[<] 1) (𝓝 (f 1))` (`(hcont.tendsto 1).mono_left nhdsWithin_le_nhds`), and
`f 1 = A + 2 ∑ b k` (`one_pow, mul_one`).  `Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1) :
Ioo 0 1 ∈ 𝓝[<] 1`, so `∀ᶠ r in 𝓝[<] 1, f r ≤ C` (`Filter.eventually_of_mem _ h`).
`le_of_tendsto htend hev` (the filter `𝓝[<] (1:ℝ)` is `NeBot` by instance).

### 5.10 The phase choice: `phaseChoice_mu_eq`, `phaseChoice_abs_mu_le`, `phaseChoice_norm_q_le`, `phaseChoice_mul_mu`, `phaseChoice_re_mul_conj`

Always first `a = ↑a.re` from `0 ≤ a` (§2).
* `phaseChoice_mu_eq`: `ph ↑x = ↑x / ↑‖↑x‖ = ↑(x / |x|)` (`ph`, `Complex.norm_real`,
  `Real.norm_eq_abs`, `Complex.ofReal_div`); then `push_cast`.  (At `x = 0` both sides are `0`
  by Lean's `x / 0 = 0`, matching the paper's `ph(0) = 0`, line 221.)
* `phaseChoice_abs_mu_le`: `|a.re · x/|x|| = a.re · |x/|x||` (`abs_mul`, `abs_of_nonneg`) and
  `|x/|x|| ≤ 1` (`abs_div`, `abs_abs`, `div_self_le_one`); then `Complex.le_def` (real parts; the
  imaginary parts are `0 = a.im`).
* `phaseChoice_norm_q_le`: `‖a * ph w‖ = ‖a‖ ‖ph w‖ ≤ ‖a‖ = a.re` (`norm_mul`; `‖ph w‖ =
  ‖w‖/‖w‖ ≤ 1`: `ph`, `norm_div`, `Complex.norm_real`, `norm_norm`, `div_self_le_one`), then
  `Complex.le_def`.
* `phaseChoice_mul_mu`: `rcases eq_or_ne x 0 with rfl | hx`; `simp`; otherwise `field_simp` and
  `abs_mul_abs_self x : |x| * |x| = x * x`.
* `phaseChoice_re_mul_conj`: `rcases eq_or_ne w 0`; for `w ≠ 0`:
  `w * conj (↑a.re * (w / ↑‖w‖)) = ↑a.re * (w * conj w) / ↑‖w‖` (`map_mul`, `map_div₀`,
  `Complex.conj_ofReal`), `w * conj w = ↑(‖w‖ ^ 2)` (`Complex.mul_conj`,
  `Complex.normSq_eq_norm_sq`), so the product is `↑(a.re * ‖w‖)` (`field_simp`), whose real part
  is `a.re * ‖w‖` (`Complex.ofReal_re`).

### 5.11 `weighted_sum_le_of_abs_re_le`

`μ := (σ̂ 0).re * (ξ₀ / |ξ₀|)`, `q k := σ̂ k * ph (ξ k)`.  For `r ∈ Ioo 0 1`:
`integral_realTrig_mul_re_of_jet hH hH0 hHk ξ₀ ξ hr0 hr1` gives
`(2π)⁻¹ ∫ T · Re h = ξ₀ μ + 2 ∑ Re(ξ_k conj q_k) r^k
= (σ̂ 0).re |ξ₀| + 2 ∑ (σ̂ k).re ‖ξ k‖ r^k` (`phaseChoice_mul_mu`, and
`phaseChoice_re_mul_conj (hk k hk') (ξ k)` under `Finset.sum_congr rfl`), and
`integral_realTrig_mul_re_le hH hM d ξ₀ ξ hr0.le hr1` bounds it by `M ‖T‖`.  Conclude with
`le_of_forall_Ioo_sum_pow_le` (`A := (σ̂ 0).re |ξ₀|`, `b k := (σ̂ k).re ‖ξ k‖`, `C := M ‖T‖`;
`mul_assoc` to match `b k * r ^ k`).

## 6. Part 4: `Herglotz/BoundedRe.lean`

### 6.1 `eventuallyEq_arctan_tan_jetPoly`

`w z := ↑π / 4 * h z` is continuous (`fun_prop`) with `w 0 = ↑(π/4 · μ)` (§3.17), and
`|π/4 · μ| < π/2` (`|μ| < 2`).  `U := {z | |(w z).re| < π / 2}` is open
(`isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp hw)) continuous_const`) and contains
`0`, so `U ∈ 𝓝 0` (`IsOpen.mem_nhds`).  For `z ∈ U`: `Complex.arctan (Complex.tan (w z)) = w z`
(M05 `arctan_tan_eq`; Mathlib fallback `Complex.arctan_tan (h₀ : z ≠ π / 2) (h₁ : -(π / 2) <
z.re) (h₂ : z.re ≤ π / 2)`, `h₀` since `Re (w z) ≠ π/2`), and `4 / ↑π * (↑π / 4 * h z) = h z`
(`field_simp`, `Complex.ofReal_ne_zero.2 Real.pi_ne_zero`).  `Filter.eventually_of_mem hU _`.

### 6.2 `taylorCoeff_arctan_eq_of_taylorCoeff_eq`

`h`, `b` as in §2, `ψ := fun w => 4 / ↑π * Complex.arctan w`.
1. `hb : AnalyticAt ℂ b 0 := analyticAt_tan_jetPoly (by linarith) q d`.
2. `B 0 = b 0 = Complex.tan (↑π / 4 * ↑μ)`: `taylorCoeff F 0 = F 0` (§2) and `hBk 0 (zero_le _)`;
   the sum vanishes at `0` (§3.17).
3. `‖B 0‖ < 1`: M05 `norm_tan_lt_one` with `|Re(π/4 · μ)| = π/4 |μ| < π/4`.
4. `hψ : AnalyticAt ℂ ψ (B 0)`: `analyticAt_const.mul ((differentiableOn_arctan_ball).analyticAt
   (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h3)))` (M05).
5. `lemmaB_2 hB hb (fun k hk => hBk k hk) hψ : ∀ k ≤ d, taylorCoeff (ψ ∘ B) k = taylorCoeff
   (ψ ∘ b) k`.  `ψ ∘ B` is definitionally `fun z => 4 / ↑π * Complex.arctan (B z)`.
6. `ψ ∘ b =ᶠ[𝓝 0] h` (§6.1), so `taylorCoeff (ψ ∘ b) k = taylorCoeff h k` (unfold
   `taylorCoeff`; `Filter.EventuallyEq.iteratedDeriv_eq k`).
7. `taylorCoeff h k = if k = 0 then ↑μ else 2 * q k` (`taylorCoeff_jetPoly`); for
   `k ∈ Icc 1 d`, `k ≠ 0`.

### 6.3 `norm_lt_one_of_schurClass`

By contradiction: `z ∈ ball 0 1` with `1 ≤ ‖B z‖`; with `hB.2` this is `‖B z‖ = 1` and
`IsMaxOn (norm ∘ B) (ball 0 1) z` (`isMaxOn_iff`, `hB.2 x hx`).  Mathlib
`Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (hc : IsPreconnected U) (ho : IsOpen U)
(hd : DifferentiableOn ℂ f U) (hcU : c ∈ U) (hm : IsMaxOn (norm ∘ f) U c) : EqOn f (const E (f c))
U` with `(convex_ball 0 1).isPreconnected`, `isOpen_ball`, `hB.1`; evaluate at `0`
(`Metric.mem_ball_self one_pos`): `‖B 0‖ = ‖B z‖ = 1`, contradicting `h0`.

### 6.4 `differentiableOn_arctan_comp`

`(differentiableOn_arctan_ball.comp hB (fun z hz => mem_ball_zero_iff.2 (hB1 z hz))).const_mul
(4 / ↑π)` (`DifferentiableOn.comp (hg : DifferentiableOn 𝕜 g t) (hf : DifferentiableOn 𝕜 f s)
(st : MapsTo f s t)`; M05 `differentiableOn_arctan_ball`).

### 6.5 `proposition4_4` (pinned)

1. `h0 : 0 ≤ σ̂ 0 := le_trans (Complex.zero_le_real.2 (abs_nonneg μ)) hμ`.
2. `hG := schurClass_tan_herglotz hσm hσ h0 h1`.
3. `hc : ∀ k ≤ d, (‖taylorCoeff b k‖ : ℂ) ≤ taylorCoeff G k := fun k hk => (lemma4_6 hσm hσ hμ hq
   k hk).2`.
4. `obtain ⟨B, hB, hBk⟩ := proposition4_3 hG hc` (M07).
5. `hμ1 : |μ| < 1` (§2: `|μ| ≤ (σ̂ 0).re < 1`).
6. `obtain ⟨hH0, hHk⟩ := taylorCoeff_arctan_eq_of_taylorCoeff_eq hμ1 q
   (hB.1.analyticAt (Metric.ball_mem_nhds 0 one_pos)) hBk`.
7. `‖B 0‖ < 1` (as §6.2 steps 2–3; or reuse them via a private helper), `hB1 :=
   norm_lt_one_of_schurClass hB this`.
8. `refine ⟨fun z => 4 / ↑π * Complex.arctan (B z), differentiableOn_arctan_comp hB.1 hB1,
   fun z hz => ?_, hH0, hHk⟩`: `(4 / ↑π * w).re = 4/π * w.re` (`4 / ↑π = ((4 / π : ℝ) : ℂ)` by
   `push_cast`, `Complex.re_ofReal_mul`), `|4/π · w.re| = 4/π |w.re| < 4/π · π/4 = 1` with M05
   `abs_re_arctan_lt (hB1 z hz)` (`abs_mul`, `abs_of_pos`, `field_simp`/`div_mul_cancel₀`).

### 6.6 `norm_fourierCoeffR_le_one_sub_re`

Let `e t := exp (-(↑k * ↑t * I))` (`k : ℤ`, `k ≠ 0`).
1. `∫₀^{2π} e = 0`: `-(↑k * ↑t * I) = ↑(-k) * ↑t * I` (`push_cast; ring`) and M01
   `integral_exp_int_mul (-k) = if -k = 0 then 2π else 0 = 0` (`neg_eq_zero`, `hk`).
2. Hence `fourierCoeffR σ k = (2π)⁻¹ ∫ (↑(σ t) − 1) * e t` (`sub_mul`, `one_mul`,
   `intervalIntegral.integral_sub`; integrability §3.1 and continuity of `e`).
3. `‖·‖ ≤ (2π)⁻¹ ∫ ‖(↑(σ t) − 1) e t‖ = (2π)⁻¹ ∫ (1 − σ t)`
   (`norm_mul`, `intervalIntegral.norm_integral_le_integral_norm (by positivity)`,
   `‖e t‖ = 1` via `-(↑k * ↑t * I) = ↑(-(k * t)) * I` and `Complex.norm_exp_ofReal_mul_I`,
   `‖↑(σ t) − 1‖ = |σ t − 1| = 1 − σ t` by `← Complex.ofReal_one`, `← Complex.ofReal_sub`,
   `Complex.norm_real`, `abs_of_nonpos`; `intervalIntegral.integral_congr`).
4. `(2π)⁻¹ ∫ (1 − σ) = 1 − (2π)⁻¹ ∫ σ = 1 − (σ̂ 0).re` (`intervalIntegral.integral_sub`,
   `intervalIntegral.integral_const`, `fourierCoeffR_zero_eq_ofReal`).

### 6.7 `corollary4_7_of_eq_one`

`(σ̂ 0).re = 1` (`h1`, `Complex.one_re`).  For `k ∈ Icc 1 d`, `(k : ℤ) ≠ 0` (`by exact_mod_cast`
/ `omega`), so `‖σ̂ k‖ ≤ 1 − 1 = 0` (§6.6), `σ̂ k = 0`, `(σ̂ k).re = 0`; the left side is
`1 * |ξ₀| + 2 * 0 = |ξ₀|` (`Finset.sum_eq_zero`), and §5.8 concludes.

### 6.8 `corollary4_7_of_lt_one`

`μ := (σ̂ 0).re * (ξ₀ / |ξ₀|)`, `q k := σ̂ k * ph (ξ k)`;
`hμ := phaseChoice_abs_mu_le h0 ξ₀`, `hq := fun k hk' => phaseChoice_norm_q_le (hk k hk') (ξ k)`;
`obtain ⟨H, hHd, hHre, hH0, hHk⟩ := proposition4_4 (μ := μ) (q := fun k => fourierCoeffR σ k *
ph (ξ k)) hσm hσ h1 hμ hq` (pass `μ`, `q` explicitly: they are implicit and higher-order
unification from `hq` alone may fail; the same remark applies to `lemma4_6`);
`simpa using weighted_sum_le_of_abs_re_le hk ξ₀ ξ hHd (M := 1) (fun z hz => (hHre z hz).le) hH0
hHk` (`one_mul`).

### 6.9 `corollary4_7` (pinned)

`by_cases hc : fourierCoeffR σ 0 = 1`.  If so, `corollary4_7_of_eq_one hσm hσ hc ξ₀ ξ`.  Else
`h1 : σ̂ 0 < 1`: `Complex.lt_def` needs `(σ̂ 0).re < 1` and `(σ̂ 0).im = 0`; the latter from `h0`
(`Complex.nonneg_iff`), the former from `(σ̂ 0).re ≤ 1` (§3.0) and `(σ̂ 0).re ≠ 1` (else
`σ̂ 0 = 1` by `Complex.ext`, contradicting `hc`).  Then `corollary4_7_of_lt_one hσm hσ h0 h1 hk ξ₀
ξ`.

## 7. Lean statements (verbatim from the scaffold)

Generated from the committed files (everything between `namespace WL1` and `end WL1`; the
module file `WeightedL1/Herglotz.lean` contains only imports and the module docstring).

### `WeightedL1/Herglotz/Basic.lean`

```lean
/-- The Herglotz integral `H_*(z) = (2π)⁻¹ ∫₀^{2π} σ(t) (e^{it} + z) / (e^{it} - z) dt`, equal
on `𝔻` to `σ̂(0) + 2 ∑_{k ≥ 1} σ̂(k) z^k` of (4.6). -/
def herglotz (σ : ℝ → ℝ) (z : ℂ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (σ t : ℂ) * ((exp (↑t * I) + z) / (exp (↑t * I) - z))

/-! ### Integrability helpers -/

/-- A bounded measurable real function times a continuous complex function is interval
integrable. -/
theorem intervalIntegrable_ofReal_mul_of_abs_le_one {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσ : ∀ t, |σ t| ≤ 1) {f : ℝ → ℂ} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b)) :
    IntervalIntegrable (fun t => (σ t : ℂ) * f t) volume a b := by
  sorry

/-- A bounded measurable real function times a continuous real function is interval
integrable. -/
theorem intervalIntegrable_mul_of_abs_le_one {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσ : ∀ t, |σ t| ≤ 1) {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b)) :
    IntervalIntegrable (fun t => σ t * f t) volume a b := by
  sorry

/-! ### The kernel `(e^{it} + z) / (e^{it} - z)` -/

/-- `1 - ‖z‖ ≤ ‖e^{it} - z‖`. -/
theorem one_sub_norm_le_norm_exp_sub (t : ℝ) (z : ℂ) : 1 - ‖z‖ ≤ ‖exp (↑t * I) - z‖ := by
  sorry

/-- For `‖z‖ < 1` the kernel has no pole on the circle: `e^{it} - z ≠ 0`. -/
theorem exp_mul_I_sub_ne_zero (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : exp (↑t * I) - z ≠ 0 := by
  sorry

/-- The finite geometric expansion of the Herglotz kernel, with `u = z e^{-it}`:
`(e^{it} + z)/(e^{it} - z) = 1 + 2 ∑_{k=1}^d z^k e^{-ikt} + 2 u^{d+1}/(1 - u)`. -/
theorem herglotzKernel_expand (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) (d : ℕ) :
    (exp (↑t * I) + z) / (exp (↑t * I) - z) =
      1 + 2 * ∑ k ∈ Finset.Icc 1 d, z ^ k * exp (-(↑k * ↑t * I)) +
        2 * (z * exp (-(↑t * I))) ^ (d + 1) / (1 - z * exp (-(↑t * I))) := by
  sorry

/-- The real part of the Herglotz kernel is bounded below by `(1 - ‖z‖)/(1 + ‖z‖) > 0`. -/
theorem le_re_herglotzKernel (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤ ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re := by
  sorry

/-- The real part of the Herglotz kernel (the Poisson kernel) has mean `1` on the circle. -/
theorem integral_re_herglotzKernel {z : ℂ} (hz : ‖z‖ < 1) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re = 1 := by
  sorry

/-! ### Expansion, jet and analyticity of `H_*` -/

/-- `σ̂(0)` is real: `σ̂(0) = (2π)⁻¹ ∫₀^{2π} σ`. -/
theorem fourierCoeffR_zero_eq_ofReal (σ : ℝ → ℝ) :
    fourierCoeffR σ 0 = (((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, σ t : ℝ) : ℂ) := by
  sorry

/-- `H_*(0) = σ̂(0)`. -/
theorem herglotz_zero (σ : ℝ → ℝ) : herglotz σ 0 = fourierCoeffR σ 0 := by
  sorry

/-- The expansion of `H_*` of order `d` with its remainder integral. -/
theorem herglotz_eq_add_remainder {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) (d : ℕ) :
    herglotz σ z = fourierCoeffR σ 0 + 2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * z ^ k +
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        (σ t : ℂ) * (2 * (z * exp (-(↑t * I))) ^ (d + 1) / (1 - z * exp (-(↑t * I)))) := by
  sorry

/-- The remainder estimate: `‖H_*(z) - (σ̂(0) + 2 ∑_{k=1}^d σ̂(k) z^k)‖ ≤ 2‖z‖^{d+1}/(1 - ‖z‖)`. -/
theorem norm_herglotz_sub_le {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) (d : ℕ) :
    ‖herglotz σ z - (fourierCoeffR σ 0 + 2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * z ^ k)‖ ≤
      2 * ‖z‖ ^ (d + 1) / (1 - ‖z‖) := by
  sorry

/-- The jet of `H_*` at `0`: `σ̂(0), 2σ̂(1), …, 2σ̂(d)`. -/
theorem hasJet_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) (d : ℕ) :
    HasJet (herglotz σ) d
      (fun k => if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k) := by
  sorry

/-- The jet of the polynomial `a + 2 ∑_{k=1}^d q_k z^k` is `a, 2q_1, …, 2q_d`. -/
theorem hasJet_jetPoly (a : ℂ) (q : ℕ → ℂ) (d : ℕ) :
    HasJet (fun z => a + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k) d
      (fun k => if k = 0 then a else 2 * q k) := by
  sorry

/-- Taylor coefficients of the polynomial `a + 2 ∑_{j=1}^d q_j z^j`. -/
theorem taylorCoeff_jetPoly (a : ℂ) (q : ℕ → ℂ) (d : ℕ) {k : ℕ} (hk : k ≤ d) :
    taylorCoeff (fun z => a + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j) k =
      if k = 0 then a else 2 * q k := by
  sorry

/-- **Lemma 4.5 (1)**: `H_*` is analytic on `𝔻`. -/
theorem differentiableOn_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) :
    DifferentiableOn ℂ (herglotz σ) (ball 0 1) := by
  sorry

/-- The Taylor coefficients of `H_*`: `σ̂(0)` and `2σ̂(k)` for `k ≥ 1` (the expansion (4.6)). -/
theorem taylorCoeff_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) (k : ℕ) :
    taylorCoeff (herglotz σ) k = if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k := by
  sorry

/-! ### The real part of `H_*` -/

/-- `Re H_*(z) = (2π)⁻¹ ∫ σ(t) Re((e^{it} + z)/(e^{it} - z)) dt` (the Poisson integral of `σ`). -/
theorem re_herglotz_eq_integral {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (herglotz σ z).re =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, σ t * ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re := by
  sorry

/-- Quantitative upper bound: `(1-‖z‖)/(1+‖z‖) · (1 - Re σ̂(0)) ≤ 1 - Re H_*(z)`. -/
theorem le_one_sub_re_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ‖z‖) / (1 + ‖z‖) * (1 - (fourierCoeffR σ 0).re) ≤ 1 - (herglotz σ z).re := by
  sorry

/-- Quantitative lower bound: `(1-‖z‖)/(1+‖z‖) · (1 + Re σ̂(0)) ≤ 1 + Re H_*(z)`. -/
theorem le_one_add_re_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ‖z‖) / (1 + ‖z‖) * (1 + (fourierCoeffR σ 0).re) ≤ 1 + (herglotz σ z).re := by
  sorry

/-- **Lemma 4.5 (2)**: `|Re H_*| < 1` on `𝔻` when `0 ≤ σ̂(0) < 1`. -/
theorem abs_re_herglotz_lt_one {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1) :
    ∀ z ∈ ball (0 : ℂ) 1, |(herglotz σ z).re| < 1 := by
  sorry

/-! ### Composition with `tan` -/

/-- `cos w ≠ 0` on the strip `|Re w| < π/2`. -/
theorem cos_ne_zero_of_abs_re_lt_pi_div_two {w : ℂ} (hw : |w.re| < π / 2) :
    Complex.cos w ≠ 0 := by
  sorry

/-- `tan ∘ f` is analytic at `z₀` if `f` is and `cos (f z₀) ≠ 0`. -/
theorem analyticAt_tan_comp_of_cos_ne_zero {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hc : Complex.cos (f z₀) ≠ 0) : AnalyticAt ℂ (fun z => Complex.tan (f z)) z₀ := by
  sorry

/-- **Lemma 4.5 (4)**: `G = tan(π/4 · H_*)` belongs to the Schur class. -/
theorem schurClass_tan_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1) :
    SchurClass (fun z => Complex.tan (↑π / 4 * herglotz σ z)) := by
  sorry

/-- **Lemma 4.5 (3)**: `b = tan(π/4 · h)`, `h = μ + 2 ∑_{k=1}^d q_k z^k`, is analytic at `0` (it
suffices that `|μ| < 2`). -/
theorem analyticAt_tan_jetPoly {μ : ℝ} (hμ : |μ| < 2) (q : ℕ → ℂ) (d : ℕ) :
    AnalyticAt ℂ
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))) 0 := by
  sorry

/-- **Lemma 4.5** (p. 6): under the hypotheses of Proposition 4.4, (1) `H_*` is analytic on
`𝔻`, (2) `|Re H_*| < 1` on `𝔻`, (3) `b = tan(π/4 · (μ + 2 ∑ q_k z^k))` is analytic near `0`,
(4) `G = tan(π/4 · H_*)` is in the Schur class.  (The hypotheses `σ̂(k) ≥ 0`, `|q_k| ≤ σ̂(k)` of
the paper are not needed here.) -/
theorem lemma4_5 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    (h1 : fourierCoeffR σ 0 < 1) {μ : ℝ} (hμ : ((|μ| : ℝ) : ℂ) ≤ fourierCoeffR σ 0)
    (q : ℕ → ℂ) (d : ℕ) :
    DifferentiableOn ℂ (herglotz σ) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, |(herglotz σ z).re| < 1) ∧
      AnalyticAt ℂ
        (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))) 0 ∧
      SchurClass (fun z => Complex.tan (↑π / 4 * herglotz σ z)) := by
  sorry
```

### `WeightedL1/Herglotz/TanJet.lean`

```lean
/-- Jet majorization for `tan` (the core of Lemma 4.6, around the constant terms): if `F`, `G`
have jets `c`, `a` with real constant terms `|c₀| ≤ a₀ = y < π/2` and `|c_k| ≤ a_k` for
`1 ≤ k ≤ d`, then `tan ∘ F` and `tan ∘ G` have jets `e₁`, `e₂` with `|e₁ k| ≤ e₂ k` for `k ≤ d`,
and `e₂ k ≥ (1 + tan² y) a_k` for `1 ≤ k ≤ d` (the contribution of the linear term). -/
theorem exists_hasJet_tan_majorant {F G : ℂ → ℂ} {d : ℕ} {c a : ℕ → ℂ} {x y : ℝ}
    (hF : HasJet F d c) (hG : HasJet G d a) (hc0 : c 0 = x) (ha0 : a 0 = y) (hxy : |x| ≤ y)
    (hy : y < π / 2) (hca : ∀ k ∈ Finset.Icc 1 d, (‖c k‖ : ℂ) ≤ a k) :
    ∃ e₁ e₂ : ℕ → ℂ, HasJet (fun z => Complex.tan (F z)) d e₁ ∧
      HasJet (fun z => Complex.tan (G z)) d e₂ ∧ (∀ k ≤ d, (‖e₁ k‖ : ℂ) ≤ e₂ k) ∧
      ∀ k ∈ Finset.Icc 1 d, ((1 + Real.tan y ^ 2 : ℝ) : ℂ) * a k ≤ e₂ k := by
  sorry

/-- `G = tan(π/4 · H_*)` is analytic at `0` (no hypothesis on `σ̂(0)` beyond `|σ| ≤ 1`). -/
theorem analyticAt_tan_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) :
    AnalyticAt ℂ (fun z => Complex.tan (↑π / 4 * herglotz σ z)) 0 := by
  sorry

/-- **Lemma 4.6** (p. 7): with `α_k`, `η_k` the Taylor coefficients of `G = tan(π/4 · H_*)` and
`b = tan(π/4 · (μ + 2 ∑_{k=1}^d q_k z^k))`, `α_k ≥ 0` and `|η_k| ≤ α_k` for `k ≤ d`.  (The
hypothesis `σ̂(0) < 1` of the paper is not needed: `σ̂(0) ≤ 1` follows from `|σ| ≤ 1`.) -/
theorem lemma4_6 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ} {μ : ℝ}
    {q : ℕ → ℂ} (hμ : ((|μ| : ℝ) : ℂ) ≤ fourierCoeffR σ 0)
    (hq : ∀ k ∈ Finset.Icc 1 d, (‖q k‖ : ℂ) ≤ fourierCoeffR σ k) :
    ∀ k ≤ d, 0 ≤ taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) k ∧
      (‖taylorCoeff
          (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j))) k‖ : ℂ) ≤
        taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) k := by
  sorry

/-- The constant coefficient of `G`: `α_0 = tan(π σ̂(0)/4)`. -/
theorem taylorCoeff_tan_herglotz_zero (σ : ℝ → ℝ) :
    taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) 0 =
      Complex.tan (↑π / 4 * fourierCoeffR σ 0) := by
  sorry

/-- Positivity of the coefficients of `G` (used in Lemmas 7.5 and 7.7): `α_0 > 0` if
`σ̂(0) > 0`, and `α_k > 0` if `σ̂(k) > 0`, `1 ≤ k ≤ d`, when `σ̂(j) ≥ 0` for `j ≤ d`. -/
theorem lemma4_6_pos {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) :
    (0 < fourierCoeffR σ 0 → 0 < taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) 0) ∧
      ∀ k ∈ Finset.Icc 1 d, 0 < fourierCoeffR σ k →
        0 < taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) k := by
  sorry

/-- Truncating `H_*` at degree `d` does not change the first `d + 1` Taylor coefficients of
`G = tan(π/4 · H_*)` (paper, lines 1221 and 1442, via Lemma B.2). -/
theorem taylorCoeff_tan_herglotz_eq_trunc {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσ : ∀ t, |σ t| ≤ 1) (d : ℕ) {k : ℕ} (hk : k ≤ d) :
    taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) k =
      taylorCoeff (fun z => Complex.tan (↑π / 4 *
        (fourierCoeffR σ 0 + 2 * ∑ j ∈ Finset.Icc 1 d, fourierCoeffR σ j * z ^ j))) k := by
  sorry

/-- The truncation of `taylorCoeff_tan_herglotz_eq_trunc` in the form of Lemma 7.4:
`α_k` are the coefficients of `tan(x + ∑_{i=1}^d v_i z^i)` with `x = π σ̂(0)/4`,
`v_i = π σ̂(i)/2` (real when `σ̂(i) ≥ 0`). -/
theorem taylorCoeff_tan_herglotz_eq_real {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ} (h0 : 0 ≤ fourierCoeffR σ 0)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) {k : ℕ} (hkd : k ≤ d) :
    taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) k =
      taylorCoeff (fun z => Complex.tan (↑(π / 4 * (fourierCoeffR σ 0).re) +
        ∑ i ∈ Finset.Icc 1 d, ((π / 2 * (fourierCoeffR σ i).re : ℝ) : ℂ) * z ^ i)) k := by
  sorry
```

### `WeightedL1/Herglotz/Circle.lean`

```lean
/-! ### Fourier coefficients of analytic functions on circles -/

/-- For `H` analytic on `𝔻`, `t ↦ H(r e^{it})` is continuous (`0 ≤ r < 1`). -/
theorem continuous_comp_circle_of_differentiableOn {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun t : ℝ => H (↑r * exp (↑t * I)) := by
  sorry

/-- Nonnegative frequencies: `(2π)⁻¹ ∫₀^{2π} H(r e^{it}) e^{-ikt} dt = H^{(k)}(0)/k! · r^k`. -/
theorem circleCoeff_eq_taylorCoeff {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, H (↑r * exp (↑t * I)) * exp (-(↑k * ↑t * I)) =
      taylorCoeff H k * ↑r ^ k := by
  sorry

/-- Negative frequencies vanish (Cauchy's theorem): `∫₀^{2π} H(r e^{it}) e^{ikt} dt = 0` for
`k ≥ 1`. -/
theorem circleCoeff_neg_eq_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..2 * π, H (↑r * exp (↑t * I)) * exp (↑k * ↑t * I) = 0 := by
  sorry

/-! ### Pairing with a real trigonometric polynomial -/

/-- `T(t) = ξ₀ + ∑_{k=1}^d (ξ_k e^{ikt} + conj(ξ_k) e^{-ikt})`. -/
theorem realTrig_eq_sum_exp (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) (t : ℝ) :
    (realTrig d ξ₀ ξ t : ℂ) =
      ξ₀ + ∑ k ∈ Finset.Icc 1 d,
        (ξ k * exp (↑k * ↑t * I) + conj (ξ k) * exp (-(↑k * ↑t * I))) := by
  sorry

/-- `(2π)⁻¹ ∫ T(t) H(r e^{it}) dt = ξ₀ a₀ + ∑_{k=1}^d conj(ξ_k) a_k r^k`, `a_k` the Taylor
coefficients of `H`. -/
theorem integral_realTrig_mul_circle {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (realTrig d ξ₀ ξ t : ℂ) * H (↑r * exp (↑t * I)) =
      ξ₀ * taylorCoeff H 0 + ∑ k ∈ Finset.Icc 1 d, conj (ξ k) * taylorCoeff H k * ↑r ^ k := by
  sorry

/-- The computation (4.17): if `H` is analytic on `𝔻` with `H(z) = μ + 2 ∑_{k=1}^d q_k z^k +
O(z^{d+1})`, then `(2π)⁻¹ ∫ T(t) Re H(r e^{it}) dt = ξ₀ μ + 2 ∑_{k=1}^d Re(ξ_k conj q_k) r^k`. -/
theorem integral_realTrig_mul_re_of_jet {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    {d : ℕ} {μ : ℝ} {q : ℕ → ℂ} (hH0 : taylorCoeff H 0 = μ)
    (hHk : ∀ k ∈ Finset.Icc 1 d, taylorCoeff H k = 2 * q k) (ξ₀ : ℝ) (ξ : ℕ → ℂ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * (H (↑r * exp (↑t * I))).re =
      ξ₀ * μ + 2 * ∑ k ∈ Finset.Icc 1 d, (ξ k * conj (q k)).re * r ^ k := by
  sorry

/-- If `|Re H| ≤ M` on `𝔻`, then `(2π)⁻¹ ∫ T(t) Re H(r e^{it}) dt ≤ M ‖T‖_{L¹}`. -/
theorem integral_realTrig_mul_re_le {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, |(H z).re| ≤ M) (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * (H (↑r * exp (↑t * I))).re ≤
      M * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t|) := by
  sorry

/-- `|ξ₀| = |T̂(0)| ≤ ‖T‖_{L¹}`. -/
theorem abs_le_integral_abs_realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    |ξ₀| ≤ (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  sorry

/-- The limit `r → 1⁻` of a polynomial inequality. -/
theorem le_of_forall_Ioo_sum_pow_le {A C : ℝ} {b : ℕ → ℝ} {d : ℕ}
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, A + 2 * ∑ k ∈ Finset.Icc 1 d, b k * r ^ k ≤ C) :
    A + 2 * ∑ k ∈ Finset.Icc 1 d, b k ≤ C := by
  sorry

/-! ### The phase choice `μ = a₀ ph(ξ₀)`, `q_k = a_k ph(ξ_k)` (4.13) -/

/-- For `a ≥ 0`, `a ph(x) = Re(a) · x/|x|` is real (`x` real; both sides vanish at `x = 0`). -/
theorem phaseChoice_mu_eq {a : ℂ} (ha : 0 ≤ a) (x : ℝ) :
    a * ph x = ((a.re * (x / |x|) : ℝ) : ℂ) := by
  sorry

/-- `|Re(a) · x/|x|| ≤ a` for `a ≥ 0`. -/
theorem phaseChoice_abs_mu_le {a : ℂ} (ha : 0 ≤ a) (x : ℝ) :
    ((|a.re * (x / |x|)| : ℝ) : ℂ) ≤ a := by
  sorry

/-- `|a ph(w)| ≤ a` for `a ≥ 0`. -/
theorem phaseChoice_norm_q_le {a : ℂ} (ha : 0 ≤ a) (w : ℂ) : (‖a * ph w‖ : ℂ) ≤ a := by
  sorry

/-- `x · (a · x/|x|) = a |x|`. -/
theorem phaseChoice_mul_mu (a x : ℝ) : x * (a * (x / |x|)) = a * |x| := by
  sorry

/-- `Re(w conj(a ph(w))) = Re(a) |w|` for `a ≥ 0`. -/
theorem phaseChoice_re_mul_conj {a : ℂ} (ha : 0 ≤ a) (w : ℂ) :
    (w * conj (a * ph w)).re = a.re * ‖w‖ := by
  sorry

/-- The common core of Corollary 4.7 and Lemma 7.3: if `H` is analytic on `𝔻` with
`|Re H| ≤ M` and Taylor coefficients `μ = σ̂(0) ph(ξ₀)`, `2 q_k = 2 σ̂(k) ph(ξ_k)` (`k ≤ d`), then
`σ̂(0)|ξ₀| + 2 ∑_{k=1}^d σ̂(k)|ξ_k| ≤ M ‖T‖_{L¹}` (pairing with `Re H(r e^{it})`, then `r → 1`). -/
theorem weighted_sum_le_of_abs_re_le {σ : ℝ → ℝ} {d : ℕ}
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ) (ξ : ℕ → ℂ) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, |(H z).re| ≤ M)
    (hH0 : taylorCoeff H 0 = (((fourierCoeffR σ 0).re * (ξ₀ / |ξ₀|) : ℝ) : ℂ))
    (hHk : ∀ k ∈ Finset.Icc 1 d, taylorCoeff H k = 2 * (fourierCoeffR σ k * ph (ξ k))) :
    (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖ ≤
      M * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t|) := by
  sorry
```

### `WeightedL1/Herglotz/BoundedRe.lean`

```lean
/-! ### From `b = tan(π/4 · h)` back to `h` -/

/-- Near `0`, `(4/π) arctan(tan(π/4 · h(z))) = h(z)` for `h = μ + 2 ∑_{j=1}^d q_j z^j`, `|μ| < 2`
(so that `|Re(π/4 · h)| < π/2` near `0`). -/
theorem eventuallyEq_arctan_tan_jetPoly {μ : ℝ} (hμ : |μ| < 2) (q : ℕ → ℂ) (d : ℕ) :
    (fun z => 4 / ↑π * Complex.arctan
        (Complex.tan (↑π / 4 * (↑μ + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j)))) =ᶠ[𝓝 0]
      fun z => ↑μ + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j := by
  sorry

/-- If `B` is analytic at `0` with the Taylor coefficients of `b = tan(π/4 · h)` up to order `d`,
`h = μ + 2 ∑_{j=1}^d q_j z^j`, `|μ| < 1`, then `(4/π) arctan B` has the Taylor coefficients
`μ, 2q_1, …, 2q_d` of `h` (Lemma B.2 and `arctan ∘ tan = id` near `πμ/4`). -/
theorem taylorCoeff_arctan_eq_of_taylorCoeff_eq {μ : ℝ} (hμ : |μ| < 1) (q : ℕ → ℂ) {d : ℕ}
    {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0)
    (hBk : ∀ k ≤ d, taylorCoeff B k =
      taylorCoeff
        (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j))) k) :
    taylorCoeff (fun z => 4 / ↑π * Complex.arctan (B z)) 0 = μ ∧
      ∀ k ∈ Finset.Icc 1 d, taylorCoeff (fun z => 4 / ↑π * Complex.arctan (B z)) k = 2 * q k := by
  sorry

/-- Maximum modulus: a Schur function with `|B(0)| < 1` satisfies `|B| < 1` on `𝔻`. -/
theorem norm_lt_one_of_schurClass {B : ℂ → ℂ} (hB : SchurClass B) (h0 : ‖B 0‖ < 1) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ < 1 := by
  sorry

/-- `(4/π) arctan ∘ B` is analytic on `𝔻` when `B` is and `|B| < 1` there. -/
theorem differentiableOn_arctan_comp {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B (ball 0 1))
    (hB1 : ∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ < 1) :
    DifferentiableOn ℂ (fun z => 4 / ↑π * Complex.arctan (B z)) (ball 0 1) := by
  sorry

/-! ### Proposition 4.4 -/

/-- **Proposition 4.4** (p. 6): let `σ` be real, measurable, `|σ| ≤ 1`, with `σ̂(0) < 1`.  If
`μ ∈ ℝ` and `q_1, …, q_d ∈ ℂ` satisfy `|μ| ≤ σ̂(0)` and `|q_k| ≤ σ̂(k)` (so `0 ≤ σ̂(0)` and
`σ̂(k) ≥ 0`), there is `H` analytic on `𝔻` with `|Re H| < 1` and
`H(z) = μ + 2 ∑_{k=1}^d q_k z^k + O(z^{d+1})`. -/
theorem proposition4_4 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h1 : fourierCoeffR σ 0 < 1) {μ : ℝ} {q : ℕ → ℂ} (hμ : ((|μ| : ℝ) : ℂ) ≤ fourierCoeffR σ 0)
    (hq : ∀ k ∈ Finset.Icc 1 d, (‖q k‖ : ℂ) ≤ fourierCoeffR σ k) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, |(H z).re| < 1) ∧ taylorCoeff H 0 = μ ∧
      ∀ k ∈ Finset.Icc 1 d, taylorCoeff H k = 2 * q k := by sorry

/-! ### Corollary 4.7 -/

/-- `|σ̂(k)| ≤ 1 - Re σ̂(0)` for `k ≠ 0` (`σ̂(k) = (2π)⁻¹ ∫ (σ - 1) e^{-ikt}`). -/
theorem norm_fourierCoeffR_le_one_sub_re {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσ : ∀ t, |σ t| ≤ 1) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeffR σ k‖ ≤ 1 - (fourierCoeffR σ 0).re := by
  sorry

/-- Corollary 4.7 in the degenerate case `σ̂(0) = 1` (then `σ̂(k) = 0` for `k ≠ 0`). -/
theorem corollary4_7_of_eq_one {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h1 : fourierCoeffR σ 0 = 1) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖ ≤
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  sorry

/-- Corollary 4.7 in the main case `σ̂(0) < 1` (the paper's proof). -/
theorem corollary4_7_of_lt_one {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖ ≤
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  sorry

/-- **Corollary 4.7** (p. 8): under the hypotheses on `σ` of Proposition 4.4, every real
trigonometric polynomial `T(t) = ξ₀ + 2 Re ∑_{k=1}^d ξ_k e^{ikt}` satisfies
`‖T‖_{L¹} ≥ σ̂(0)|ξ₀| + 2 ∑_{k=1}^d σ̂(k)|ξ_k|`.  (The hypothesis `σ̂(0) < 1` is not needed.) -/
theorem corollary4_7 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ)
    (ξ : ℕ → ℂ) :
    (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖ ≤
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by sorry
```

## 8. NOTEBOOK candidates

* **N08-1 (D)** Lines 391–394 (4.6), 408, 417–421.  *Printed:* `H_*(z) = σ̂(0) + 2∑_{k≥1}
  σ̂(k) z^k`, analytic "since the series converges absolutely".  *Formalization:* `H_*` is the
  Herglotz integral `(2π)⁻¹ ∫ σ(t) (e^{it}+z)/(e^{it}−z) dt` (README §5); the two agree by the
  finite geometric expansion of the kernel with remainder `≤ 2|z|^{d+1}/(1−|z|)`
  (`herglotz_eq_add_remainder`, `norm_herglotz_sub_le`).  *Why:* jets and the Poisson
  representation of `Re H_*` come for free; no infinite series is manipulated.
* **N08-2 (G)** Lines 425–432.  *Printed:* `(P_r ∗ σ)(θ) = ∑_k r^{|k|} e^{ikθ} σ̂(k) =
  Re H_*(re^{iθ})`, with `P_r = ∑ r^{|k|} e^{ikt}` and `(2π)⁻¹ ∫ P_r = 1` used without proof.
  *Correct:* the interchange of `∑` and `∫` is justified by `∑ r^{|k|} < ∞` (uniform
  convergence); in the formalization `Re H_*(z) = (2π)⁻¹ ∫ σ Re K(·, z)` is immediate from the
  integral definition (`re_herglotz_eq_integral`) and the mean `1` of the Poisson kernel is
  Mathlib's Poisson formula with `f ≡ 1` (`integral_re_herglotzKernel`).  Minor.
* **N08-3 (S)** Line 438.  *Printed:* strictness of `|Re H_*| < 1` via "`Re H_* = 1` would imply
  `σ = 1` a.e.".  *Formalization:* the quantitative bound `P_z ≥ (1−|z|)/(1+|z|)` (Mathlib
  `le_re_herglotzRieszKernel`) gives `1 ∓ Re H_*(z) ≥ (1−|z|)/(1+|z|) (1 ∓ σ̂(0)) > 0`
  (`le_one_sub_re_herglotz`, `le_one_add_re_herglotz`); no a.e. argument.
* **N08-4 (S)** Lines 390–405, 445–454.  Lemma 4.5 (1), (2), (4) use only `|σ| ≤ 1` and
  `0 ≤ σ̂(0) < 1`; (3) only `|μ| < 2` (the paper has `|μ| ≤ σ̂(0) < 1`).  Lemma 4.6 does not need
  `σ̂(0) < 1`: `σ̂(0) ≤ ‖σ‖_∞ ≤ 1` already gives `πσ̂(0)/4 ≤ π/4 < π/2`.  (`lemma4_5`, `lemma4_6`.)
* **N08-5 (D; coordinator's C-3)** Lines 458–499.  *Printed:* composition of the Maclaurin series
  `tan u = ∑ t_p u^p` with `πH_*/4`, whose constant term `πσ̂(0)/4` is not `0`; uniform
  convergence on `|z| ≤ r_0` is argued (lines 466–475) and coefficients are extracted "by Cauchy's
  integral formula" (i.e. Weierstrass' theorem on uniform limits).  *Verdict on C-3:* the paper's
  argument is essentially complete (the absolute convergence *is* stated); only the extraction of
  coefficients from a uniformly convergent series of analytic functions is left implicit.
  *Formalization:* jets around the constant terms (expansion of `tan` at `πμ/4` and `πσ̂(0)/4`,
  finitely many terms), majorization `|t_r(x)| ≤ t_r(y)` for `|x| ≤ y < π/2`
  (`exists_hasJet_tan_majorant`).
* **N08-6 (G; coordinator's C-11)** Lines 1197 and 1430.  *Printed:* "`α_k > 0` for `0 ≤ k ≤ m`"
  (resp. for odd `k ≤ n`), not justified.  *Correct:* in the nonnegative expansion of `α_k` the
  linear term contributes `t_1(y) · (π/2) σ̂(k) = (1 + tan² y)(π/2) σ̂(k) > 0` when `σ̂(k) > 0`
  (`y = πσ̂(0)/4`), and `α_0 = tan(πσ̂(0)/4) > 0` when `σ̂(0) > 0` (`lemma4_6_pos`).  Confirmed.
* **N08-7 (T)** Line 504.  *Printed:* "by the hypothesis `|μ| < 1`".  *Correct:* `|μ| < 1` is
  not a hypothesis of Proposition 4.4; it follows from `|μ| ≤ σ̂(0) < 1`.
* **N08-8 (G)** Lines 517–523 (and 1047–1048 in Lemma 7.3).  *Printed:* "`(4/π) arctan b(z) =
  h(z)`".  *Correct:* `arctan(tan w) = w` holds for the principal branch only on the strip
  `|Re w| < π/2`; here `w = πh(z)/4` with `|Re w| → π|μ|/4 < π/4` as `z → 0`, so the identity
  holds on a neighbourhood of `0`, which is all Lemma B.2 needs; also Lemma B.2 needs `arctan`
  analytic at `B(0) = b(0) = tan(πμ/4) ∈ (−1, 1)`.  (`eventuallyEq_arctan_tan_jetPoly`,
  `taylorCoeff_arctan_eq_of_taylorCoeff_eq`.)
* **N08-9 (G/D)** Lines 554–578.  *Printed:* `U_r` is expanded including the infinite tail
  `Re ∑_{k ≥ d+1} δ_k r^k e^{ikt}` and "any term with `Re ∑_{k ≥ d+1} …` vanishes" by
  orthogonality.  *Correct:* this needs termwise integration of the series (uniformly convergent
  since `∑ |δ_k| r^k < ∞` for `r < 1`, not stated).  *Formalization:* the Fourier coefficients of
  `t ↦ H(re^{it})` are computed by Cauchy's integral formula (identifying `cauchyPowerSeries` with
  the Taylor series) and Cauchy's theorem (`circleCoeff_eq_taylorCoeff`, `circleCoeff_neg_eq_zero`),
  and the pairing is computed on `T · H` before taking real parts (`integral_realTrig_mul_circle`).
* **N08-10 (S; coordinator's C-6)** Lines 529–531, 258.  Corollary 4.7 holds without
  `σ̂(0) < 1`.  One-line proof of the degenerate case: for `k ≠ 0`,
  `|σ̂(k)| = |(2π)⁻¹ ∫ (σ − 1) e^{−ikt}| ≤ (2π)⁻¹ ∫ (1 − σ) = 1 − σ̂(0)`, so `σ̂(0) = 1` forces
  `σ̂(k) = 0` and the claim is `|ξ₀| = |T̂(0)| ≤ ‖T‖_{L¹}` (`norm_fourierCoeffR_le_one_sub_re`,
  `corollary4_7_of_eq_one`).  Confirmed; Proposition 5.1 then needs no separate case
  `β_m(R) = 1`.
* **N08-11 (S; coordinator's C-7)** Line 379.  `0 ≤ σ̂(0)` and `σ̂(k) ≥ 0` follow from
  `|μ| ≤ σ̂(0)`, `|q_k| ≤ σ̂(k)`; the pinned `proposition4_4` omits them.  Confirmed.
* **N08-12 (S)** Lines 559–583 and 1053–1068.  The two "pair with `U_r`, let `r ↑ 1`" arguments
  of Corollary 4.7 and Lemma 7.3 are one statement with a bound `M` on `|Re H|`
  (`weighted_sum_le_of_abs_re_le`: `M = 1`, resp. `M = M_ρ`).
* Checked, no issue: `ph(0) = 0` (line 221) is used consistently at lines 543 and 998 (`μ = 0` when
  `ξ₀ = 0`); Lean's `ph 0 = 0 / 0 = 0` agrees.

## 9. Requests

**M01 (owner A).**
1. `norm_fourierCoeffR_le (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) (k : ℤ) :
   ‖fourierCoeffR σ k‖ ≤ 1` in this form (README §5 lists the name); otherwise M08 uses the
   fallback of §3.0.
2. `integral_exp_int_mul` exactly as in README §5 (used in §6.6).
3. Please export `continuous_realTrig (d ξ₀ ξ) : Continuous (realTrig d ξ₀ ξ)` and
   `periodic_realTrig (d ξ₀ ξ) : Function.Periodic (realTrig d ξ₀ ξ) (2 * π)` (used in M08 §5 and
   M12; inline fallback in §3.0).
4. Name coordination: M08 exports `realTrig_eq_sum_exp`, `abs_le_integral_abs_realTrig`,
   `fourierCoeffR_zero_eq_ofReal`, `intervalIntegrable_ofReal_mul_of_abs_le_one`,
   `intervalIntegrable_mul_of_abs_le_one`; please do not reuse these names (or tell the
   coordinator if you already provide the same facts, to deduplicate).
5. M08 does **not** use `integral_realTrig_mul`, so its hypotheses are free.

**M03 (owner B)** (for M12): `opNorm_nonneg (A) : 0 ≤ opNorm A` and `opNorm_toeplitz_smul (d)
(r : ℂ) (c) : opNorm (toeplitz d fun k => r * c k) = ‖r‖ * opNorm (toeplitz d c)`, as in B's
current draft.

**M04 (owner C).**  Forms assumed: `HasJet.const_mul (a : ℂ) : HasJet F d c → HasJet
(fun z => a * F z) d (fun k => a * c k)`; `hasJet_iff_taylorCoeff (hF : AnalyticAt ℂ F 0) :
HasJet F d c ↔ ∀ k ≤ d, taylorCoeff F k = c k`; `HasJet.apply_zero : HasJet F d c → F 0 = c 0`;
`HasJet.congr_coeff` (jets only depend on `c k`, `k ≤ d`); `lemmaB_2` (pinned).

**M05 (owner C).**  `norm_tan_lt_one (hw : |w.re| < π / 4) : ‖Complex.tan w‖ < 1`;
`abs_re_arctan_lt (hz : ‖z‖ < 1) : |(Complex.arctan z).re| < π / 4`;
`differentiableOn_arctan_ball : DifferentiableOn ℂ Complex.arctan (ball 0 1)`;
`arctan_tan_eq {w : ℂ} (hw : |w.re| < π / 2) : Complex.arctan (Complex.tan w) = w`;
`exists_abs_re_arctan_le (hρ : ρ < 1) : ∃ M < π / 4, ∀ z, ‖z‖ ≤ ρ → |(Complex.arctan z).re| ≤ M`
(for M12).  Hint: `Re arctan z = ½ arctan(2 Re z / (1 − |z|²))`, so `M = arctan ρ` works.

**M06 (owner C).**  M08 needs exactly the statement `exists_hasJet_tan_majorant` (§4.1; stated in
`Herglotz/TanJet.lean`).  Either (a) provide it under another name (then M08's proof is a one-line
application), or (b) provide the ingredients in these forms: `hasJet_tan_comp` with the explicit
jet `fun k => PowerSeries.coeff k (∑ r ∈ Finset.range (d + 1), PowerSeries.C (tanCoeff x r : ℂ) *
(PowerSeries.mk c - PowerSeries.C (c 0)) ^ r)` for `HasJet F d c`, `c 0 = ↑x`, `|x| < π / 2`;
majorization of powers of power series (`‖coeff k P‖ ≤ coeff k Q` for `k ≤ d` ⇒ the same for
`P ^ r`, `Q ^ r`); `abs_tanCoeff_le (hxy : |x| ≤ y) (hy : y < π / 2) : |tanCoeff x r| ≤
tanCoeff y r`; `tanCoeff_nonneg (hy0 : 0 ≤ y) (hy : y < π / 2) : 0 ≤ tanCoeff y r`; and
`tanCoeff x 1 = 1 + Real.tan x ^ 2` (or `tanPoly 1 = 1 + X ^ 2`).

**M07 (owner B).**  Only the pinned `theorem4_2`, `proposition4_3`.

**Coordinator.**
1. M08 is split into `WeightedL1/Herglotz/{Basic,TanJet,Circle,BoundedRe}.lean`; the definition
   `herglotz` moved verbatim to `Herglotz/Basic.lean` (same statement, so `check_statements.py`
   accepts it).  `WeightedL1/Herglotz.lean` keeps its original imports and imports the parts.
2. No change to `Defs.lean`.
3. **Tau Ceti** (v4.36.0): nothing needs vendoring.
   * `TauCeti.coeff_cauchyPowerSeries` and `TauCeti.circleIntegral_sub_zpow_sub_one_smul`
     (`TauCeti/Analysis/Complex/PowerSeries/FourierCoeff.lean`) are step 2 of
     `circleCoeff_eq_taylorCoeff` (§5.2); `DiffContOnCl.intervalIntegral_circleMap_zpow_smul_eq_zero`
     (same file) is `circleCoeff_neg_eq_zero` (§5.3).  Their proofs are 10–12 lines using only
     Mathlib and are transcribed in §§5.2–5.3 as the route (the file itself imports
     `TauCeti.Analysis.Fourier.*`, not needed here).
   * `MeasureTheory.Measure.herglotzTransform` / `differentiableOn_herglotzTransform`
     (`TauCeti/Analysis/Complex/Herglotz.lean`): different setting (finite measures on `Circle`;
     our `σ` is a function of `t ∈ [0, 2π]`, not assumed periodic) and imports Prokhorov; only its
     proof pattern is used (§3.10, with Mathlib's `hasDerivAt_circleAverage_herglotzRieszKernel_smul`).
   * `TauCeti.hasSum_herglotzRieszKernel` (`Poisson/Series.lean`): not needed (finite expansion).
   * `AbsMax.lean`: not needed (Mathlib `Complex.eqOn_of_isPreconnected_of_isMaxOn_norm`).
   * Useful Mathlib finds: `Mathlib/Analysis/Complex/Poisson.lean` (`le_re_herglotzRieszKernel`,
     `DiffContOnCl.circleAverage_re_herglotzRieszKernel_smul'`) give the positivity and the mean of
     the Poisson kernel directly.

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Fourier

/-!
# M02. The weights `β_j(R)`

Lemmas A.1–A.3 and B.5 (paper §1 and Appendices A, B; blueprint M02).

## Main declarations

* `lemmaA_1_im`, `lemmaA_1_symm`, `lemmaA_1_norm_le`: the weights are real, symmetric and bounded
  by `1` (Lemma A.1).
* `lemmaA_2`: `‖R‖_{L¹} = ∑_j b_j β_j(R)` (Lemma A.2), from the pairing identity
  `sum_coeff_mul_beta`.
* `lemmaB_5`: the derivative of `ε ↦ |u + εv|` (Lemma B.5).
* `lemmaA_3`: `β_j(R)` is the first variation of the `L¹` norm in the direction `z^j`
  (Lemma A.3), by dominated convergence of the difference quotients `varQuot`.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The integrand of `β_j(R)` -/

/-- The integrand `t ↦ e^{ijt} conj (ph (R(e^{it})))` of `β_j(R)` is measurable. -/
theorem measurable_beta_integrand (R : ℂ[X]) (j : ℕ) :
    Measurable fun t : ℝ => exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I)))) := by
  fun_prop

/-- The integrand of `β_j(R)` is interval integrable (it is measurable and bounded by `1`). -/
theorem intervalIntegrable_beta_integrand (R : ℂ[X]) (j : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I)))))
      volume a b := by
  refine intervalIntegrable_of_norm_le
    (measurable_beta_integrand R j).aestronglyMeasurable (C := 1) (fun t => ?_) a b
  rw [norm_mul, norm_exp_nat_mul, Complex.norm_conj, one_mul]
  exact norm_ph_le_one _

/-- `conj β_j(R) = (2π)⁻¹ ∫₀^{2π} e^{-ijt} ph (R(e^{it})) dt`. -/
theorem conj_beta (R : ℂ[X]) (j : ℕ) :
    conj (beta R j) =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, exp (-(↑j * ↑t * I)) * ph (R.eval (exp (↑t * I))) := by
  unfold beta
  rw [map_mul, ← intervalIntegral.intervalIntegral_conj]
  have h : conj (2 * π : ℂ)⁻¹ = (2 * π : ℂ)⁻¹ := by
    rw [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  rw [h]
  refine congrArg ((2 * π : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun t _ => ?_)
  simp only [map_mul, conj_exp_nat_mul, Complex.conj_conj]

/-! ### Lemma A.1 -/

/-- The reflection `t ↦ 2π - t` turns the integrand of `conj β_j(R)` into that of `β_j(R)` when
`R` has real coefficients. -/
theorem beta_integrand_two_pi_sub {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) (t : ℝ) :
    exp (-(↑j * ↑(2 * π - t) * I)) * ph (R.eval (exp (↑(2 * π - t) * I))) =
      exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I)))) := by
  have e1 : exp (↑(2 * π - t) * I) = conj (exp (↑t * I)) := by
    rw [conj_exp_ofReal_mul_I]
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg]
  have e2 : exp (-(↑j * ↑(2 * π - t) * I)) = exp (↑j * ↑t * I) := by
    have h : -(↑j * ↑(2 * π - t) * I) = ↑j * ↑t * I + ((-(j : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e1, e2, eval_conj_of_im_coeff hR, ph_conj]

/-- `conj β_j(R) = β_j(R)` when `R` has real coefficients. -/
theorem conj_beta_eq_self {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) :
    conj (beta R j) = beta R j := by
  rw [conj_beta, ← integral_comp_two_pi_sub]
  unfold beta
  refine congrArg ((2 * π : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun t _ => ?_)
  exact beta_integrand_two_pi_sub hR j t

/-- **Lemma A.1 (1)** (p. 24): the weights of a polynomial with real coefficients are real. -/
theorem lemmaA_1_im {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) :
    (beta R j).im = 0 := Complex.conj_eq_iff_im.mp (conj_beta_eq_self hR j)

/-- The weights of a polynomial with real coefficients, as real numbers. -/
theorem beta_eq_ofReal_re {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) :
    beta R j = ((beta R j).re : ℂ) := by
  exact Complex.ext (by simp) (by simp [lemmaA_1_im hR j])

/-- For a conjugate reciprocal `R`, `conj (ph (R(e^{it}))) = e^{-int} ph (R(e^{it}))`. -/
theorem conj_ph_eval_circle_of_conjRecip_eq {n : ℕ} {R : ℂ[X]} (hc : conjRecip n R = R)
    (t : ℝ) :
    conj (ph (R.eval (exp (↑t * I)))) = exp (-(↑n * ↑t * I)) * ph (R.eval (exp (↑t * I))) := by
  have h1 := conjRecip_eval_circle (natDegree_le_of_conjRecip_eq hc) t
  rw [hc] at h1
  have h2 : conj (R.eval (exp (↑t * I))) =
      exp (-(↑n * ↑t * I)) * R.eval (exp (↑t * I)) := by
    conv_rhs => rw [h1]
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have h3 : ‖exp (-(↑n * ↑t * I))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [← ph_conj, h2, ph_mul_of_norm_eq_one h3]

/-- For a conjugate reciprocal `R`, `β_{n-j}(R) = conj β_j(R)`. -/
theorem beta_tsub_eq_conj {n : ℕ} {R : ℂ[X]} (hc : conjRecip n R = R) {j : ℕ} (hj : j ≤ n) :
    beta R (n - j) = conj (beta R j) := by
  rw [conj_beta]; unfold beta
  refine congrArg ((2 * π : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun t _ => ?_)
  rw [conj_ph_eval_circle_of_conjRecip_eq hc, Nat.cast_sub hj, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- **Lemma A.1 (2)** (p. 24): symmetry `β_{n-j}(R) = β_j(R)` for a palindromic polynomial of
degree at most `n` with real coefficients. -/
theorem lemmaA_1_symm {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {j : ℕ}
    (hj : j ≤ n) :
    beta R (n - j) = beta R j := by
  exact (beta_tsub_eq_conj (conjRecip_eq_self hdeg hR hsymm) hj).trans (conj_beta_eq_self hR j)

/-- **Lemma A.1 (3)** (p. 24): `|β_j(R)| ≤ 1`, so that `β_j(R) ∈ [-1, 1]` by Lemma A.1 (1). -/
theorem lemmaA_1_norm_le (R : ℂ[X]) (j : ℕ) : ‖beta R j‖ ≤ 1 := by
  unfold beta
  have hb : ‖∫ t in (0 : ℝ)..2 * π, exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))‖ ≤
      1 * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => ?_)
    rw [norm_mul, norm_exp_nat_mul, Complex.norm_conj, one_mul]
    exact norm_ph_le_one _
  have h2 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg pi_pos.le]
  rw [norm_mul, h2]
  rw [sub_zero, abs_of_pos two_pi_pos, one_mul] at hb
  calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * (2 * π) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr two_pi_pos.le)
    _ = 1 := inv_mul_cancel₀ two_pi_pos.ne'

/-- `|Re β_j(R)| ≤ 1`. -/
theorem abs_re_beta_le_one (R : ℂ[X]) (j : ℕ) : |(beta R j).re| ≤ 1 := by
  exact (Complex.abs_re_le_norm _).trans (lemmaA_1_norm_le R j)

/-- The weights of a reference polynomial are real. -/
theorem IsRefPoly.im_beta {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) (j : ℕ) :
    (beta R j).im = 0 := by
  exact lemmaA_1_im hR.im_coeff j

/-- The weights of a reference polynomial are symmetric: `β_{n-j}(R) = β_j(R)`. -/
theorem IsRefPoly.beta_symm {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) {j : ℕ} (hj : j ≤ n) :
    beta R (n - j) = beta R j := by
  exact lemmaA_1_symm hR.natDegree_le hR.im_coeff hR.coeff_symm hj

/-! ### Lemma A.2 -/

/-- The pairing identity: for `p` of degree at most `n`,
`∑_{j=0}^n a_j β_j(R) = (2π)⁻¹ ∫₀^{2π} p(e^{it}) conj (ph (R(e^{it}))) dt`. -/
theorem sum_coeff_mul_beta {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (R : ℂ[X]) :
    ∑ j ∈ Finset.range (n + 1), p.coeff j * beta R j =
      (2 * π : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..2 * π, p.eval (exp (↑t * I)) * conj (ph (R.eval (exp (↑t * I)))) := by
  unfold beta
  have h1 : ∀ j : ℕ, p.coeff j * ((2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))) = (2 * π : ℂ)⁻¹ *
      ∫ t in (0 : ℝ)..2 * π,
        p.coeff j * (exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))) :=
    fun j => by rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [h1, ← Finset.mul_sum]
  refine congrArg ((2 * π : ℂ)⁻¹ * ·) ?_
  rw [← intervalIntegral.integral_finsetSum (f := fun (j : ℕ) (t : ℝ) => p.coeff j *
    (exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I)))))) fun j _ =>
    (intervalIntegrable_beta_integrand R j 0 (2 * π)).const_mul (p.coeff j)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [eval_circle hp t, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Lemma A.2** (p. 24): `‖R‖_{L¹} = ∑_{j=0}^n b_j β_j(R)`. -/
theorem lemmaA_2 {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n) :
    (l1Norm R : ℂ) = ∑ j ∈ Finset.range (n + 1), R.coeff j * beta R j := by
  rw [sum_coeff_mul_beta hdeg R, ofReal_l1Norm]
  simp_rw [mul_conj_ph]

/-! ### Lemma B.5 -/

/-- **Lemma B.5** (p. 27): for `u + εv ≠ 0`,
`d/dε |u + εv| = (Re(v conj u) + ε|v|²) / |u + εv|`. -/
theorem lemmaB_5 {u v : ℂ} {ε : ℝ} (h : u + ε * v ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖u + s * v‖) (((v * conj u).re + ε * ‖v‖ ^ 2) / ‖u + ε * v‖) ε := by
  have hf : HasDerivAt (fun s : ℝ => u + (s : ℂ) * v) v ε := by
    simpa using ((hasDerivAt_id ε).ofReal_comp.mul_const v).const_add u
  have h2 := hf.norm_sq
  have h3 := h2.sqrt (by simpa using h)
  have hfun : (fun s : ℝ => √(‖u + (s : ℂ) * v‖ ^ 2)) = fun s : ℝ => ‖u + s * v‖ := by
    funext s; exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun] at h3
  convert h3 using 1
  rw [Real.sqrt_sq (norm_nonneg _), Complex.inner]
  have : (v * conj (u + ↑ε * v)).re = (v * conj u).re + ε * ‖v‖ ^ 2 := by
    simp only [map_add, map_mul, Complex.conj_ofReal, mul_add]
    rw [Complex.add_re]
    congr 1
    rw [show v * (↑ε * conj v) = ↑ε * (v * conj v) by ring, Complex.mul_conj']
    norm_cast
  rw [this]; field_simp

/-! ### Lemma A.3 -/

/-- The difference quotient `(|R(e^{it}) + ε e^{ijt}| - |R(e^{it})|) / ε` of Lemma A.3
(equal to `0` at `ε = 0`). -/
def varQuot (R : ℂ[X]) (j : ℕ) (ε t : ℝ) : ℝ :=
  ε⁻¹ * (‖R.eval (exp (↑t * I)) + (ε : ℂ) * exp (↑j * ↑t * I)‖ - ‖R.eval (exp (↑t * I))‖)

/-- `(R + ε z^j)(e^{it}) = R(e^{it}) + ε e^{ijt}`. -/
theorem eval_circle_add_C_mul_X_pow (R : ℂ[X]) (j : ℕ) (ε : ℂ) (t : ℝ) :
    (R + C ε * X ^ j).eval (exp ((t : ℂ) * I)) = R.eval (exp (↑t * I)) + ε * exp (↑j * ↑t * I) := by
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [← Complex.exp_nat_mul, mul_assoc]

/-- The slope of `ε ↦ ‖R + ε z^j‖_{L¹}` at `0` is the mean of the difference quotients. -/
theorem slope_l1Norm_eq (R : ℂ[X]) (j : ℕ) (ε : ℝ) :
    slope (fun ε : ℝ => l1Norm (R + C (ε : ℂ) * X ^ j)) 0 ε =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, varQuot R j ε t := by
  rw [slope_def_field]
  simp only [Complex.ofReal_zero, map_zero, zero_mul, add_zero, sub_zero]
  unfold l1Norm varQuot
  simp_rw [eval_circle_add_C_mul_X_pow R j (_ : ℂ)]
  rw [← mul_sub, ← intervalIntegral.integral_sub (by
      apply Continuous.intervalIntegrable; fun_prop) (intervalIntegrable_norm_eval_circle R _ _),
    div_eq_inv_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1; funext t; ring

/-- The difference quotient `t ↦ varQuot R j ε t` is continuous. -/
theorem continuous_varQuot (R : ℂ[X]) (j : ℕ) (ε : ℝ) : Continuous (varQuot R j ε) := by
  unfold varQuot; fun_prop

/-- The difference quotients are bounded by `1` (reverse triangle inequality). -/
theorem abs_varQuot_le_one (R : ℂ[X]) (j : ℕ) (ε t : ℝ) : |varQuot R j ε t| ≤ 1 := by
  by_cases hε : ε = 0
  · simp [varQuot, hε]
  unfold varQuot
  have h1 : |‖R.eval (exp (↑t * I)) + (ε : ℂ) * exp (↑j * ↑t * I)‖ -
      ‖R.eval (exp (↑t * I))‖| ≤ |ε| := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_nat_mul,
      mul_one]
  rw [abs_mul, abs_inv]
  calc |ε|⁻¹ * _ ≤ |ε|⁻¹ * |ε| := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg _))
    _ = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hε)

/-- Pointwise limit of the difference quotients where `R(e^{it}) ≠ 0` (Lemma B.5 at `ε = 0`). -/
theorem tendsto_varQuot {R : ℂ[X]} {j : ℕ} {t : ℝ} (ht : R.eval (exp (↑t * I)) ≠ 0) :
    Tendsto (fun ε => varQuot R j ε t) (𝓝[≠] 0)
      (𝓝 ((exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))).re)) := by
  have h := lemmaB_5 (u := R.eval (exp (↑t * I))) (v := exp (↑j * ↑t * I)) (ε := 0)
    (by simpa using ht)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_mul] at h
  rw [re_mul_conj_ph]
  have h' := hasDerivAt_iff_tendsto_slope.mp h
  refine h'.congr fun ε => ?_
  rw [slope_def_field, varQuot, div_eq_inv_mul]
  simp

/-- The mean of the real part of the integrand of `β_j(R)` is `Re β_j(R)`. -/
theorem integral_re_beta_integrand (R : ℂ[X]) (j : ℕ) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))).re =
      (beta R j).re := by
  have h := intervalIntegral.intervalIntegral_re
    (intervalIntegrable_beta_integrand R j 0 (2 * π))
  simp only [RCLike.re_to_complex] at h
  rw [h]
  unfold beta
  have : (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

/-- **Lemma A.3** (p. 24): `β_j(R)` is the first variation of the `L¹` norm in the direction
`z^j`: `d/dε ‖R + ε z^j‖_{L¹} = β_j(R)` at `ε = 0` (the real part, `β_j(R)` being real when `R`
has real coefficients). -/
theorem lemmaA_3 {R : ℂ[X]} (hR : R ≠ 0) (j : ℕ) :
    HasDerivAt (fun ε : ℝ => l1Norm (R + C (ε : ℂ) * X ^ j)) (beta R j).re 0 := by
  rw [hasDerivAt_iff_tendsto_slope, funext (slope_l1Norm_eq R j), ← integral_re_beta_integrand]
  refine Tendsto.const_mul _ ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun ε => (continuous_varQuot R j ε).aestronglyMeasurable)
    (Eventually.of_forall fun ε => ae_of_all _ fun t _ => ?_) intervalIntegrable_const ?_
  · rw [Real.norm_eq_abs]; exact abs_varQuot_le_one R j ε t
  · filter_upwards [ae_eval_circle_ne_zero hR] with t ht _ using tendsto_varQuot ht

end WL1

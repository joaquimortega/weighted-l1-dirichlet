/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Fourier

/-!
# M02. The weights `β_j(R)`

Lemmas 2.1–2.3 and B.6 (paper §2 and Appendix A; blueprint M02).

## Main declarations

* `lemma2_1_im`, `lemma2_1_symm`, `lemma2_1_norm_le`: the weights are real, symmetric and bounded
  by `1` (Lemma 2.1).
* `lemma2_2`: `‖R‖_{L¹} = ∑_j b_j β_j(R)` (Lemma 2.2), from the pairing identity
  `sum_coeff_mul_beta`.
* `lemmaB_6`: the derivative of `ε ↦ |u + εv|` (Lemma B.6).
* `lemma2_3`: `β_j(R)` is the first variation of the `L¹` norm in the direction `z^j`
  (Lemma 2.3), by dominated convergence of the difference quotients `varQuot`.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The integrand of `β_j(R)` -/

/-- The integrand `t ↦ e^{ijt} conj (ph (R(e^{it})))` of `β_j(R)` is measurable. -/
theorem measurable_beta_integrand (R : ℂ[X]) (j : ℕ) :
    Measurable fun t : ℝ => exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I)))) := by
  sorry

/-- The integrand of `β_j(R)` is interval integrable (it is measurable and bounded by `1`). -/
theorem intervalIntegrable_beta_integrand (R : ℂ[X]) (j : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I)))))
      volume a b := by
  sorry

/-- `conj β_j(R) = (2π)⁻¹ ∫₀^{2π} e^{-ijt} ph (R(e^{it})) dt`. -/
theorem conj_beta (R : ℂ[X]) (j : ℕ) :
    conj (beta R j) =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, exp (-(↑j * ↑t * I)) * ph (R.eval (exp (↑t * I))) := by
  sorry

/-! ### Lemma 2.1 -/

/-- The reflection `t ↦ 2π - t` turns the integrand of `conj β_j(R)` into that of `β_j(R)` when
`R` has real coefficients. -/
theorem beta_integrand_two_pi_sub {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) (t : ℝ) :
    exp (-(↑j * ↑(2 * π - t) * I)) * ph (R.eval (exp (↑(2 * π - t) * I))) =
      exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I)))) := by
  sorry

/-- `conj β_j(R) = β_j(R)` when `R` has real coefficients. -/
theorem conj_beta_eq_self {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) :
    conj (beta R j) = beta R j := by
  sorry

/-- **Lemma 2.1 (1)** (p. 3): the weights of a polynomial with real coefficients are real. -/
theorem lemma2_1_im {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) :
    (beta R j).im = 0 := by sorry

/-- The weights of a polynomial with real coefficients, as real numbers. -/
theorem beta_eq_ofReal_re {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) :
    beta R j = ((beta R j).re : ℂ) := by
  sorry

/-- For a conjugate reciprocal `R`, `conj (ph (R(e^{it}))) = e^{-int} ph (R(e^{it}))`. -/
theorem conj_ph_eval_circle_of_conjRecip_eq {n : ℕ} {R : ℂ[X]} (hc : conjRecip n R = R)
    (t : ℝ) :
    conj (ph (R.eval (exp (↑t * I)))) = exp (-(↑n * ↑t * I)) * ph (R.eval (exp (↑t * I))) := by
  sorry

/-- For a conjugate reciprocal `R`, `β_{n-j}(R) = conj β_j(R)`. -/
theorem beta_tsub_eq_conj {n : ℕ} {R : ℂ[X]} (hc : conjRecip n R = R) {j : ℕ} (hj : j ≤ n) :
    beta R (n - j) = conj (beta R j) := by
  sorry

/-- **Lemma 2.1 (2)** (p. 3): symmetry `β_{n-j}(R) = β_j(R)` for a palindromic polynomial of
degree at most `n` with real coefficients. -/
theorem lemma2_1_symm {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {j : ℕ}
    (hj : j ≤ n) :
    beta R (n - j) = beta R j := by sorry

/-- **Lemma 2.1 (3)** (p. 3): `|β_j(R)| ≤ 1`, so that `β_j(R) ∈ [-1, 1]` by Lemma 2.1 (1). -/
theorem lemma2_1_norm_le (R : ℂ[X]) (j : ℕ) : ‖beta R j‖ ≤ 1 := by sorry

/-- `|Re β_j(R)| ≤ 1`. -/
theorem abs_re_beta_le_one (R : ℂ[X]) (j : ℕ) : |(beta R j).re| ≤ 1 := by
  sorry

/-- The weights of a reference polynomial are real. -/
theorem IsRefPoly.im_beta {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) (j : ℕ) :
    (beta R j).im = 0 := by
  sorry

/-- The weights of a reference polynomial are symmetric: `β_{n-j}(R) = β_j(R)`. -/
theorem IsRefPoly.beta_symm {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) {j : ℕ} (hj : j ≤ n) :
    beta R (n - j) = beta R j := by
  sorry

/-! ### Lemma 2.2 -/

/-- The pairing identity: for `p` of degree at most `n`,
`∑_{j=0}^n a_j β_j(R) = (2π)⁻¹ ∫₀^{2π} p(e^{it}) conj (ph (R(e^{it}))) dt`. -/
theorem sum_coeff_mul_beta {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (R : ℂ[X]) :
    ∑ j ∈ Finset.range (n + 1), p.coeff j * beta R j =
      (2 * π : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..2 * π, p.eval (exp (↑t * I)) * conj (ph (R.eval (exp (↑t * I)))) := by
  sorry

/-- **Lemma 2.2** (p. 3): `‖R‖_{L¹} = ∑_{j=0}^n b_j β_j(R)`. -/
theorem lemma2_2 {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n) :
    (l1Norm R : ℂ) = ∑ j ∈ Finset.range (n + 1), R.coeff j * beta R j := by sorry

/-! ### Lemma B.6 -/

/-- **Lemma B.6** (p. 29): for `u + εv ≠ 0`,
`d/dε |u + εv| = (Re(v conj u) + ε|v|²) / |u + εv|`. -/
theorem lemmaB_6 {u v : ℂ} {ε : ℝ} (h : u + ε * v ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖u + s * v‖) (((v * conj u).re + ε * ‖v‖ ^ 2) / ‖u + ε * v‖) ε := by
  sorry

/-! ### Lemma 2.3 -/

/-- The difference quotient `(|R(e^{it}) + ε e^{ijt}| - |R(e^{it})|) / ε` of Lemma 2.3
(equal to `0` at `ε = 0`). -/
def varQuot (R : ℂ[X]) (j : ℕ) (ε t : ℝ) : ℝ :=
  ε⁻¹ * (‖R.eval (exp (↑t * I)) + (ε : ℂ) * exp (↑j * ↑t * I)‖ - ‖R.eval (exp (↑t * I))‖)

/-- `(R + ε z^j)(e^{it}) = R(e^{it}) + ε e^{ijt}`. -/
theorem eval_circle_add_C_mul_X_pow (R : ℂ[X]) (j : ℕ) (ε : ℂ) (t : ℝ) :
    (R + C ε * X ^ j).eval (exp ((t : ℂ) * I)) = R.eval (exp (↑t * I)) + ε * exp (↑j * ↑t * I) := by
  sorry

/-- The slope of `ε ↦ ‖R + ε z^j‖_{L¹}` at `0` is the mean of the difference quotients. -/
theorem slope_l1Norm_eq (R : ℂ[X]) (j : ℕ) (ε : ℝ) :
    slope (fun ε : ℝ => l1Norm (R + C (ε : ℂ) * X ^ j)) 0 ε =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, varQuot R j ε t := by
  sorry

/-- The difference quotient `t ↦ varQuot R j ε t` is continuous. -/
theorem continuous_varQuot (R : ℂ[X]) (j : ℕ) (ε : ℝ) : Continuous (varQuot R j ε) := by
  sorry

/-- The difference quotients are bounded by `1` (reverse triangle inequality). -/
theorem abs_varQuot_le_one (R : ℂ[X]) (j : ℕ) (ε t : ℝ) : |varQuot R j ε t| ≤ 1 := by
  sorry

/-- Pointwise limit of the difference quotients where `R(e^{it}) ≠ 0` (Lemma B.6 at `ε = 0`). -/
theorem tendsto_varQuot {R : ℂ[X]} {j : ℕ} {t : ℝ} (ht : R.eval (exp (↑t * I)) ≠ 0) :
    Tendsto (fun ε => varQuot R j ε t) (𝓝[≠] 0)
      (𝓝 ((exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))).re)) := by
  sorry

/-- The mean of the real part of the integrand of `β_j(R)` is `Re β_j(R)`. -/
theorem integral_re_beta_integrand (R : ℂ[X]) (j : ℕ) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))).re =
      (beta R j).re := by
  sorry

/-- **Lemma 2.3** (p. 3): `β_j(R)` is the first variation of the `L¹` norm in the direction
`z^j`: `d/dε ‖R + ε z^j‖_{L¹} = β_j(R)` at `ε = 0` (the real part, `β_j(R)` being real when `R`
has real coefficients). -/
theorem lemma2_3 {R : ℂ[X]} (hR : R ≠ 0) (j : ℕ) :
    HasDerivAt (fun ε : ℝ => l1Norm (R + C (ε : ℂ) * X ^ j)) (beta R j).re 0 := by sorry

end WL1

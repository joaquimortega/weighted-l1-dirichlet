/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Fourier

/-!
# M08, part 3. Analytic functions on circles and the computation (4.17)

Fourier coefficients of `t ↦ H(r e^{it})` for `H` analytic on `𝔻` and `0 < r < 1`, the pairing
of a real trigonometric polynomial `T` with `Re H(r e^{it})` (the computation (4.17) of the
paper), and the passage `r → 1` with the phase choice `μ = σ̂(0) ph(ξ₀)`, `q_k = σ̂(k) ph(ξ_k)`
(blueprint `M08_Herglotz.md`, §4).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace WL1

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

end WL1

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Herglotz.TanJet
public import WeightedL1.Herglotz.Circle
public import WeightedL1.CaratheodoryFejer

/-!
# M08, part 4. Proposition 4.4 and Corollary 4.7

From `B ∈ 𝒮` with the Taylor coefficients of `b = tan(π/4 · h)` to `H = (4/π) arctan B` with
`|Re H| < 1` and the jet of `h` (Proposition 4.4), and the lower bound for real trigonometric
polynomials (Corollary 4.7), including the degenerate case `σ̂(0) = 1`
(blueprint `M08_Herglotz.md`, §5).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace WL1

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

end WL1

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Fourier
public import WeightedL1.Jets
public import WeightedL1.Strip

/-!
# M08, part 1. The Herglotz integral `H_*` and Lemma 4.5

The Herglotz integral `herglotz σ` of a bounded measurable real function `σ` (paper (4.6), where it
is written as the power series `σ̂(0) + 2 ∑_{k ≥ 1} σ̂(k) z^k`): its finite expansion with an
explicit remainder, its jet at `0`, its analyticity on `𝔻`, the bound `|Re H_*| < 1`, the Schur
class property of `tan(π/4 · H_*)` and Lemma 4.5 (blueprint `M08_Herglotz.md`, §§1–2).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace WL1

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

end WL1

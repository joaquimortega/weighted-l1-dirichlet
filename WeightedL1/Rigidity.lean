/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Herglotz

/-!
# M12. Rigidity of the interpolation

Lemma 7.3 (equality in Corollary 4.7 forces `‖T_d(η)‖ = 1`) and Lemma B.5 (equality in
`∫ T g ≤ ‖T‖_{L¹}` forces `T g = |T|` a.e. and `T = 0` at the jumps of `g`)
(blueprint `M12_Rigidity.md`).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### Lemma 7.3 -/

/-- A continuous `2π`-periodic function that is not identically zero has
`∫₀^{2π} |T| > 0`. -/
theorem integral_abs_pos_of_periodic {T : ℝ → ℝ} (hT : Continuous T)
    (hTp : Function.Periodic T (2 * π)) (h : ∃ t, T t ≠ 0) :
    0 < ∫ t in (0 : ℝ)..2 * π, |T t| := by
  sorry

/-- First step of Lemma 7.3 (lines 1018–1019): `‖T_d(η)‖ ≤ 1` for the Taylor coefficients `η`
of `b = tan(π/4 · (μ + 2 ∑_{k=1}^d q_k z^k))` (Lemmas 4.5, 4.6, Proposition 4.3, Theorem 4.2). -/
theorem opNorm_toeplitz_tan_le_one {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {d : ℕ} (h1 : fourierCoeffR σ 0 < 1) {μ : ℝ} {q : ℕ → ℂ}
    (hμ : ((|μ| : ℝ) : ℂ) ≤ fourierCoeffR σ 0)
    (hq : ∀ k ∈ Finset.Icc 1 d, (‖q k‖ : ℂ) ≤ fourierCoeffR σ k) :
    opNorm (toeplitz d (taylorCoeff
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))))) ≤ 1 := by
  sorry

/-- Scaled Carathéodory–Fejér (lines 1025–1036): if `‖T_d(c)‖ ≤ ρ`, `ρ > 0`, there is `B`
analytic on `𝔻` with `|B| ≤ ρ` and Taylor coefficients `c_0, …, c_d` (`B = ρ F`, `F ∈ 𝒮` with
coefficients `c/ρ`). -/
theorem exists_bounded_of_opNorm_le {d : ℕ} {c : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : opNorm (toeplitz d c) ≤ ρ) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ ≤ ρ) ∧
      ∀ k ≤ d, taylorCoeff B k = c k := by
  sorry

/-- The strict version of Proposition 4.4 (lines 1021–1050): if `‖T_d(η)‖ < 1`, there is `H`
analytic on `𝔻` with `|Re H| ≤ M < 1` and Taylor coefficients `μ, 2q_1, …, 2q_d`. -/
theorem exists_re_le_of_opNorm_lt_one {μ : ℝ} (hμ : |μ| < 1) (q : ℕ → ℂ) {d : ℕ}
    (hlt : opNorm (toeplitz d (taylorCoeff
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))))) < 1) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
      (∃ M < 1, ∀ z ∈ ball (0 : ℂ) 1, |(H z).re| ≤ M) ∧
      taylorCoeff H 0 = μ ∧ ∀ k ∈ Finset.Icc 1 d, taylorCoeff H k = 2 * q k := by
  sorry

/-- **Lemma 7.3** (p. 15): if `T = ξ₀ + 2 Re ∑_{k=1}^d ξ_k e^{ikt}` is nonzero and attains
equality in Corollary 4.7, then `‖T_d(η)‖ = 1`, where `η_k` are the Taylor coefficients of
`b(z) = tan((π/4)(μ + 2 ∑_{k=1}^d q_k z^k))`, `μ = σ̂(0) ph(ξ₀)`, `q_k = σ̂(k) ph(ξ_k)`. -/
theorem lemma7_3 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ) (ξ : ℕ → ℂ)
    (hT : ∃ t, realTrig d ξ₀ ξ t ≠ 0)
    (heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| =
      (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖) :
    opNorm (toeplitz d (taylorCoeff (fun z => Complex.tan (↑π / 4 *
      (fourierCoeffR σ 0 * ph ξ₀ +
        2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * ph (ξ k) * z ^ k))))) = 1 := by sorry

/-! ### Lemma B.5 -/

/-- A property that is `c`-periodic and holds a.e. on `(0, c]` holds a.e. on `ℝ`. -/
theorem ae_of_ae_restrict_Ioc_of_periodic {P : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (hP : Function.Periodic P c) (h : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 c)), P t) :
    ∀ᵐ t, P t := by
  sorry

/-- Two continuous functions that agree a.e. on `(a, b)` agree on `[a, b]`. -/
theorem eqOn_Icc_of_ae_restrict_Ioo {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a < b) (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), f t = g t) :
    ∀ t ∈ Set.Icc a b, f t = g t := by
  sorry

/-- First half of Lemma B.5 on `(0, 2π]`: `∫ T g = ∫ |T|` and `|g| ≤ 1` force `T g = |T|` a.e. -/
theorem ae_restrict_mul_eq_abs_of_integral_eq {T g : ℝ → ℝ} (hT : Continuous T)
    (hg : Measurable g) (hg1 : ∀ t, |g t| ≤ 1)
    (hTg : ∫ t in (0 : ℝ)..2 * π, T t * g t = ∫ t in (0 : ℝ)..2 * π, |T t|) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (2 * π))), T t * g t = |T t| := by
  sorry

/-- Second half of Lemma B.5: if `T g = |T|` a.e. and `g` jumps between `±1` at `t₀`, then
`T(t₀) = 0`. -/
theorem eq_zero_of_ae_mul_eq_abs {T g : ℝ → ℝ} (hT : Continuous T)
    (hTg : ∀ᵐ t, T t * g t = |T t|) {t₀ δ : ℝ} (hδ : 0 < δ)
    (hjump : ((∀ᵐ t ∂(volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = 1) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = -1)) ∨
      ((∀ᵐ t ∂(volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = -1) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = 1))) :
    T t₀ = 0 := by
  sorry

/-- **Lemma B.5** (p. 28): let `T` be continuous, `g` measurable, both real and `2π`-periodic,
`|g| ≤ 1`, with `(2π)⁻¹ ∫₀^{2π} T g = ‖T‖_{L¹}`.  Then `T g = |T|` a.e., and `T(t₀) = 0` at
every point `t₀` where `g` jumps from `1` to `-1` or from `-1` to `1`. -/
theorem lemmaB_5 {T g : ℝ → ℝ} (hT : Continuous T) (hTp : Function.Periodic T (2 * π))
    (hg : Measurable g) (hgp : Function.Periodic g (2 * π)) (hg1 : ∀ t, |g t| ≤ 1)
    (hTg : ∫ t in (0 : ℝ)..2 * π, T t * g t = ∫ t in (0 : ℝ)..2 * π, |T t|) :
    (∀ᵐ t, T t * g t = |T t|) ∧
      ∀ t₀ δ : ℝ, 0 < δ →
        ((∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = 1) ∧
            (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = -1) ∨
          (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = -1) ∧
            (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = 1)) →
        T t₀ = 0 := by sorry

end WL1

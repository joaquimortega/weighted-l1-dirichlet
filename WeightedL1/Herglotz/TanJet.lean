/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Herglotz.Basic
public import WeightedL1.TanSeries

/-!
# M08, part 2. Jets of `tan(π/4 · H_*)` and Lemma 4.6

The coefficientwise majorization of the jets of `b = tan(π/4 · h)` by those of
`G = tan(π/4 · H_*)` (Lemma 4.6), positivity of the coefficients of `G`, and the fact that
truncating `H_*` at degree `d` does not change the first `d + 1` coefficients of `G`
(blueprint `M08_Herglotz.md`, §3).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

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

end WL1

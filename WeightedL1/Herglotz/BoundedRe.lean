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
(blueprint `M08_Herglotz.md`, §6).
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
  set h : ℂ → ℂ := fun z => ↑μ + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j with hh
  have hw : Continuous fun z : ℂ => ↑π / 4 * h z := by simp only [hh]; fun_prop
  have h0 : h 0 = ↑μ := by
    simp only [hh]
    rw [Finset.sum_eq_zero fun j hj => by
      rw [zero_pow (by have := (Finset.mem_Icc.1 hj).1; omega), mul_zero]]
    simp
  have hU : {z : ℂ | |(↑π / 4 * h z).re| < π / 2} ∈ 𝓝 (0 : ℂ) := by
    refine (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp hw))
      continuous_const).mem_nhds ?_
    change |(↑π / 4 * h 0).re| < π / 2
    rw [h0, re_pi_div_four_mul, Complex.ofReal_re, abs_mul]
    rw [abs_of_pos (by positivity : (0 : ℝ) < π / 4)]
    nlinarith [Real.pi_pos]
  filter_upwards [hU] with z hz
  have hz' : |(↑π / 4 * h z).re| < π / 2 := hz
  rw [arctan_tan_eq hz']
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-- The value at `0` of a function with the Taylor coefficients of `b` has norm `< 1`. -/
private theorem norm_apply_zero_lt_one_of_taylorCoeff_eq {μ : ℝ} (hμ : |μ| < 1) (q : ℕ → ℂ)
    {d : ℕ} {B : ℂ → ℂ}
    (hBk : ∀ k ≤ d, taylorCoeff B k =
      taylorCoeff
        (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j))) k) :
    ‖B 0‖ < 1 := by
  have h := hBk 0 (Nat.zero_le _)
  rw [taylorCoeff_zero, taylorCoeff_zero] at h
  rw [h]
  have hs : ∑ j ∈ Finset.Icc 1 d, q j * (0 : ℂ) ^ j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [zero_pow (by have := (Finset.mem_Icc.1 hj).1; omega), mul_zero]
  simp only [hs, mul_zero, add_zero]
  refine norm_tan_lt_one ?_
  rw [re_pi_div_four_mul, Complex.ofReal_re, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 4)]
  nlinarith [Real.pi_pos]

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
  have hb := analyticAt_tan_jetPoly (by linarith [abs_nonneg μ]) q d
  have h3 := norm_apply_zero_lt_one_of_taylorCoeff_eq hμ q hBk
  have hψ : AnalyticAt ℂ (fun w => 4 / (π : ℂ) * Complex.arctan w) (B 0) :=
    analyticAt_const.mul (analyticAt_arctan h3)
  have h5 := lemmaB_2 hB hb hBk hψ
  have h6 := eventuallyEq_arctan_tan_jetPoly (by linarith [abs_nonneg μ]) q d
  have key : ∀ k ≤ d, taylorCoeff (fun z => 4 / ↑π * Complex.arctan (B z)) k =
      taylorCoeff (fun z => ↑μ + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j) k := fun k hk => by
    rw [show (fun z => 4 / ↑π * Complex.arctan (B z)) =
      (fun w => 4 / (π : ℂ) * Complex.arctan w) ∘ B from rfl, h5 k hk, Function.comp_def,
      taylorCoeff_congr h6]
  refine ⟨?_, fun k hk => ?_⟩
  · rw [key 0 (Nat.zero_le _), taylorCoeff_jetPoly _ _ _ (Nat.zero_le _)]
    simp
  · have hk' := Finset.mem_Icc.1 hk
    have hk0 : k ≠ 0 := by omega
    rw [key k hk'.2, taylorCoeff_jetPoly _ _ _ hk'.2]
    simp [hk0]

/-- Maximum modulus: a Schur function with `|B(0)| < 1` satisfies `|B| < 1` on `𝔻`. -/
theorem norm_lt_one_of_schurClass {B : ℂ → ℂ} (hB : SchurClass B) (h0 : ‖B 0‖ < 1) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ < 1 := by
  intro z hz
  by_contra hcon
  have h1 : ‖B z‖ = 1 := le_antisymm (hB.2 z hz) (not_lt.1 hcon)
  have hmax : IsMaxOn (norm ∘ B) (ball (0 : ℂ) 1) z := by
    rw [isMaxOn_iff]
    intro x hx
    simpa [h1] using hB.2 x hx
  have := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball hB.1 hz hmax (Metric.mem_ball_self one_pos)
  simp only [Function.const_apply] at this
  rw [this] at h0
  exact absurd h1 (ne_of_lt h0)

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
      ∀ k ∈ Finset.Icc 1 d, taylorCoeff H k = 2 * q k := by
  have h0 : 0 ≤ fourierCoeffR σ 0 := le_trans (Complex.zero_le_real.2 (abs_nonneg μ)) hμ
  have hG := schurClass_tan_herglotz hσm hσ h0 h1
  have hc : ∀ k ≤ d, (‖taylorCoeff
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j))) k‖ : ℂ) ≤
      taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) k :=
    fun k hk => (lemma4_6 hσm hσ hμ hq k hk).2
  obtain ⟨B, hB, hBk⟩ := proposition4_3 hG hc
  have hμ1 : |μ| < 1 := by
    have h2 : |μ| ≤ (fourierCoeffR σ 0).re := by simpa using (Complex.le_def.1 hμ).1
    have h3 : (fourierCoeffR σ 0).re < 1 := by simpa using (Complex.lt_def.1 h1).1
    linarith
  obtain ⟨hH0, hHk⟩ := taylorCoeff_arctan_eq_of_taylorCoeff_eq hμ1 q
    (hB.1.analyticAt (Metric.ball_mem_nhds 0 one_pos)) hBk
  have hB0 := norm_apply_zero_lt_one_of_taylorCoeff_eq hμ1 q hBk
  have hB1 := norm_lt_one_of_schurClass hB hB0
  obtain ⟨hd, hre, -⟩ := arctan_comp_of_norm_lt hB.1 hB1
  exact ⟨_, hd, hre, hH0, hHk⟩

/-! ### Corollary 4.7 -/

/-- `|σ̂(k)| ≤ 1 - Re σ̂(0)` for `k ≠ 0` (`σ̂(k) = (2π)⁻¹ ∫ (σ - 1) e^{-ikt}`). -/
theorem norm_fourierCoeffR_le_one_sub_re {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσ : ∀ t, |σ t| ≤ 1) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeffR σ k‖ ≤ 1 - (fourierCoeffR σ 0).re := by
  have hec : Continuous fun t : ℝ => exp (-(↑k * ↑t * I)) := by fun_prop
  have h0 : ∫ t in (0 : ℝ)..2 * π, exp (-(↑k * ↑t * I)) = 0 := by
    have h := integral_exp_int_mul (-k)
    rw [ite_eq_right_iff.2 fun h => absurd h (neg_ne_zero.2 hk)] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast; ring_nf
  have hσi := intervalIntegrable_of_abs_le hσm hσ 0 (2 * π)
  have hI1 : IntervalIntegrable (fun t : ℝ => (σ t : ℂ) * exp (-(↑k * ↑t * I))) volume 0
      (2 * π) := intervalIntegrable_ofReal_mul hσi hec
  have hI2 : IntervalIntegrable (fun t : ℝ => exp (-(↑k * ↑t * I))) volume 0 (2 * π) :=
    hec.intervalIntegrable _ _
  have h2 : fourierCoeffR σ k =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ((σ t : ℂ) - 1) * exp (-(↑k * ↑t * I)) := by
    unfold fourierCoeffR
    simp_rw [sub_mul, one_mul]
    rw [intervalIntegral.integral_sub hI1 hI2, h0, sub_zero]
  have hn : ∀ t : ℝ, ‖((σ t : ℂ) - 1) * exp (-(↑k * ↑t * I))‖ = 1 - σ t := by
    intro t
    rw [norm_mul, show -(↑k * ↑t * I) = ↑(-(k * t : ℝ)) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [(abs_le.1 (hσ t)).2])]
    ring
  have hpi : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  have h3 : ‖∫ t in (0 : ℝ)..2 * π, ((σ t : ℂ) - 1) * exp (-(↑k * ↑t * I))‖ ≤
      ∫ t in (0 : ℝ)..2 * π, (1 - σ t) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    exact (intervalIntegral.integral_congr fun t _ => hn t).le
  have h4 : ∫ t in (0 : ℝ)..2 * π, (1 - σ t) = 2 * π - ∫ t in (0 : ℝ)..2 * π, σ t := by
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * π)) hσi]
    simp
  have h5 : (fourierCoeffR σ 0).re = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, σ t := by
    rw [fourierCoeffR_zero, Complex.ofReal_re]
  have hpi' : π ≠ 0 := Real.pi_ne_zero
  rw [h2, norm_mul, h5]
  have hn2 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
  rw [hn2]
  calc (2 * π)⁻¹ * ‖∫ t in (0 : ℝ)..2 * π, ((σ t : ℂ) - 1) * exp (-(↑k * ↑t * I))‖
      ≤ (2 * π)⁻¹ * (2 * π - ∫ t in (0 : ℝ)..2 * π, σ t) :=
        mul_le_mul_of_nonneg_left (h3.trans h4.le) hpi
    _ = 1 - (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, σ t := by field_simp

/-- Corollary 4.7 in the degenerate case `σ̂(0) = 1` (then `σ̂(k) = 0` for `k ≠ 0`). -/
theorem corollary4_7_of_eq_one {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h1 : fourierCoeffR σ 0 = 1) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖ ≤
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  have hre : (fourierCoeffR σ 0).re = 1 := by rw [h1]; simp
  have hz : ∀ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖ = 0 := by
    intro k hk
    have hk0 : (k : ℤ) ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
    have h := norm_fourierCoeffR_le_one_sub_re hσm hσ hk0
    rw [hre, sub_self] at h
    have h' : fourierCoeffR σ k = 0 := norm_le_zero_iff.1 h
    simp [h']
  rw [Finset.sum_eq_zero hz, hre]
  simpa using abs_le_integral_abs_realTrig d ξ₀ ξ

/-- Corollary 4.7 in the main case `σ̂(0) < 1` (the paper's proof). -/
theorem corollary4_7_of_lt_one {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖ ≤
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  have hμ := phaseChoice_abs_mu_le h0 ξ₀
  have hq : ∀ k ∈ Finset.Icc 1 d, (‖fourierCoeffR σ k * ph (ξ k)‖ : ℂ) ≤ fourierCoeffR σ k :=
    fun k hk' => phaseChoice_norm_q_le (hk k hk') (ξ k)
  obtain ⟨H, hHd, hHre, hH0, hHk⟩ := proposition4_4 (μ := (fourierCoeffR σ 0).re * (ξ₀ / |ξ₀|))
    (q := fun k => fourierCoeffR σ k * ph (ξ k)) hσm hσ h1 hμ hq
  simpa using weighted_sum_le_of_abs_re_le (σ := σ) (d := d) ξ₀ ξ hHd (M := 1)
    (fun z hz => (hHre z hz).le) hH0 hHk

/-- **Corollary 4.7** (p. 8): under the hypotheses on `σ` of Proposition 4.4, every real
trigonometric polynomial `T(t) = ξ₀ + 2 Re ∑_{k=1}^d ξ_k e^{ikt}` satisfies
`‖T‖_{L¹} ≥ σ̂(0)|ξ₀| + 2 ∑_{k=1}^d σ̂(k)|ξ_k|`.  (The hypothesis `σ̂(0) < 1` is not needed.) -/
theorem corollary4_7 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ)
    (ξ : ℕ → ℂ) :
    (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖ ≤
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  by_cases hc : fourierCoeffR σ 0 = 1
  · exact corollary4_7_of_eq_one hσm hσ hc ξ₀ ξ
  · have hre1 : (fourierCoeffR σ 0).re ≤ 1 := by
      have := norm_fourierCoeffR_le hσ 0
      exact (Complex.re_le_norm _).trans this
    have him : (fourierCoeffR σ 0).im = 0 := (Complex.nonneg_iff.1 h0).2.symm
    have hne : (fourierCoeffR σ 0).re ≠ 1 := fun h =>
      hc (Complex.ext (by simpa using h) (by simpa using him))
    have h1 : fourierCoeffR σ 0 < 1 := by
      rw [Complex.lt_def]
      exact ⟨by simpa using lt_of_le_of_ne hre1 hne, by simpa using him⟩
    exact corollary4_7_of_lt_one hσm hσ h0 h1 hk ξ₀ ξ

end WL1

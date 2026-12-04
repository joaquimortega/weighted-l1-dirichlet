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
`G = tan(π/4 · H_*)` (Lemma 4.6) and the positivity of the coefficients of `G`
(blueprint `M08_Herglotz.md`, §4).

## Implementation notes

Followed the blueprint. Private helpers: `exists_real_coeff_zero` (`σ̂(0)` is real, `|σ̂(0)| ≤ 1`)
and `hasJet_pi_herglotz` (jet of `π/4 · H_*`).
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
  have hx1 : -y ≤ x ∧ x ≤ y := abs_le.1 hxy
  have hy0 : 0 ≤ y := le_trans (abs_nonneg x) hxy
  have hcosx : Real.cos x ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hcosy : Real.cos y ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy⟩).ne'
  set u : PowerSeries ℂ := PowerSeries.mk c - PowerSeries.C (x : ℂ) with hu
  set w : PowerSeries ℂ := PowerSeries.mk a - PowerSeries.C (y : ℂ) with hw
  have hcu : ∀ k, PowerSeries.coeff k u = if k = 0 then 0 else c k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hu, hc0]
    · simp [hu, PowerSeries.coeff_C, hk.ne']
  have hcw : ∀ k, PowerSeries.coeff k w = if k = 0 then 0 else a k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hw, ha0]
    · simp [hw, PowerSeries.coeff_C, hk.ne']
  have hmaj : JetMajorized d u w := by
    intro k hk
    rw [hcu, hcw]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · simpa [hk1.ne'] using hca k (Finset.mem_Icc.2 ⟨hk1, hk⟩)
  have hwnn : ∀ k ≤ d, 0 ≤ PowerSeries.coeff k w := fun k hk =>
    (Complex.zero_le_real.2 (norm_nonneg _)).trans (hmaj k hk)
  refine ⟨_, _, hasJet_tan_comp hF (hF.apply_zero.trans hc0) hcosx,
    hasJet_tan_comp hG (hG.apply_zero.trans ha0) hcosy,
    fun k hk => tanJet_majorized hxy hy hmaj k hk, fun k hk => ?_⟩
  rw [Finset.mem_Icc] at hk
  have h := le_coeff_tanJet hy0 hy.le hwnn hk.1 hk.2
  rw [tanCoeff_one_right, hcw] at h
  simp only [show k ≠ 0 by omega, ite_false] at h
  simpa using h

/-- `σ̂(0)` is a real number of absolute value at most `1`. -/
private theorem exists_real_coeff_zero {σ : ℝ → ℝ} (hσ : ∀ t, |σ t| ≤ 1) :
    ∃ a₀ : ℝ, fourierCoeffR σ 0 = (a₀ : ℂ) ∧ |a₀| ≤ 1 := by
  have h : fourierCoeffR σ 0 = (((fourierCoeffR σ 0).re : ℝ) : ℂ) := by
    rw [fourierCoeffR_zero, Complex.ofReal_re]
  refine ⟨(fourierCoeffR σ 0).re, h, ?_⟩
  have := norm_fourierCoeffR_le hσ 0
  rw [h, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

/-- The jet of `z ↦ π/4 · H_*(z)`. -/
private theorem hasJet_pi_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    (d : ℕ) : HasJet (fun z => (↑π / 4 : ℂ) * herglotz σ z) d
      (fun k : ℕ => (↑π / 4 : ℂ) * (if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k)) :=
  (hasJet_herglotz hσm hσ d).const_mul _

/-- `G = tan(π/4 · H_*)` is analytic at `0` (no hypothesis on `σ̂(0)` beyond `|σ| ≤ 1`). -/
theorem analyticAt_tan_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) :
    AnalyticAt ℂ (fun z => Complex.tan (↑π / 4 * herglotz σ z)) 0 := by
  have hA : AnalyticAt ℂ (fun z => (↑π / 4 : ℂ) * herglotz σ z) 0 :=
    analyticAt_const.mul ((differentiableOn_herglotz hσm hσ).analyticAt
      (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨a₀, h0, ha⟩ := exists_real_coeff_zero hσ
  have hc : Complex.cos (↑π / 4 * herglotz σ 0) ≠ 0 := by
    apply cos_ne_zero_of_abs_re_lt
    rw [herglotz_zero, h0]
    have : (↑π / 4 * (a₀ : ℂ)).re = π / 4 * a₀ := by simp
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < π / 4)]
    nlinarith [Real.pi_pos]
  exact analyticAt_tan_comp_of_cos_ne_zero hA hc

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
  obtain ⟨a₀, h0, ha⟩ := exists_real_coeff_zero hσ
  have hμ' : |μ| ≤ a₀ := by
    have := (Complex.le_def.1 hμ).1
    rwa [h0, Complex.ofReal_re, Complex.ofReal_re] at this
  have hpi : 0 < π / 4 := by positivity
  have hF := (hasJet_jetPoly (↑μ) q d).const_mul (↑π / 4 : ℂ)
  have hG := hasJet_pi_herglotz hσm hσ d
  have hc0 : (fun k : ℕ => (↑π / 4 : ℂ) * (if k = 0 then (μ : ℂ) else 2 * q k)) 0 =
      ((π / 4 * μ : ℝ) : ℂ) := by simp
  have ha0 : (fun k : ℕ => (↑π / 4 : ℂ) *
      (if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k)) 0 =
      ((π / 4 * a₀ : ℝ) : ℂ) := by simp [h0]
  have hxy : |π / 4 * μ| ≤ π / 4 * a₀ := by
    rw [abs_mul, abs_of_pos hpi]; exact mul_le_mul_of_nonneg_left hμ' hpi.le
  have hy : π / 4 * a₀ < π / 2 := by
    have := (abs_le.1 ha).2
    nlinarith [Real.pi_pos]
  have hca : ∀ k ∈ Finset.Icc 1 d,
      (‖(fun k : ℕ => (↑π / 4 : ℂ) * (if k = 0 then (μ : ℂ) else 2 * q k)) k‖ : ℂ) ≤
      (fun k : ℕ => (↑π / 4 : ℂ) *
        (if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k)) k := by
    intro k hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
    simp only [hk0, ite_false]
    have hn : ‖(↑π / 4 : ℂ) * (2 * q k)‖ = π / 2 * ‖q k‖ := by
      rw [norm_mul, norm_mul, Complex.norm_div, Complex.norm_real, Complex.norm_ofNat,
        Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      ring
    rw [hn]
    have := mul_le_mul_of_nonneg_left (hq k hk) (Complex.zero_le_real.2 (by positivity : 0 ≤ π / 2))
    push_cast at this ⊢
    calc (π / 2 : ℂ) * ‖q k‖ ≤ (π / 2 : ℂ) * fourierCoeffR σ k := this
      _ = _ := by ring
  obtain ⟨e₁, e₂, h₁, h₂, hle, -⟩ := exists_hasJet_tan_majorant hF hG hc0 ha0 hxy hy hca
  have hAb : AnalyticAt ℂ (fun z => Complex.tan (↑π / 4 *
      (↑μ + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j))) 0 :=
    analyticAt_tan_jetPoly (by linarith [(abs_le.1 ha).2]) q d
  have hAG := analyticAt_tan_herglotz hσm hσ
  intro k hk
  have e1 := (hasJet_iff_taylorCoeff hAb).1 h₁ k hk
  have e2 := (hasJet_iff_taylorCoeff hAG).1 h₂ k hk
  rw [e1, e2]
  exact ⟨(Complex.zero_le_real.2 (norm_nonneg _)).trans (hle k hk), hle k hk⟩

/-- The constant coefficient of `G`: `α_0 = tan(π σ̂(0)/4)`. -/
theorem taylorCoeff_tan_herglotz_zero (σ : ℝ → ℝ) :
    taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) 0 =
      Complex.tan (↑π / 4 * fourierCoeffR σ 0) := by
  simp [taylorCoeff, herglotz_zero]

/-- Positivity of the coefficients of `G` (used in Lemmas 7.5 and 7.7; TeX lines 1197 and 1430):
if `σ̂(0) ≥ 0` and `σ̂(j) ≥ 0` for `1 ≤ j ≤ d`, then `α_k > 0` for every `k ≤ d` with `σ̂(k) > 0`
(for `k = 0`, `α_0 = tan(π σ̂(0)/4)`). -/
theorem lemma4_6_pos {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) {k : ℕ}
    (hkd : k ≤ d) (hpos : 0 < fourierCoeffR σ k) :
    0 < taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) k := by
  obtain ⟨a₀, h0', ha⟩ := exists_real_coeff_zero hσ
  have ha0 : 0 ≤ a₀ := by
    have := (Complex.nonneg_iff.1 h0).1
    rwa [h0', Complex.ofReal_re] at this
  have hpi : 0 < π / 4 := by positivity
  have hy0 : 0 ≤ π / 4 * a₀ := by positivity
  have hy : π / 4 * a₀ < π / 2 := by
    have := (abs_le.1 ha).2
    nlinarith [Real.pi_pos]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [taylorCoeff_tan_herglotz_zero, h0']
    have hapos : 0 < a₀ := by
      have hpos0 : 0 < fourierCoeffR σ 0 := by simpa using hpos
      have := (Complex.lt_def.1 hpos0).1
      rw [h0', Complex.ofReal_re] at this
      simpa using this
    have : ((↑π / 4 : ℂ) * (a₀ : ℂ)) = ((π / 4 * a₀ : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_tan]
    exact Complex.zero_lt_real.2 (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) hy)
  · have hG := hasJet_pi_herglotz hσm hσ d
    have hc0 : (fun k : ℕ => (↑π / 4 : ℂ) *
        (if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k)) 0 =
        ((π / 4 * a₀ : ℝ) : ℂ) := by simp [h0']
    have hca : ∀ j ∈ Finset.Icc 1 d,
        (‖(fun k : ℕ => (↑π / 4 : ℂ) *
          (if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k)) j‖ : ℂ) ≤
        (fun k : ℕ => (↑π / 4 : ℂ) *
          (if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k)) j := by
      intro j hj
      have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
      simp only [hj0, ite_false]
      have hpi' : (0 : ℂ) ≤ ↑π / 4 := by
        have := Complex.zero_le_real.2 hpi.le
        push_cast at this
        exact this
      have hnn : 0 ≤ (↑π / 4 : ℂ) * (2 * fourierCoeffR σ j) :=
        mul_nonneg hpi' (mul_nonneg (by norm_num) (hk j hj))
      have hre := Complex.nonneg_iff.1 hnn
      refine le_of_eq (Complex.ext ?_ ?_)
      · simp only [Complex.ofReal_re, Complex.norm_def, Complex.normSq_apply]
        rw [← hre.2]
        simp only [mul_zero, add_zero]
        rw [Real.sqrt_mul_self hre.1]
      · simp [← hre.2]
    obtain ⟨_, e₂, -, h₂, -, hlow⟩ :=
      exists_hasJet_tan_majorant
      (F := fun z => (↑π / 4 : ℂ) * herglotz σ z) hG hG hc0 hc0
      (le_of_eq (abs_of_nonneg hy0)) hy hca
    have hAG := analyticAt_tan_herglotz hσm hσ
    have hkd' : k ∈ Finset.Icc 1 d := Finset.mem_Icc.2 ⟨hk1, hkd⟩
    have e2 := (hasJet_iff_taylorCoeff hAG).1 h₂ k hkd
    rw [e2]
    have hk0 : k ≠ 0 := by omega
    have hl := hlow k hkd'
    simp only [hk0, ite_false] at hl
    refine lt_of_lt_of_le ?_ hl
    have hpi'' : (0 : ℂ) < ↑π / 4 := by
      have := Complex.zero_lt_real.2 hpi
      push_cast at this
      exact this
    refine mul_pos (Complex.zero_lt_real.2 (by positivity)) (mul_pos hpi'' ?_)
    have : 0 < 2 * fourierCoeffR σ k := mul_pos (by norm_num) hpos
    exact this

end WL1

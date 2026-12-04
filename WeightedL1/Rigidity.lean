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

/-- First step of Lemma 7.3 (lines 1018–1019): `‖T_d(η)‖ ≤ 1` for the Taylor coefficients `η`
of `b = tan(π/4 · (μ + 2 ∑_{k=1}^d q_k z^k))` (Lemmas 4.5, 4.6, Proposition 4.3, Theorem 4.2). -/
theorem opNorm_toeplitz_tan_le_one {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {d : ℕ} {μ : ℝ} {q : ℕ → ℂ}
    (hμ : ((|μ| : ℝ) : ℂ) ≤ fourierCoeffR σ 0)
    (hq : ∀ k ∈ Finset.Icc 1 d, (‖q k‖ : ℂ) ≤ fourierCoeffR σ k) :
    opNorm (toeplitz d (taylorCoeff
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))))) ≤ 1 := by
  have hG := schurClass_tan_herglotz hσm hσ
  have hc : ∀ k ≤ d, (‖taylorCoeff (fun z => Complex.tan (↑π / 4 * (↑μ + 2 *
      ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))) k‖ : ℂ) ≤ taylorCoeff _ k :=
    fun k hk => (lemma4_6 hσm hσ hμ hq k hk).2
  obtain ⟨B, hB, hBk⟩ := proposition4_3 hG hc
  exact (theorem4_2 d _).1 ⟨B, hB, hBk⟩

/-- Scaled Carathéodory–Fejér (lines 1025–1036): if `‖T_d(c)‖ ≤ ρ`, there is `B` analytic on `𝔻`
with `|B| ≤ ρ` and Taylor coefficients `c_0, …, c_d` (`B = ρ F`, `F ∈ 𝒮` with coefficients `c/ρ`;
`B = 0` if `ρ = 0`). -/
theorem exists_bounded_of_opNorm_le {d : ℕ} {c : ℕ → ℂ} {ρ : ℝ}
    (hc : opNorm (toeplitz d c) ≤ ρ) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ ≤ ρ) ∧
      ∀ k ≤ d, taylorCoeff B k = c k := by
  rcases ((opNorm_nonneg _).trans hc).eq_or_lt with hρ | hρ
  · refine ⟨fun _ => 0, differentiableOn_const 0, fun z _ => by simpa using hρ.le,
      fun k hk => ?_⟩
    rw [norm_le_zero_iff.mp ((norm_le_opNorm_toeplitz c hk).trans (hc.trans hρ.ge)),
      taylorCoeff_const_fun]
    simp
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have : opNorm (toeplitz d fun k => (↑ρ)⁻¹ * c k) ≤ 1 := by
    rw [opNorm_toeplitz_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    rw [inv_mul_le_iff₀ hρ, mul_one]; exact hc
  obtain ⟨F, hF, hFk⟩ := (theorem4_2 d _).2 this
  refine ⟨fun z => ↑ρ * F z, hF.1.const_mul _, fun z hz => ?_, fun k hk => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (hF.2 z hz)
  · rw [taylorCoeff_const_mul, hFk k hk, mul_inv_cancel_left₀ hρ']

/-- The strict version of Proposition 4.4 (lines 1021–1050): if `‖T_d(η)‖ < 1`, there is `H`
analytic on `𝔻` with `|Re H| ≤ M < 1` and Taylor coefficients `μ, 2q_1, …, 2q_d`. -/
theorem exists_re_le_of_opNorm_lt_one {μ : ℝ} (hμ : |μ| < 1) (q : ℕ → ℂ) {d : ℕ}
    (hlt : opNorm (toeplitz d (taylorCoeff
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))))) < 1) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
      (∃ M < 1, ∀ z ∈ ball (0 : ℂ) 1, |(H z).re| ≤ M) ∧
      taylorCoeff H 0 = μ ∧ ∀ k ∈ Finset.Icc 1 d, taylorCoeff H k = 2 * q k := by
  set N := opNorm (toeplitz d (taylorCoeff
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k)))))
  have hNρ : N ≤ (N + 1) / 2 := by linarith
  obtain ⟨B, hBd, hBρ, hBk⟩ := exists_bounded_of_opNorm_le hNρ
  have hρ1 : (N + 1) / 2 < 1 := by linarith
  have hB1 : ∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ < 1 := fun z hz => (hBρ z hz).trans_lt hρ1
  obtain ⟨M, hM, hMb⟩ := exists_abs_re_arctan_le hρ1
  have hj := taylorCoeff_arctan_eq_of_taylorCoeff_eq hμ q
    (hBd.analyticAt (Metric.ball_mem_nhds 0 one_pos)) hBk
  have hd : DifferentiableOn ℂ (fun z => 4 / ↑π * Complex.arctan (B z)) (ball 0 1) :=
    (arctan_comp_of_norm_lt hBd hB1).1
  refine ⟨fun z => 4 / ↑π * Complex.arctan (B z), hd, ?_, hj⟩
  refine ⟨4 / π * M, ?_, fun z hz => ?_⟩
  · have := Real.pi_pos
    calc 4 / π * M < 4 / π * (π / 4) := by gcongr
      _ = 1 := by field_simp
  · rw [re_four_div_pi_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 / π)]
    gcongr
    exact hMb _ (hBρ z hz)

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
        2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * ph (ξ k) * z ^ k))))) = 1 := by
  rw [phaseChoice_mu_eq h0 ξ₀]
  have hμ := phaseChoice_abs_mu_le h0 ξ₀
  have hq : ∀ k ∈ Finset.Icc 1 d, (‖fourierCoeffR σ k * ph (ξ k)‖ : ℂ) ≤ fourierCoeffR σ k :=
    fun k hk' => phaseChoice_norm_q_le (hk k hk') (ξ k)
  have hμ1 : |(fourierCoeffR σ 0).re * (ξ₀ / |ξ₀|)| < 1 := by
    have a := (Complex.le_def.1 hμ).1
    have b := (Complex.lt_def.1 h1).1
    simp only [Complex.ofReal_re, Complex.one_re] at a b
    linarith
  refine le_antisymm (opNorm_toeplitz_tan_le_one hσm hσ hμ hq) (not_lt.1 fun hlt => ?_)
  obtain ⟨H, hHd, ⟨M, hM1, hMb⟩, hH0, hHk⟩ := exists_re_le_of_opNorm_lt_one hμ1 _ hlt
  have hw := weighted_sum_le_of_abs_re_le ξ₀ ξ hHd hMb hH0 hHk
  rw [← heq] at hw
  have hpos : 0 < (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| :=
    mul_pos (by positivity) (integral_abs_realTrig_pos hT)
  nlinarith

/-! ### Lemma B.5 -/

/-- A property that is `c`-periodic and holds a.e. on `(0, c]` holds a.e. on `ℝ`. -/
theorem ae_of_ae_restrict_Ioc_of_periodic {P : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (hP : Function.Periodic P c) (h : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 c)), P t) :
    ∀ᵐ t, P t := by
  have hfd := isAddFundamentalDomain_Ioc hc 0 (volume : Measure ℝ)
  rw [zero_add] at hfd
  rw [ae_iff]
  refine hfd.measure_zero_of_invariant _ ?_ ?_
  · rintro ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [Set.mem_ofPred_eq, AddSubgroup.vadd_def, vadd_eq_add]
    have : (↑(-(⟨n • c, hg⟩ : AddSubgroup.zmultiples c)) : ℝ) + x = x - n • c := by
      push_cast; ring
    rw [this, hP.sub_zsmul_eq n]
  · rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at h
    exact h

/-- Two continuous functions that agree a.e. on `(a, b)` agree on `[a, b]`. -/
theorem eqOn_Icc_of_ae_restrict_Ioo {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a < b) (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), f t = g t) :
    ∀ t ∈ Set.Icc a b, f t = g t := by
  have hU := Measure.eqOn_open_of_ae_eq h isOpen_Ioo hf.continuousOn hg.continuousOn
  have hcl : Set.Icc a b ⊆ {t | f t = g t} := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal hU (isClosed_eq hf hg)
  exact fun t ht => hcl ht

/-- First half of Lemma B.5 on `(0, 2π]`: `∫ T g = ∫ |T|` and `|g| ≤ 1` force `T g = |T|` a.e. -/
theorem ae_restrict_mul_eq_abs_of_integral_eq {T g : ℝ → ℝ} (hT : Continuous T)
    (hg : Measurable g) (hg1 : ∀ t, |g t| ≤ 1)
    (hTg : ∫ t in (0 : ℝ)..2 * π, T t * g t = ∫ t in (0 : ℝ)..2 * π, |T t|) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (2 * π))), T t * g t = |T t| := by
  have hφ : ∀ t, 0 ≤ |T t| - T t * g t := fun t => by
    have : T t * g t ≤ |T t| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hg1 t))
    linarith
  have hi1 : IntervalIntegrable (fun t => T t * g t) volume 0 (2 * π) :=
    (intervalIntegrable_of_abs_le hg hg1 0 (2 * π)).continuousOn_mul hT.continuousOn
  have hi2 : IntervalIntegrable (fun t => |T t|) volume 0 (2 * π) :=
    (continuous_abs.comp hT).intervalIntegrable _ _
  have hφi := hi2.sub hi1
  have h0 : ∫ t in (0 : ℝ)..2 * π, (|T t| - T t * g t) = 0 := by
    rw [intervalIntegral.integral_sub hi2 hi1, hTg, sub_self]
  have := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by positivity)
    (ae_of_all _ hφ) hφi).1 h0
  filter_upwards [this] with t ht
  simp only [Pi.zero_apply] at ht
  linarith [ht]

/-- Second half of Lemma B.5: if `T g = |T|` a.e. and `g` jumps between `±1` at `t₀`, then
`T(t₀) = 0`. -/
theorem eq_zero_of_ae_mul_eq_abs {T g : ℝ → ℝ} (hT : Continuous T)
    (hTg : ∀ᵐ t, T t * g t = |T t|) {t₀ δ : ℝ} (hδ : 0 < δ)
    (hjump : ((∀ᵐ t ∂(volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = 1) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = -1)) ∨
      ((∀ᵐ t ∂(volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = -1) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = 1))) :
    T t₀ = 0 := by
  have hab : t₀ - δ < t₀ := by linarith
  have hab' : t₀ < t₀ + δ := by linarith
  have key : ∀ (sl sr : ℝ), (∀ᵐ t ∂(volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = sl) →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = sr) →
      (sl = 1 ∧ sr = -1) ∨ (sl = -1 ∧ sr = 1) → T t₀ = 0 := by
    intro sl sr hl hr hs
    have hL : ∀ᵐ t ∂(volume.restrict (Set.Ioo (t₀ - δ) t₀)), sl * T t = |T t| := by
      filter_upwards [ae_restrict_of_ae hTg, hl] with t h1 h2
      rw [h2] at h1; linarith
    have hR : ∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ (t₀ + δ))), sr * T t = |T t| := by
      filter_upwards [ae_restrict_of_ae hTg, hr] with t h1 h2
      rw [h2] at h1; linarith
    have hl' : sl * T t₀ = |T t₀| :=
      eqOn_Icc_of_ae_restrict_Ioo (continuous_const.mul hT) (continuous_abs.comp hT) hab hL
        t₀ ⟨by linarith, le_rfl⟩
    have hr' : sr * T t₀ = |T t₀| :=
      eqOn_Icc_of_ae_restrict_Ioo (continuous_const.mul hT) (continuous_abs.comp hT) hab' hR
        t₀ ⟨le_rfl, by linarith⟩
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  rcases hjump with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact key 1 (-1) hl hr (Or.inl ⟨rfl, rfl⟩)
  · exact key (-1) 1 hl hr (Or.inr ⟨rfl, rfl⟩)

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
        T t₀ = 0 := by
  have hP : Function.Periodic (fun t => T t * g t = |T t|) (2 * π) := fun t => by
    simp only [hTp t, hgp t]
  have h1 := ae_of_ae_restrict_Ioc_of_periodic Real.two_pi_pos hP
    (ae_restrict_mul_eq_abs_of_integral_eq hT hg hg1 hTg)
  exact ⟨h1, fun t₀ δ hδ hjump => eq_zero_of_ae_mul_eq_abs hT h1 hδ hjump⟩

end WL1

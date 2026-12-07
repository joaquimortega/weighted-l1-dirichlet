/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Defs

/-!
# M05. The strip and the disc

Complex `tan` and `arctan` between the strip `|Re w| < 1` (rescaled) and the unit disc: the
conformal equivalence `Φ(w) = tan(πw/4)` of (2.5), which the paper uses without proof (§2.1.2;
blueprint M05).

Mathlib defines `Complex.arctan z = -I/2 · log((1 + zI)/(1 - zI))` and proves `Complex.tan_arctan`
and `Complex.arctan_tan`, but not the analyticity of `arctan`.  Here: `|tan w| < 1` for
`|Re w| < π/4` (`≤` on the closed strip), `|Re arctan z| < π/4` for `|z| < 1`, analyticity of
`arctan` on the unit disc, `strip_conformal`, and the composition statements used in §2.1 and §3
(`tan_comp_of_abs_re_le`, `tan_comp_of_abs_re_lt`, `arctan_comp_of_norm_lt`).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The tangent on vertical strips -/

/-- `cos w ≠ 0` on the strip `|Re w| < π/2`. -/
theorem cos_ne_zero_of_abs_re_lt {w : ℂ} (hw : |w.re| < π / 2) : Complex.cos w ≠ 0 := by
  have h0 : w ≠ ↑π / 2 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(abs_lt.mp hw).2]
  exact Complex.cos_ne_zero_of_arctan_bounds h0 (abs_lt.mp hw).1 (abs_lt.mp hw).2.le

/-- `arctan ∘ tan` is the identity on the strip `|Re w| < π/2`. -/
theorem arctan_tan_eq {w : ℂ} (hw : |w.re| < π / 2) : Complex.arctan (Complex.tan w) = w := by
  have h0 : w ≠ ↑π / 2 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(abs_lt.mp hw).2]
  exact Complex.arctan_tan h0 (abs_lt.mp hw).1 (abs_lt.mp hw).2.le

/-- `|cos w|² - |sin w|² = cos (2 Re w)`. -/
theorem norm_cos_sq_sub_norm_sin_sq (w : ℂ) :
    ‖Complex.cos w‖ ^ 2 - ‖Complex.sin w‖ ^ 2 = Real.cos (2 * w.re) := by
  have hs : Complex.sin w = ↑(Real.sin w.re * Real.cosh w.im) +
      ↑(Real.cos w.re * Real.sinh w.im) * I := by
    rw [Complex.sin_eq]; push_cast; ring
  have hc : Complex.cos w = ↑(Real.cos w.re * Real.cosh w.im) +
      ↑(-(Real.sin w.re * Real.sinh w.im)) * I := by
    rw [Complex.cos_eq]; push_cast; ring
  rw [hs, hc, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add_mul_I,
    Complex.normSq_add_mul_I, Real.cos_two_mul']
  linear_combination (Real.cos w.re ^ 2 - Real.sin w.re ^ 2) * Real.cosh_sq_sub_sinh_sq w.im

/-- `|tan w| < 1` on the strip `|Re w| < π/4`. -/
theorem norm_tan_lt_one {w : ℂ} (hw : |w.re| < π / 4) : ‖Complex.tan w‖ < 1 := by
  have hab := abs_lt.mp hw
  have hpos : 0 < Real.cos (2 * w.re) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h := norm_cos_sq_sub_norm_sin_sq w
  have hlt : ‖Complex.sin w‖ ^ 2 < ‖Complex.cos w‖ ^ 2 := by linarith
  have hlt' : ‖Complex.sin w‖ < ‖Complex.cos w‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt
  rw [Complex.tan_eq_sin_div_cos, norm_div]
  exact (div_lt_one ((norm_nonneg _).trans_lt hlt')).mpr hlt'

/-- `|tan w| ≤ 1` on the closed strip `|Re w| ≤ π/4`. -/
theorem norm_tan_le_one {w : ℂ} (hw : |w.re| ≤ π / 4) : ‖Complex.tan w‖ ≤ 1 := by
  have hab := abs_le.mp hw
  have hnn : 0 ≤ Real.cos (2 * w.re) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h := norm_cos_sq_sub_norm_sin_sq w
  have hle : ‖Complex.sin w‖ ≤ ‖Complex.cos w‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
  rw [Complex.tan_eq_sin_div_cos, norm_div]
  exact div_le_one_of_le₀ hle (norm_nonneg _)

/-! ### The arctangent on the unit disc -/

/-- `1 - zI ≠ 0` on the unit disc. -/
theorem one_sub_mul_I_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z * I ≠ 0 := by
  intro h
  have h1 : z * I = 1 := (sub_eq_zero.mp h).symm
  have : ‖z‖ = 1 := by
    have := congrArg norm h1
    simpa using this
  linarith

/-- The Cayley transform `(1 + zI)/(1 - zI)` maps the unit disc into the right half-plane. -/
theorem re_cayley_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ((1 + z * I) / (1 - z * I)).re := by
  have hb : 0 < Complex.normSq (1 - z * I) := Complex.normSq_pos.mpr (one_sub_mul_I_ne_zero hz)
  have hn : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2; nlinarith
  rw [Complex.div_re, ← add_div]
  apply div_pos _ hb
  simp [Complex.mul_re, Complex.mul_im]
  nlinarith

/-- `Re arctan z = arg((1 + zI)/(1 - zI)) / 2`. -/
theorem re_arctan (z : ℂ) :
    (Complex.arctan z).re = Complex.arg ((1 + z * I) / (1 - z * I)) / 2 := by
  rw [Complex.arctan, Complex.mul_re, Complex.log_im]
  simp
  ring

/-- `|Re arctan z| < π/4` on the unit disc. -/
theorem abs_re_arctan_lt {z : ℂ} (hz : ‖z‖ < 1) : |(Complex.arctan z).re| < π / 4 := by
  rw [re_arctan, abs_div, abs_two]
  have := (Complex.abs_arg_lt_pi_div_two_iff).mpr (Or.inl (re_cayley_pos hz))
  linarith

/-- `arctan` is complex differentiable on the unit disc. -/
theorem differentiableAt_arctan {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ Complex.arctan z := by
  have e : Complex.arctan = fun z => -I / 2 * Complex.log ((1 + z * I) / (1 - z * I)) :=
    funext fun _ => rfl
  rw [e]
  have hslit : (1 + z * I) / (1 - z * I) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (re_cayley_pos hz))
  have hb := one_sub_mul_I_ne_zero hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 + w * I) / (1 - w * I)) z := by
    fun_prop (disch := exact hb)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.log ((1 + w * I) / (1 - w * I))) z :=
    h1.clog hslit
  exact h2.const_mul (-I / 2)

/-- `arctan` is analytic (complex differentiable) on the unit disc. -/
theorem differentiableOn_arctan_ball : DifferentiableOn ℂ Complex.arctan (Metric.ball 0 1) :=
  fun _ hz => (differentiableAt_arctan (mem_ball_zero_iff.mp hz)).differentiableWithinAt

/-- `arctan` is analytic at every point of the unit disc (for `HasJet.comp` and `lemmaB_1` with
`ψ = arctan`). -/
theorem analyticAt_arctan {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ Complex.arctan z :=
  differentiableOn_arctan_ball.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))

/-- `tan ∘ arctan` is the identity on the unit disc. -/
theorem tan_arctan_eq {z : ℂ} (hz : ‖z‖ < 1) : Complex.tan (Complex.arctan z) = z := by
  apply Complex.tan_arctan
  · rintro rfl; simp at hz
  · rintro rfl; simp at hz

/-- A uniform bound `|Re arctan z| ≤ M < π/4` on the closed disc `|z| ≤ ρ`, `ρ < 1`. -/
theorem exists_abs_re_arctan_le {ρ : ℝ} (hρ : ρ < 1) :
    ∃ M < π / 4, ∀ z : ℂ, ‖z‖ ≤ ρ → |(Complex.arctan z).re| ≤ M := by
  rcases lt_or_ge ρ 0 with hneg | hρ0
  · exact ⟨0, by positivity, fun z hz => absurd (norm_nonneg z) (by linarith)⟩
  have hK : IsCompact (closedBall (0 : ℂ) ρ) := isCompact_closedBall _ _
  have hne : (closedBall (0 : ℂ) ρ).Nonempty := ⟨0, mem_closedBall_self hρ0⟩
  have hcont : ContinuousOn (fun z => |(Complex.arctan z).re|) (closedBall (0 : ℂ) ρ) :=
    (Complex.continuous_re.comp_continuousOn
      (differentiableOn_arctan_ball.mono (closedBall_subset_ball hρ)).continuousOn).abs
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨_, abs_re_arctan_lt ((mem_closedBall_zero_iff.mp hz₀).trans_lt hρ), fun z hz => ?_⟩
  exact hmax (mem_closedBall_zero_iff.mpr hz)

/-! ### The conformal equivalence of the strip and the disc -/

/-- `Re (π w / 4) = π Re w / 4`. -/
theorem re_pi_mul_div_four (w : ℂ) : (↑π * w / 4).re = π * w.re / 4 := by
  simp [Complex.div_ofNat_re]

/-- `Re (π/4 · w) = π/4 · Re w`. -/
theorem re_pi_div_four_mul (w : ℂ) : (↑π / 4 * w).re = π / 4 * w.re := by
  simp [Complex.div_ofNat_re]

/-- `Re ((4/π) z) = (4/π) Re z`. -/
theorem re_four_div_pi_mul (z : ℂ) : (4 / ↑π * z).re = 4 / π * z.re := by
  have : (4 / ↑π : ℂ) = ((4 / π : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

/-- Real part bound for `π w / 4` on the strip. -/
private theorem abs_re_pi_mul_div_four_lt {w : ℂ} (hw : w ∈ strip) :
    |(↑π * w / 4).re| < π / 4 := by
  have h : |w.re| < 1 := hw
  rw [re_pi_mul_div_four, abs_div, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have := Real.pi_pos
  nlinarith

/-- Real part bound for `(4/π) arctan z` on the disc. -/
private theorem abs_re_four_div_pi_arctan_lt {z : ℂ} (hz : ‖z‖ < 1) :
    |(4 / ↑π * Complex.arctan z).re| < 1 := by
  rw [re_four_div_pi_mul, abs_mul, abs_of_pos (by positivity)]
  have h := abs_re_arctan_lt hz
  calc 4 / π * |(Complex.arctan z).re| < 4 / π * (π / 4) :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = 1 := by field_simp

/-- **The conformal map of §2.1.2** ((2.5), p. 6; used in the paper without proof):
`Φ(w) = tan(πw/4)` is analytic on the strip `A = {|Re w| < 1}` and maps it bijectively onto `𝔻`,
with inverse `Φ⁻¹(z) = (4/π) arctan z` (principal branch), analytic on `𝔻`. -/
theorem strip_conformal :
    DifferentiableOn ℂ (fun w => Complex.tan (↑π * w / 4)) strip ∧
      Set.BijOn (fun w => Complex.tan (↑π * w / 4)) strip (Metric.ball 0 1) ∧
      DifferentiableOn ℂ (fun z => 4 / ↑π * Complex.arctan z) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, 4 / ↑π * Complex.arctan z ∈ strip ∧
        Complex.tan (↑π * (4 / ↑π * Complex.arctan z) / 4) = z := by
  have hp : (↑π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have aux := fun {w : ℂ} (hw : w ∈ strip) =>
    (abs_re_pi_mul_div_four_lt hw)
  have hlt : π / 4 < π / 2 := by linarith [Real.pi_pos]
  have hinv : ∀ z ∈ Metric.ball (0 : ℂ) 1, 4 / ↑π * Complex.arctan z ∈ strip ∧
      Complex.tan (↑π * (4 / ↑π * Complex.arctan z) / 4) = z := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    refine ⟨abs_re_four_div_pi_arctan_lt hz', ?_⟩
    have : (↑π * (4 / ↑π * Complex.arctan z) / 4 : ℂ) = Complex.arctan z := by
      field_simp
    rw [this]
    exact tan_arctan_eq hz'
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, hinv⟩
  · intro w hw
    have hcos := cos_ne_zero_of_abs_re_lt ((aux hw).trans hlt)
    have hin : DifferentiableAt ℂ (fun w : ℂ => ↑π * w / 4) w := by fun_prop
    exact ((Complex.differentiableAt_tan.mpr hcos).comp w hin).differentiableWithinAt
  · intro w hw
    exact mem_ball_zero_iff.mpr (norm_tan_lt_one (aux hw))
  · intro w₁ hw₁ w₂ hw₂ hEq
    have h := congrArg Complex.arctan hEq
    simp only at h
    rw [arctan_tan_eq ((aux hw₁).trans hlt), arctan_tan_eq ((aux hw₂).trans hlt)] at h
    rw [div_left_inj₀ four_ne_zero] at h
    exact mul_left_cancel₀ hp h
  · intro z hz
    exact ⟨_, (hinv z hz).1, (hinv z hz).2⟩
  · exact differentiableOn_arctan_ball.const_mul (4 / ↑π)

/-! ### Compositions -/

/-- If `H` is analytic on `U` with `|Re H| ≤ 1` there, then `tan(π/4 · H)` is analytic on `U` with
modulus `≤ 1` there (used for `G = Φ ∘ H_*` in Lemma 2.5). -/
theorem tan_comp_of_abs_re_le {U : Set ℂ} {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (hre : ∀ z ∈ U, |(H z).re| ≤ 1) :
    DifferentiableOn ℂ (fun z => Complex.tan (↑π / 4 * H z)) U ∧
      ∀ z ∈ U, ‖Complex.tan (↑π / 4 * H z)‖ ≤ 1 := by
  have hb : ∀ z ∈ U, |(↑π / 4 * H z).re| ≤ π / 4 := by
    intro z hz
    rw [re_pi_div_four_mul, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hre z hz)
  refine ⟨fun z hz => ?_, fun z hz => norm_tan_le_one (hb z hz)⟩
  have hcos := cos_ne_zero_of_abs_re_lt ((hb z hz).trans_lt (by linarith [Real.pi_pos]))
  exact (Complex.differentiableAt_tan.mpr hcos).comp_differentiableWithinAt z
    ((hH z hz).const_mul _)

/-- If `H` is analytic on `U` with `|Re H| < 1` there, then `tan(π/4 · H)` is analytic on `U`
with modulus `< 1` there. -/
theorem tan_comp_of_abs_re_lt {U : Set ℂ} {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (hre : ∀ z ∈ U, |(H z).re| < 1) :
    DifferentiableOn ℂ (fun z => Complex.tan (↑π / 4 * H z)) U ∧
      ∀ z ∈ U, ‖Complex.tan (↑π / 4 * H z)‖ < 1 := by
  refine ⟨(tan_comp_of_abs_re_le hH fun z hz => (hre z hz).le).1, fun z hz => norm_tan_lt_one ?_⟩
  rw [re_pi_div_four_mul, abs_mul, abs_of_pos (by positivity)]
  have := hre z hz
  have := Real.pi_pos
  nlinarith

/-- If `B` is analytic on `U` with `|B| < 1` there, then `(4/π) arctan B` is analytic on `U` with
`|Re| < 1` there, and `tan(π/4 · (4/π) arctan B) = B` (used for `H = Φ⁻¹ ∘ B` in
Proposition 2.4). -/
theorem arctan_comp_of_norm_lt {U : Set ℂ} {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B U)
    (hn : ∀ z ∈ U, ‖B z‖ < 1) :
    DifferentiableOn ℂ (fun z => 4 / ↑π * Complex.arctan (B z)) U ∧
      (∀ z ∈ U, |(4 / ↑π * Complex.arctan (B z)).re| < 1) ∧
      ∀ z ∈ U, Complex.tan (↑π / 4 * (4 / ↑π * Complex.arctan (B z))) = B z := by
  refine ⟨fun z hz => ?_, fun z hz => abs_re_four_div_pi_arctan_lt (hn z hz), fun z hz => ?_⟩
  · have h1 : DifferentiableWithinAt ℂ (fun z => Complex.arctan (B z)) U z :=
      (differentiableAt_arctan (hn z hz)).comp_differentiableWithinAt z (hB z hz)
    exact h1.const_mul _
  · have hp : (↑π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have : (↑π / 4 * (4 / ↑π * Complex.arctan (B z)) : ℂ) = Complex.arctan (B z) := by
      field_simp
    rw [this]
    exact tan_arctan_eq (hn z hz)

end WL1

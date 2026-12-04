/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Dirichlet
public import WeightedL1.Rigidity

/-!
# M13, part 1. Common tools for the equality cases

Tools shared by the proofs of Lemma 7.5 (even degree) and Lemma 7.7 (odd degree)
(blueprint M13, §§1–6):

* the functions `G = tan(π H_*/4)` (`tanHerglotz`) and `b = tan(π h/4)` of Lemma 7.3
  (`tanTrigPhase`), whose Taylor coefficients are the `α_k` and `η_k` of the paper;
* odd functions have vanishing even Taylor coefficients (`taylorCoeff_eq_zero_of_odd`), and the
  oddness of `G` and `b` in the odd case (`tanHerglotz_neg`, `tanTrigPhase_neg`);
* the odd Toeplitz rigidity step `‖T_{2m+1}(η)‖ = 1 ≥ ‖T_{2m+1}(α)‖ ⇒ |η_{2j+1}| = α_{2j+1}`
  (`norm_eq_of_opNorm_toeplitz_odd`; the even step is M03's `norm_eq_of_opNorm_toeplitz_eq`);
* bridges to Lemmas 4.5, 4.6, 7.3 and B.2 (`alpha_eta_of_equality`,
  `taylorCoeff_tanHerglotz_pos`, `taylorCoeff_tanHerglotz_eq`, `tanTrigPhase_eq`);
* from the phases to the zeros of `T` (`integral_realTrig_mul_shift_eq`,
  `realTrig_eq_zero_of_jump`, using Lemma B.5);
* from `n` zeros to `p = c D_n(e^{iθ} z)` (`exists_eq_const_mul_dirichlet`).

## Implementation notes

All proofs follow the blueprint (§13 recipes).  Added helper: `eta_le_alpha_aux` (the `lemma4_6`
step of `alpha_eta_of_equality`, items `hμr`, `hμ`, `hq` of blueprint §4.1).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### §1. The functions `G` and `b` -/

/-- The Schur function `G = tan(π H_* / 4)` of (4.6), `H_* = herglotz σ`; its Taylor coefficients
are the `α_k` of Lemma 4.6. -/
def tanHerglotz (σ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.tan (↑π / 4 * herglotz σ z)

/-- The function `b = tan(π h / 4)` of Lemma 7.3, `h = μ + 2 ∑_{k=1}^d q_k z^k`,
`μ = σ̂(0) ph(ξ₀)`, `q_k = σ̂(k) ph(ξ_k)`; its Taylor coefficients are the `η_k`.  The body is the
function of the statement of `lemma7_3`, verbatim. -/
def tanTrigPhase (σ : ℝ → ℝ) (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) (z : ℂ) : ℂ :=
  Complex.tan (↑π / 4 * (fourierCoeffR σ 0 * ph ξ₀ +
    2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * ph (ξ k) * z ^ k))

/-! ### §2. Odd functions -/

/-- An odd function has vanishing even Taylor coefficients at `0`. -/
theorem taylorCoeff_eq_zero_of_odd {f : ℂ → ℂ} (hf : ∀ z, f (-z) = -f z) {k : ℕ}
    (hk : Even k) : taylorCoeff f k = 0 := by
  have h1 := iteratedDeriv_comp_neg k f 0
  have h2 : (fun x => f (-x)) = fun x => -f x := funext hf
  rw [h2, iteratedDeriv_fun_neg, neg_zero, hk.neg_one_pow, one_smul] at h1
  have : iteratedDeriv k f 0 = 0 := by linear_combination -h1 / 2
  simp [taylorCoeff, this]

/-- If `σ(t + π) = -σ(t)`, then the Herglotz integral `H_*` of `σ` is odd (TeX line 1403). -/
theorem herglotz_neg {σ : ℝ → ℝ} (hanti : ∀ t, σ (t + π) = -σ t) (z : ℂ) :
    herglotz σ (-z) = -herglotz σ z := by
  set F : ℂ → ℝ → ℂ := fun w t => (σ t : ℂ) * ((exp (↑t * I) + w) / (exp (↑t * I) - w)) with hF
  have hper : ∀ t, σ (t + 2 * π) = σ t := fun t => by
    have := hanti (t + π); rw [hanti t, neg_neg] at this; rw [← this]; ring_nf
  have h2 : Function.Periodic (F z) (2 * π) := fun t => by
    simp only [hF]
    rw [hper t]
    congr 2 <;> · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift : ∫ t in (0 : ℝ)..2 * π, F z t = ∫ t in (0 : ℝ)..2 * π, F z (t + π) := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π) π]
    simpa using h2.intervalIntegral_add_eq 0 π
  have hpt : ∀ t, F z (t + π) = -F (-z) t := fun t => by
    simp only [hF]
    rw [hanti t]
    have : exp (((t + π : ℝ) : ℂ) * I) = -exp (↑t * I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [this]
    have h3 : (-exp (↑t * I) + z) / (-exp (↑t * I) - z) =
        (exp (↑t * I) + -z) / (exp (↑t * I) - -z) := by
      rw [show -exp (↑t * I) + z = -(exp (↑t * I) + -z) by ring,
        show -exp (↑t * I) - z = -(exp (↑t * I) - -z) by ring, neg_div_neg_eq]
    rw [h3]; push_cast; ring
  have : herglotz σ z = -herglotz σ (-z) := by
    simp only [herglotz]
    change _ * ∫ t in (0 : ℝ)..2 * π, F z t = -(_ * ∫ t in (0 : ℝ)..2 * π, F (-z) t)
    rw [hshift]
    simp only [hpt, intervalIntegral.integral_neg]
    ring
  rw [this, neg_neg]

/-- If `σ(t + π) = -σ(t)`, then `G = tan(π H_*/4)` is odd. -/
theorem tanHerglotz_neg {σ : ℝ → ℝ} (hanti : ∀ t, σ (t + π) = -σ t) (z : ℂ) :
    tanHerglotz σ (-z) = -tanHerglotz σ z := by
  unfold tanHerglotz
  rw [herglotz_neg hanti, mul_neg, Complex.tan_neg]

/-- If `μ = 0` and `q_k = 0` for even `k`, then `b` is odd (TeX line 1413). -/
theorem tanTrigPhase_neg {σ : ℝ → ℝ} {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    (h0 : fourierCoeffR σ 0 * ph ξ₀ = 0)
    (hev : ∀ k ∈ Finset.Icc 1 d, Even k → fourierCoeffR σ k * ph (ξ k) = 0) (z : ℂ) :
    tanTrigPhase σ d ξ₀ ξ (-z) = -tanTrigPhase σ d ξ₀ ξ z := by
  unfold tanTrigPhase
  have hs : ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * ph (ξ k) * (-z) ^ k =
      -∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * ph (ξ k) * z ^ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases he : Even k
    · rw [hev k hk he]; simp
    · rw [(Nat.not_even_iff_odd.mp he).neg_pow]; ring
  rw [hs, h0, ← Complex.tan_neg]
  congr 1
  ring

/-! ### §3. Toeplitz rigidity -/

/-- The odd version (TeX lines 1423–1434: Lemma 7.6, domination and Lemma B.3): if the even
coefficients of `α` and `η` vanish, `|η_{2j+1}| ≤ α_{2j+1}`, `α_{2j+1} > 0` (`j ≤ m`),
`‖T_{2m+1}(η)‖ = 1` and `‖T_{2m+1}(α)‖ ≤ 1`, then `|η_{2j+1}| = α_{2j+1}`. -/
theorem norm_eq_of_opNorm_toeplitz_odd {m : ℕ} {α η : ℕ → ℂ}
    (hα0 : ∀ j ≤ m, α (2 * j) = 0) (hη0 : ∀ j ≤ m, η (2 * j) = 0)
    (hpos : ∀ j ≤ m, 0 < α (2 * j + 1))
    (hle : ∀ j ≤ m, (‖η (2 * j + 1)‖ : ℂ) ≤ α (2 * j + 1))
    (hη : opNorm (toeplitz (2 * m + 1) η) = 1) (hα : opNorm (toeplitz (2 * m + 1) α) ≤ 1)
    {j : ℕ} (hj : j ≤ m) : (‖η (2 * j + 1)‖ : ℂ) = α (2 * j + 1) := by
  rw [lemma7_6 hη0] at hη
  rw [lemma7_6 hα0] at hα
  have h1 := opNorm_toeplitz_le_of_norm_le (d := m) (c := fun k => η (2 * k + 1))
    (a := fun k => α (2 * k + 1)) hle
  exact norm_eq_of_opNorm_toeplitz_eq (a := fun k => α (2 * k + 1))
    (c := fun k => η (2 * k + 1)) hpos hle (le_antisymm (hα.trans hη.ge) h1) j hj

/-! ### §4. Bridges to §4 and Lemma 7.3 -/

/-- The domination `|η_k| ≤ α_k` of Lemma 4.6 in the form used for `tanTrigPhase`. -/
private theorem eta_le_alpha_aux {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {d : ℕ} (h0 : 0 ≤ fourierCoeffR σ 0)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    ∀ k ≤ d, (‖taylorCoeff (tanTrigPhase σ d ξ₀ ξ) k‖ : ℂ) ≤ taylorCoeff (tanHerglotz σ) k := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp h0
  have hr : fourierCoeffR σ 0 = ((fourierCoeffR σ 0).re : ℂ) :=
    Complex.ext (by simp) (by simp [← him])
  have hμr : (((fourierCoeffR σ 0).re * Real.sign ξ₀ : ℝ) : ℂ) = fourierCoeffR σ 0 * ph ξ₀ := by
    rw [ph_ofReal]; push_cast; rw [← hr]
  have hsign : |Real.sign ξ₀| ≤ 1 := by
    rcases lt_trichotomy ξ₀ 0 with h | h | h
    · simp [Real.sign_of_neg h]
    · simp [h]
    · simp [Real.sign_of_pos h]
  have hμ : ((|(fourierCoeffR σ 0).re * Real.sign ξ₀| : ℝ) : ℂ) ≤ fourierCoeffR σ 0 := by
    rw [Complex.le_def]
    refine ⟨?_, by simp [← him]⟩
    rw [Complex.ofReal_re, abs_mul, abs_of_nonneg hre]
    exact mul_le_of_le_one_right hre hsign
  have hq : ∀ k ∈ Finset.Icc 1 d, (‖fourierCoeffR σ k * ph (ξ k)‖ : ℂ) ≤ fourierCoeffR σ k := by
    intro k hk'
    obtain ⟨hre', him'⟩ := Complex.nonneg_iff.mp (hk k hk')
    have hkr : fourierCoeffR σ k = ((fourierCoeffR σ k).re : ℂ) :=
      Complex.ext (by simp) (by simp [← him'])
    rw [Complex.le_def]
    refine ⟨?_, by simp [← him']⟩
    rw [Complex.ofReal_re, norm_mul, hkr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hre', Complex.ofReal_re]
    exact mul_le_of_le_one_right hre' (norm_ph_le_one _)
  intro k hk'
  have := (lemma4_6 hσm hσ hμ hq k hk').2
  rw [hμr] at this
  exact this

/-- Lemmas 4.5, 4.6, 7.3 and Theorem 4.2 in the form used by Lemmas 7.5 and 7.7: under the
hypotheses of Lemma 7.3, `‖T_d(η)‖ = 1`, `‖T_d(α)‖ ≤ 1` and `|η_k| ≤ α_k` for `k ≤ d`. -/
theorem alpha_eta_of_equality {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ) (ξ : ℕ → ℂ)
    (hT : ∃ t, realTrig d ξ₀ ξ t ≠ 0)
    (heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| =
      (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖) :
    opNorm (toeplitz d (taylorCoeff (tanTrigPhase σ d ξ₀ ξ))) = 1 ∧
      opNorm (toeplitz d (taylorCoeff (tanHerglotz σ))) ≤ 1 ∧
      ∀ k ≤ d, (‖taylorCoeff (tanTrigPhase σ d ξ₀ ξ) k‖ : ℂ) ≤ taylorCoeff (tanHerglotz σ) k := by
  have hG := schurClass_tan_herglotz hσm hσ h0 h1
  refine ⟨lemma7_3 hσm hσ h0 h1 hk ξ₀ ξ hT heq,
    (theorem4_2 d _).mp ⟨tanHerglotz σ, hG, fun k _ => rfl⟩, ?_⟩
  exact eta_le_alpha_aux hσm hσ h0 hk ξ₀ ξ

/-- Positivity of the Taylor coefficients of `G` (TeX lines 1197 and 1430, a gap of the paper):
`α_k > 0` whenever `σ̂(k) > 0`, `k ≤ d`.  An alias of M08's `lemma4_6_pos` (same hypotheses;
`tanHerglotz σ` unfolds to M08's function). -/
theorem taylorCoeff_tanHerglotz_pos {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {d : ℕ} (h0 : 0 ≤ fourierCoeffR σ 0)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) {k : ℕ} (hkd : k ≤ d)
    (hpos : 0 < fourierCoeffR σ k) : 0 < taylorCoeff (tanHerglotz σ) k := by
  exact lemma4_6_pos hσm hσ h0 hk hkd hpos

/-- Taylor coefficients of the polynomial function `x + ∑_{i=1}^N c_i z^i`. -/
private theorem taylorCoeff_const_add_sum_pow (x : ℂ) (c : ℕ → ℂ) {N k : ℕ} (hk : k ≤ N) :
    taylorCoeff (fun z => x + ∑ i ∈ Finset.Icc 1 N, c i * z ^ i) k = if k = 0 then x else c k := by
  set P : ℂ[X] := C x + ∑ i ∈ Finset.Icc 1 N, C (c i) * X ^ i with hP
  have hF : (fun z => x + ∑ i ∈ Finset.Icc 1 N, c i * z ^ i) = fun z => P.eval z := by
    funext z; simp [hP, Polynomial.eval_finsetSum]
  have han : AnalyticAt ℂ (fun z => P.eval z) 0 := (AnalyticOnNhd.eval_polynomial P) 0 trivial
  rw [hF, (hasJet_iff_taylorCoeff han).mp (hasJet_polynomial P N) k hk]
  simp only [hP, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [Finset.sum_ite_eq]; simp [h0, Finset.mem_Icc]; omega

/-- The Taylor coefficients of `π H_* / 4` (Lemma 4.5; **bridge** to M08): `π σ̂(0)/4` and
`π σ̂(k)/2` for `k ≥ 1`. -/
theorem taylorCoeff_mul_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    (k : ℕ) :
    taylorCoeff (fun z => ↑π / 4 * herglotz σ z) k =
      if k = 0 then ↑π / 4 * fourierCoeffR σ 0 else ↑π / 2 * fourierCoeffR σ k := by
  simp only [taylorCoeff, iteratedDeriv_const_mul_field, mul_div_assoc]
  have := taylorCoeff_herglotz hσm hσ k
  simp only [taylorCoeff] at this
  rw [this]; split_ifs <;> ring

/-- Truncation (TeX lines 1221–1224 and 1442–1445, via Lemma B.2): for `k ≤ N`, `α_k` is the
`k`-th Taylor coefficient of `tan(x + ∑_{i=1}^N v_i z^i)`, `x = π σ̂(0)/4`, `v_i = π σ̂(i)/2`. -/
theorem taylorCoeff_tanHerglotz_eq {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {N : ℕ} (hk : ∀ k ∈ Finset.Icc 1 N, 0 ≤ fourierCoeffR σ k) {x : ℝ}
    (hx : π / 4 * (fourierCoeffR σ 0).re = x) {k : ℕ} (hkN : k ≤ N) :
    taylorCoeff (tanHerglotz σ) k =
      taylorCoeff (fun z => Complex.tan ((x : ℂ) +
        ∑ i ∈ Finset.Icc 1 N, ((π / 2 * (fourierCoeffR σ i).re : ℝ) : ℂ) * z ^ i)) k := by
  set F₁ : ℂ → ℂ := fun z => ↑π / 4 * herglotz σ z
  set F₂ : ℂ → ℂ := fun z => (x : ℂ) +
    ∑ i ∈ Finset.Icc 1 N, ((π / 2 * (fourierCoeffR σ i).re : ℝ) : ℂ) * z ^ i
  have h0r : fourierCoeffR σ 0 = ((fourierCoeffR σ 0).re : ℂ) := by
    rw [fourierCoeffR_zero]; simp
  have h₁ : AnalyticAt ℂ F₁ 0 :=
    analyticAt_const.mul ((differentiableOn_herglotz hσm hσ).analyticAt
      (Metric.ball_mem_nhds 0 one_pos))
  have h₂ : AnalyticAt ℂ F₂ 0 := by
    apply Differentiable.analyticAt; fun_prop
  have h : ∀ j ≤ N, taylorCoeff F₁ j = taylorCoeff F₂ j := by
    intro j hj
    rw [taylorCoeff_mul_herglotz hσm hσ, taylorCoeff_const_add_sum_pow _ _ hj]
    split_ifs with hj0
    · rw [← hx]; push_cast; rw [← h0r]
    · have hj' : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hj⟩
      obtain ⟨-, him⟩ := Complex.nonneg_iff.mp (hk j hj')
      have hjr : fourierCoeffR σ j = ((fourierCoeffR σ j).re : ℂ) :=
        Complex.ext (by simp) (by simp [him])
      push_cast; rw [← hjr]
  have hF10 : F₁ 0 = x := by
    simp only [F₁, herglotz_zero]; rw [← hx]; push_cast; rw [← h0r]
  have hψ : AnalyticAt ℂ Complex.tan (F₁ 0) := by
    rw [hF10]
    apply analyticAt_tan
    rw [← Complex.ofReal_cos]
    have hle : |(fourierCoeffR σ 0).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (norm_fourierCoeffR_le hσ 0)
    have : |x| < π / 2 := by
      rw [← hx, abs_mul, abs_of_pos (by positivity : (0:ℝ) < π / 4)]
      nlinarith [Real.pi_pos]
    exact_mod_cast (Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le x], by
      linarith [le_abs_self x]⟩).ne'
  exact lemmaB_2 (ψ := Complex.tan) h₁ h₂ h hψ k hkN

/-- `b` in the form `tan(x + ∑_{i=1}^d u_i z^i)` of Lemma 7.4, `u_i = π q_i / 2`, when
`π μ / 4 = x` is real. -/
theorem tanTrigPhase_eq {σ : ℝ → ℝ} {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ} {x : ℝ}
    (hx : (π : ℂ) / 4 * (fourierCoeffR σ 0 * ph ξ₀) = x) :
    tanTrigPhase σ d ξ₀ ξ = fun z => Complex.tan ((x : ℂ) +
      ∑ i ∈ Finset.Icc 1 d, (π / 2 * (fourierCoeffR σ i * ph (ξ i))) * z ^ i) := by
  funext z
  unfold tanTrigPhase
  congr 1
  rw [mul_add, hx, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### §5. From the phases to the zeros -/

/-- If `s` is real and `s ph(ξ) = s e`, then `Re(ξ conj(e s)) = Re(s) |ξ|`. -/
private theorem re_mul_conj_of_phase {ξ s e : ℂ} (hs : s.im = 0) (h : s * ph ξ = s * e) :
    (ξ * conj (e * s)).re = s.re * ‖ξ‖ := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · have he : ph ξ = e := mul_left_cancel₀ hs0 h
    have hsr : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [hs])
    rw [← he, map_mul, hsr, Complex.conj_ofReal, ← mul_assoc, mul_conj_ph]
    simp [mul_comm]

/-- The computation (7.18) / (7.25) (TeX lines 1234–1247 and 1455–1463): if the phases of the
`ξ_k` are `e^{ikθ}` (where `σ̂(k) ≠ 0`), `ξ₀ ≥ 0` and `T = realTrig d ξ₀ ξ` attains equality,
then `∫ T(t) σ(t + θ) dt = ∫ |T|`. -/
theorem integral_realTrig_mul_shift_eq {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσp : Function.Periodic σ (2 * π)) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    (hξ₀ : 0 ≤ ξ₀) (hreal : ∀ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).im = 0) {θ : ℝ}
    (hphase : ∀ k ∈ Finset.Icc 1 d,
      fourierCoeffR σ k * ph (ξ k) = fourierCoeffR σ k * exp ((k : ℂ) * θ * I))
    (heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| =
      (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖) :
    ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * σ (t + θ) =
      ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  have h1 := integral_realTrig_mul d ξ₀ ξ (σ := fun t => σ (t + θ)) (intervalIntegrable_of_abs_le
    (hσm.comp (measurable_add_const θ)) (fun t => hσ (t + θ)) 0 (2 * π))
  have h0 : fourierCoeffR (fun t => σ (t + θ)) 0 = fourierCoeffR σ 0 := by
    rw [fourierCoeffR_shift hσp θ 0]; simp
  have hk : ∀ k ∈ Finset.Icc 1 d,
      (ξ k * conj (fourierCoeffR (fun t => σ (t + θ)) k)).re = (fourierCoeffR σ k).re * ‖ξ k‖ := by
    intro k hk
    rw [fourierCoeffR_shift hσp θ k]
    push_cast
    exact re_mul_conj_of_phase (hreal k hk) (hphase k hk)
  rw [abs_of_nonneg hξ₀] at heq
  rw [h0, Finset.sum_congr rfl hk, mul_comm ξ₀, ← heq] at h1
  have h2π : (2 * π)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact mul_left_cancel₀ h2π h1

/-- Lemma B.5 for `g(t) = σ(t + θ)`: if `∫ T g = ∫ |T|` and `σ` jumps between `±1` at `s`, then
`T(s - θ) = 0` (TeX lines 1257 and 1477). -/
theorem realTrig_eq_zero_of_jump {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσp : Function.Periodic σ (2 * π)) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    {θ : ℝ} (hint : ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * σ (t + θ) =
      ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t|)
    {s δ ε : ℝ} (hδ : 0 < δ) (hε : ε = 1 ∨ ε = -1)
    (hleft : ∀ t ∈ Set.Ioo (s - δ) s, σ t = ε) (hright : ∀ t ∈ Set.Ioo s (s + δ), σ t = -ε) :
    realTrig d ξ₀ ξ (s - θ) = 0 := by
  have hg := hσm.comp (measurable_add_const θ)
  have hgp : Function.Periodic (fun t => σ (t + θ)) (2 * π) := fun t => by
    simpa [add_right_comm] using hσp (t + θ)
  have := (lemmaB_5 (g := fun t => σ (t + θ)) (continuous_realTrig d ξ₀ ξ)
    (periodic_realTrig d ξ₀ ξ) hg hgp (fun t => hσ (t + θ)) hint).2 (s - θ) δ hδ
  refine this ?_
  have hl : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (s - θ - δ) (s - θ))),
      σ (t + θ) = ε := by
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => hleft _ ?_
    constructor <;> linarith [ht.1, ht.2]
  have hr : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (s - θ) (s - θ + δ))),
      σ (t + θ) = -ε := by
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => hright _ ?_
    constructor <;> linarith [ht.1, ht.2]
  rcases hε with rfl | rfl
  · exact Or.inl ⟨hl, hr⟩
  · exact Or.inr ⟨hl, by simpa using hr⟩

/-! ### §6. From the zeros to the rotated Dirichlet kernel -/

/-- A nonzero `p` of degree at most `n` vanishing at `e^{i(2πj/(n+1) - θ)}`, `1 ≤ j ≤ n` (the
zeros of `D_n(e^{iθ} z)`), is `c D_n(e^{iθ} z)` with `c ≠ 0` (TeX lines 1261–1265 and
1484–1488). -/
theorem exists_eq_const_mul_dirichlet {n : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ n)
    (θ : ℝ) (hroot : ∀ j ∈ Finset.Icc 1 n,
      p.eval (exp (((2 * π * j / (n + 1) - θ : ℝ) : ℂ) * I)) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, p.eval z = c * (dirichlet n).eval (exp ((θ : ℂ) * I) * z) := by
  set f : Fin (n + 1) → ℂ := fun j => exp (((2 * π * ((j : ℕ) : ℝ) / (n + 1) - θ : ℝ) : ℂ) * I)
    with hf
  set q := (dirichlet n).comp (C (exp ((θ : ℂ) * I)) * X) with hq
  have hqe : ∀ z, q.eval z = (dirichlet n).eval (exp ((θ : ℂ) * I) * z) := fun z => by
    simp [hq, Polynomial.eval_comp]
  have hrot : ∀ j : Fin (n + 1), exp ((θ : ℂ) * I) * f j =
      exp (((2 * π * ((j : ℕ) : ℝ) / (n + 1) : ℝ) : ℂ) * I) := fun j => by
    simp only [hf]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hN : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  set c := p.eval (f 0) / ((n : ℂ) + 1) with hc
  have heval : ∀ j, p.eval (f j) = (C c * q).eval (f j) := by
    intro j
    rw [eval_mul, eval_C, hqe, hrot]
    by_cases hj : (j : ℕ) = 0
    · have : j = 0 := Fin.ext hj
      subst this
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, eval_dirichlet_one, hc]
      field_simp
    · rw [hroot j (Finset.mem_Icc.mpr ⟨by omega, by have := j.is_le; omega⟩),
        dirichlet_eval_exp_two_pi (by omega) (by have := j.is_le; omega), mul_zero]
  have hcard : max p.natDegree (C c * q).natDegree < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    have := (Polynomial.natDegree_C_mul_le c q).trans (natDegree_dirichlet_comp_le n _)
    omega
  have hpq := Polynomial.eq_of_natDegree_lt_card_of_eval_eq p (C c * q)
    (injective_exp_two_pi_mul_div n θ) heval hcard
  refine ⟨c, fun h0 => hp0 (by rw [hpq, h0, C_0, zero_mul]), fun z => ?_⟩
  rw [hpq, eval_mul, eval_C, hqe]

end WL1

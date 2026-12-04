/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Equality.Common

/-!
# M13, part 2. The even case: Lemma 7.5

Equality in Proposition 5.1 for `R = D_{2m}`, `m ≥ 1`, and a conjugate reciprocal `p` forces
`p = c D_{2m}(e^{iθ} z)` (blueprint M13, §8).  Throughout, `σ = sigmaEven m (dirichlet (2 * m))`
is the sign `σ_*` of (4.2), `ξ₀ = Re a_m`, `ξ_k = a_{m+k}` and `T = realTrig m ξ₀ ξ` is the
centred trigonometric polynomial (3.1) `e^{-imt} p(e^{it})`.

## Implementation notes

All proofs follow the blueprint (§13 recipes).  Added private helpers: `eq_ofReal_re_of_nonneg`,
`norm_mul_ph_le` (side facts of `even_phase`) and `even_integral_eq` (the transferred equality
`heq'` shared by `even_norm_eta_eq_alpha` and `even_roots`).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The sign `σ_*` of `D_{2m}` -/

/-- `σ̂_*(k) = β_{m+k}(D_{2m})` for `0 ≤ k ≤ m` ((4.3) with `R = D_{2m}`). -/
theorem fourierCoeffR_sigmaEven_dirichlet {m k : ℕ} (hk : k ≤ m) :
    fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k = beta (dirichlet (2 * m)) (m + k) := by
  exact fourierCoeffR_sigmaEven (natDegree_dirichlet_le _) (isRefPoly_dirichlet _).im_coeff
    (isRefPoly_dirichlet _).coeff_symm hk

/-- `σ̂_*(k) > 0` for `0 ≤ k ≤ m` (Lemma 7.1; TeX line 1192). -/
theorem fourierCoeffR_sigmaEven_dirichlet_pos {m k : ℕ} (hk : k ≤ m) :
    0 < fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k := by
  rw [fourierCoeffR_sigmaEven_dirichlet hk]
  exact lemma7_1_pos (by omega)

/-- `σ̂_*(0) = 1/(2m+1) < 1` for `m ≥ 1` (TeX line 1192). -/
theorem fourierCoeffR_sigmaEven_dirichlet_lt_one {m : ℕ} (hm : 1 ≤ m) :
    fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0 < 1 := by
  rw [fourierCoeffR_sigmaEven_zero (natDegree_dirichlet_le _) (isRefPoly_dirichlet _).im_coeff
    (isRefPoly_dirichlet _).coeff_symm, lemma7_1 (by omega : m ≤ 2 * m)]
  simp only [↓reduceIte]
  rw [← Complex.ofReal_one, Complex.real_lt_real]
  apply inv_lt_one_of_one_lt₀
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  linarith

/-! ### The centred polynomial `T` -/

/-- A nonnegative complex number is the coercion of its real part. -/
private theorem eq_ofReal_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [← (Complex.nonneg_iff.mp h).2])

/-- `‖s ph w‖ ≤ Re s` for `s ≥ 0`. -/
private theorem norm_mul_ph_le {s : ℂ} (hs : 0 ≤ s) (w : ℂ) : ‖s * ph w‖ ≤ s.re := by
  have hr := eq_ofReal_re_of_nonneg hs
  have hre := (Complex.nonneg_iff.mp hs).1
  have hn : ‖s‖ = s.re := by
    conv_lhs => rw [hr]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]
  rw [norm_mul, hn]
  exact mul_le_of_le_one_right hre (norm_ph_le_one _)


/-- The weighted sum of Proposition 5.1 in centred form (TeX lines 1182–1185):
`∑_j β_j |a_j| = σ̂_*(0)|a_m| + 2 ∑_{k=1}^m σ̂_*(k)|a_{m+k}|`. -/
theorem sum_beta_dirichlet_even {m : ℕ} {p : ℂ[X]} (hpc : conjRecip (2 * m) p = p) :
    ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖ =
      (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re * |(p.coeff m).re| +
        2 * ∑ k ∈ Finset.Icc 1 m,
          (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).re * ‖p.coeff (m + k)‖ := by
  exact sum_beta_mul_norm_eq_even (natDegree_dirichlet_le _) (isRefPoly_dirichlet _).im_coeff
    (isRefPoly_dirichlet _).coeff_symm hpc

/-- `T(t) = e^{-imt} p(e^{it})` (3.1). -/
theorem even_realTrig_eq {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) (t : ℝ) :
    ((realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t : ℝ) : ℂ) =
      exp (-((m : ℂ) * t * I)) * p.eval (exp ((t : ℂ) * I)) := by
  exact realTrig_centeredEven hp hpc t

/-- `‖T‖_{L¹} = ‖p‖_{L¹}` (3.2). -/
theorem even_integral_abs_realTrig {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t| =
      l1Norm p := by
  exact (l1Norm_eq_integral_abs_realTrig_even hp hpc).symm

/-- `T` is not identically zero when `p ≠ 0` (needed for Lemma 7.3; implicit in the paper). -/
theorem even_exists_realTrig_ne_zero {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p) :
    ∃ t, realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : l1Norm p = 0 := by
    rw [← even_integral_abs_realTrig hp hpc]
    simp [h]
  exact (l1Norm_pos hp0).ne' h0

/-! ### The proof of Lemma 7.5 -/

/-- Equality in Proposition 5.1 transferred to the centred polynomial `T` (8.5, 8.8). -/
private theorem even_integral_eq {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      |realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t| =
      (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re * |(p.coeff m).re| +
        2 * ∑ k ∈ Finset.Icc 1 m,
          (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).re * ‖p.coeff (m + k)‖ := by
  rw [even_integral_abs_realTrig hp hpc, heq, sum_beta_dirichlet_even hpc]


/-- The claim `|η_k| = α_k`, `0 ≤ k ≤ m` (7.16) (TeX lines 1206–1213). -/
theorem even_norm_eta_eq_alpha {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    {k : ℕ} (hk : k ≤ m) :
    (‖taylorCoeff (tanTrigPhase (sigmaEven m (dirichlet (2 * m))) m (p.coeff m).re
        (fun i => p.coeff (m + i))) k‖ : ℂ) =
      taylorCoeff (tanHerglotz (sigmaEven m (dirichlet (2 * m)))) k := by
  have hσm := measurable_sigmaEven m (dirichlet (2 * m))
  have hσ := abs_sigmaEven_le m (dirichlet (2 * m))
  have h0 := (fourierCoeffR_sigmaEven_dirichlet_pos (m := m) (Nat.zero_le m)).le
  have h1 := fourierCoeffR_sigmaEven_dirichlet_lt_one hm
  have hk' : ∀ k ∈ Finset.Icc 1 m, 0 ≤ fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k :=
    fun k hk => (fourierCoeffR_sigmaEven_dirichlet_pos (Finset.mem_Icc.mp hk).2).le
  have heq' := even_integral_eq hp hpc heq
  obtain ⟨hη, hα, hle⟩ := alpha_eta_of_equality hσm hσ h0 h1 hk' _ _
    (even_exists_realTrig_ne_zero hp0 hp hpc) heq'
  have hpos : ∀ j ≤ m, 0 < taylorCoeff (tanHerglotz (sigmaEven m (dirichlet (2 * m)))) j :=
    fun j hj => taylorCoeff_tanHerglotz_pos hσm hσ h0 hk' hj
      (fourierCoeffR_sigmaEven_dirichlet_pos hj)
  have hle' := opNorm_toeplitz_le_of_norm_le (d := m) hle
  exact norm_eq_of_opNorm_toeplitz_eq hpos hle (le_antisymm (hα.trans hη.ge) hle') k hk

/-- `a_m ≠ 0` (TeX line 1215). -/
theorem even_coeff_ne_zero {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖) :
    p.coeff m ≠ 0 := by
  intro ha
  have h := even_norm_eta_eq_alpha hm hp0 hp hpc heq (Nat.zero_le m)
  have hk' : ∀ k ∈ Finset.Icc 1 m, 0 ≤ fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k :=
    fun k hk => (fourierCoeffR_sigmaEven_dirichlet_pos (Finset.mem_Icc.mp hk).2).le
  have hpos := taylorCoeff_tanHerglotz_pos (measurable_sigmaEven m (dirichlet (2 * m)))
    (abs_sigmaEven_le m (dirichlet (2 * m)))
    (fourierCoeffR_sigmaEven_dirichlet_pos (m := m) (Nat.zero_le m)).le hk' (Nat.zero_le m)
    (fourierCoeffR_sigmaEven_dirichlet_pos (k := 0) (Nat.zero_le m))
  have hs : ∑ k ∈ Finset.Icc 1 m, fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k *
      ph (p.coeff (m + k)) * (0 : ℂ) ^ k = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero]
  have hT0 : tanTrigPhase (sigmaEven m (dirichlet (2 * m))) m (p.coeff m).re
      (fun i => p.coeff (m + i)) 0 = 0 := by
    unfold tanTrigPhase
    rw [hs]
    simp [ha]
  rw [taylorCoeff_zero, hT0, taylorCoeff_zero] at h
  rw [taylorCoeff_zero] at hpos
  simp only [norm_zero, Complex.ofReal_zero] at h
  rw [← h] at hpos
  exact lt_irrefl _ hpos

/-- The phases (7.17) (TeX lines 1217–1232): if moreover `a_m > 0`, then
`σ̂_*(k) ph(a_{m+k}) = σ̂_*(k) e^{ikθ}`, `1 ≤ k ≤ m`, for some `θ` (Lemma 7.4). -/
theorem even_phase {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    (hpos : 0 < (p.coeff m).re) :
    ∃ θ : ℝ, ∀ k ∈ Finset.Icc 1 m,
      fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * ph (p.coeff (m + k)) =
        fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * exp ((k : ℂ) * θ * I) := by
  have hσm := measurable_sigmaEven m (dirichlet (2 * m))
  have hσ := abs_sigmaEven_le m (dirichlet (2 * m))
  have hk' : ∀ k ∈ Finset.Icc 1 m, 0 ≤ fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k :=
    fun k hk => (fourierCoeffR_sigmaEven_dirichlet_pos (Finset.mem_Icc.mp hk).2).le
  have h0pos : 0 < fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0 :=
    fourierCoeffR_sigmaEven_dirichlet_pos (k := 0) (Nat.zero_le m)
  have hr0 := eq_ofReal_re_of_nonneg h0pos.le
  have hre0 : 0 < (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re :=
    (Complex.pos_iff.mp h0pos).1
  have hre1 : (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re ≤ 1 :=
    (Complex.re_le_norm _).trans (norm_fourierCoeffR_le hσ 0)
  obtain ⟨x, hxd⟩ : ∃ x : ℝ,
      x = π / 4 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re := ⟨_, rfl⟩
  have hxpos : 0 < x := by rw [hxd]; positivity
  have hxlt : x < π / 2 := by rw [hxd]; nlinarith [Real.pi_pos]
  have hxB : (π : ℂ) / 4 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0 *
      ph ((p.coeff m).re : ℂ)) = (x : ℂ) := by
    rw [hxd, ph_ofReal, Real.sign_of_pos hpos]
    push_cast
    rw [← hr0]
    ring
  have huv : ∀ k ∈ Finset.Icc 1 m, ‖(π : ℂ) / 2 *
      (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * ph (p.coeff (m + k)))‖ ≤
        π / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).re := by
    intro k hk
    rw [norm_mul, show ‖(π : ℂ) / 2‖ = π / 2 by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp]
    exact mul_le_mul_of_nonneg_left (norm_mul_ph_le (hk' k hk) _) (by positivity)
  have hv1 : 0 < π / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) ((1 : ℕ) : ℤ)).re := by
    have := (Complex.pos_iff.mp (fourierCoeffR_sigmaEven_dirichlet_pos (k := 1) hm)).1
    positivity
  obtain ⟨θ, hθ⟩ := lemma7_4 (N := m) (x := x)
    (u := fun i => (π : ℂ) / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) i *
      ph (p.coeff (m + i))))
    (v := fun i => π / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) i).re)
    hxpos.le hxlt huv hv1 (fun h => absurd h hxpos.ne') (by
      intro k hk
      rw [← tanTrigPhase_eq (d := m) (ξ := fun i => p.coeff (m + i)) hxB,
        ← taylorCoeff_tanHerglotz_eq hσm hσ hk' hxd.symm (Finset.mem_Icc.mp hk).2]
      exact even_norm_eta_eq_alpha hm hp0 hp hpc heq (Finset.mem_Icc.mp hk).2)
  refine ⟨θ, fun k hk => ?_⟩
  have hrk := eq_ofReal_re_of_nonneg (hk' k hk)
  apply mul_left_cancel₀ (show (π : ℂ) / 2 ≠ 0 by simp [Real.pi_ne_zero])
  rw [hθ k hk]
  push_cast
  rw [← hrk]
  ring

/-- The zeros (TeX lines 1234–1260): with the phases of `even_phase`, `p` vanishes at
`e^{i(2πj/(2m+1) - θ)}`, `1 ≤ j ≤ 2m`. -/
theorem even_roots {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    (hpos : 0 ≤ (p.coeff m).re) {θ : ℝ}
    (hθ : ∀ k ∈ Finset.Icc 1 m,
      fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * ph (p.coeff (m + k)) =
        fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * exp ((k : ℂ) * θ * I))
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (2 * m)) :
    p.eval (exp (((2 * π * j / ((2 * m : ℕ) + 1) - θ : ℝ) : ℂ) * I)) = 0 := by
  have hσm := measurable_sigmaEven m (dirichlet (2 * m))
  have hσ := abs_sigmaEven_le m (dirichlet (2 * m))
  have hk' : ∀ k ∈ Finset.Icc 1 m, 0 ≤ fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k :=
    fun k hk => (fourierCoeffR_sigmaEven_dirichlet_pos (Finset.mem_Icc.mp hk).2).le
  have hreal : ∀ k ∈ Finset.Icc 1 m,
      (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).im = 0 :=
    fun k hk => (Complex.nonneg_iff.mp (hk' k hk)).2.symm
  have hint := integral_realTrig_mul_shift_eq hσm (sigmaEven_periodic _ _) hσ hpos hreal hθ
    (even_integral_eq hp hpc heq)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
  have hi : i < 2 * m := by have := (Finset.mem_Icc.mp hj).2; omega
  have hz := realTrig_eq_zero_of_jump (measurable_sigmaEven _ _) (sigmaEven_periodic _ _)
    (abs_sigmaEven_le _ _) hint (by positivity) (neg_one_pow_eq_or ℝ i)
    (sigmaEven_dirichlet_jump hi).1 (sigmaEven_dirichlet_jump hi).2
  have := even_realTrig_eq hp hpc (2 * π * (i + 1) / (2 * m + 1) - θ)
  rw [hz, Complex.ofReal_zero] at this
  have h2 := (mul_eq_zero.mp this.symm).resolve_left (Complex.exp_ne_zero _)
  convert h2 using 4
  push_cast
  ring

/-- Lemma 7.5 when `a_m > 0` (the paper's normalization, TeX line 1215). -/
theorem lemma7_5_of_pos {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    (hpos : 0 < (p.coeff m).re) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m)).eval (exp (↑θ * I) * z) := by
  obtain ⟨θ, hθ⟩ := even_phase hm hp0 hp hpc heq hpos
  obtain ⟨c, hc, h⟩ := exists_eq_const_mul_dirichlet hp0 hp θ
    (fun j hj => even_roots hp hpc heq hpos.le hθ hj)
  exact ⟨c, hc, θ, h⟩

/-- **Lemma 7.5** (p. 17): a nonzero conjugate reciprocal `p` of degree at most `2m`, `m ≥ 1`,
attaining equality in Proposition 5.1 for `R = D_{2m}` is `c D_{2m}(e^{iθ} z)`, `c ≠ 0`. -/
theorem lemma7_5 {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m)).eval (exp (↑θ * I) * z) := by
  have hre : (p.coeff m).im = 0 := by
    have := coeff_reflect_of_conjRecip_eq hpc (j := m) (by omega)
    rw [show 2 * m - m = m by omega] at this
    exact Complex.conj_eq_iff_im.mp this.symm
  rcases lt_trichotomy (p.coeff m).re 0 with h | h | h
  · have hpc' : conjRecip (2 * m) (-p) = -p := by
      have := conjRecip_C_mul (2 * m) (-1) p
      simpa [hpc] using this
    obtain ⟨c, hc, θ, hθ⟩ := lemma7_5_of_pos hm (neg_ne_zero.mpr hp0)
      (by rwa [Polynomial.natDegree_neg]) hpc' (by simpa [l1Norm_neg] using heq)
      (by simpa using h)
    refine ⟨-c, neg_ne_zero.mpr hc, θ, fun z => ?_⟩
    have := hθ z
    simp only [Polynomial.eval_neg] at this
    linear_combination -this
  · exact absurd (Complex.ext h hre) (even_coeff_ne_zero hm hp0 hp hpc heq)
  · exact lemma7_5_of_pos hm hp0 hp hpc heq h

end WL1

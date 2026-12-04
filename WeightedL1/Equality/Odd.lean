/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Equality.Common

/-!
# M13, part 3. The odd case: Lemma 7.7

Equality in Proposition 5.1 for `R = D_n`, `n = 2m + 1`, and a conjugate reciprocal `p` forces
`p = c D_n(e^{iθ} z)` (blueprint M13, §9).  Throughout, `σ = sigmaOdd (2 * m + 1)
(dirichlet (2 * m + 1))` is the sign `σ_n` of (5.4), `ξ_k = a_{m+1+⌊k/2⌋}` for odd `k` and
`ξ_k = 0` for even `k` (so that `ξ_{2ℓ+1} = a_{m+1+ℓ}`), and `T = realTrig (2 * m + 1) 0 ξ` is
`V(t) = e^{-int} p(e^{2it})` of (5.2).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The sign `σ_n` of `D_n` -/

/-- The coefficient function `ξ` of the odd case is M09's `oddCoeff (2m+1) p`
(`(2m + 1 + k)/2 = m + 1 + ⌊k/2⌋` for odd `k`). -/
private theorem oddCoeff_eq (m : ℕ) (p : ℂ[X]) :
    oddCoeff (2 * m + 1) p = fun i => if Even i then 0 else p.coeff (m + 1 + i / 2) := by
  funext i
  unfold oddCoeff
  by_cases he : Even i
  · simp [he, Nat.not_odd_iff_even.mpr he]
  · have ho : Odd i := Nat.not_even_iff_odd.mp he
    rw [ite_eq_left ho, ite_eq_right he]
    congr 1
    obtain ⟨l, rfl⟩ := ho
    omega

/-- `σ̂_n(k) = β_{(n+k)/2}(D_n)` for odd `k ≤ n` and `0` for even `k ≤ n` ((5.7) with
`R = D_n`, `(n + k)/2 = m + 1 + ⌊k/2⌋`). -/
theorem fourierCoeffR_sigmaOdd_dirichlet {m k : ℕ} (hk : k ≤ 2 * m + 1) :
    fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k =
      if Even k then 0 else beta (dirichlet (2 * m + 1)) (m + 1 + k / 2) := by
  rw [fourierCoeffR_sigmaOdd (odd_two_mul_add_one m) (natDegree_dirichlet_le _)
    (isRefPoly_dirichlet _).im_coeff (isRefPoly_dirichlet _).coeff_symm hk]
  by_cases he : Even k
  · simp [he, Nat.not_odd_iff_even.mpr he]
  · have ho : Odd k := Nat.not_even_iff_odd.mp he
    rw [ite_eq_left ho, ite_eq_right he]
    congr 1
    obtain ⟨l, rfl⟩ := ho
    omega

/-- `σ̂_n(k) ≥ 0` for `0 ≤ k ≤ n`. -/
theorem fourierCoeffR_sigmaOdd_dirichlet_nonneg {m k : ℕ} (hk : k ≤ 2 * m + 1) :
    0 ≤ fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k := by
  rw [fourierCoeffR_sigmaOdd_dirichlet hk]
  split_ifs
  · exact le_rfl
  · exact (lemma7_1_pos (by omega)).le

/-- `σ̂_n(2ℓ+1) = β_{m+1+ℓ}(D_n) > 0` for `ℓ ≤ m`. -/
theorem fourierCoeffR_sigmaOdd_dirichlet_odd_pos {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    0 < fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) ((2 * ℓ + 1 : ℕ) : ℤ) := by
  have hk : 2 * ℓ + 1 ≤ 2 * m + 1 := by omega
  have hne : ¬ Even (2 * ℓ + 1) := Nat.not_even_two_mul_add_one ℓ
  have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
  rw [fourierCoeffR_sigmaOdd_dirichlet hk]
  simp only [hne, ↓reduceIte, hdiv]
  exact lemma7_1_pos (by omega)

/-! ### The polynomial `T = V` -/

/-- The weighted sum of Proposition 5.1 in the odd centred form (TeX lines 1418–1421):
`∑_j β_j |a_j| = 2 ∑_{k=1}^n σ̂_n(k) |ξ_k|`. -/
theorem sum_beta_dirichlet_odd {m : ℕ} {p : ℂ[X]} (hpc : conjRecip (2 * m + 1) p = p) :
    ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖ =
      2 * ∑ k ∈ Finset.Icc 1 (2 * m + 1),
        (fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k).re *
          ‖if Even k then 0 else p.coeff (m + 1 + k / 2)‖ := by
  have := sum_beta_mul_norm_eq_odd (odd_two_mul_add_one m) (natDegree_dirichlet_le _)
    (isRefPoly_dirichlet _).im_coeff (isRefPoly_dirichlet _).coeff_symm hpc
  rw [oddCoeff_eq] at this
  simpa using this

/-- `T(t) = e^{-int} p(e^{2it})` (5.2). -/
theorem odd_realTrig_eq {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p) (t : ℝ) :
    ((realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t : ℝ) :
        ℂ) =
      exp (-(((2 * m + 1 : ℕ) : ℂ) * t * I)) * p.eval (exp (2 * (t : ℂ) * I)) := by
  rw [← oddCoeff_eq]
  exact realTrig_centeredOdd (odd_two_mul_add_one m) hp hpc t

/-- `‖T‖_{L¹} = ‖p‖_{L¹}` (5.3). -/
theorem odd_integral_abs_realTrig {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        |realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t| =
      l1Norm p := by
  rw [← oddCoeff_eq]
  exact (l1Norm_eq_integral_abs_realTrig_odd (odd_two_mul_add_one m) hp hpc).symm

/-- `T` is not identically zero when `p ≠ 0` (needed for Lemma 7.3; implicit in the paper). -/
theorem odd_exists_realTrig_ne_zero {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m + 1) (hpc : conjRecip (2 * m + 1) p = p) :
    ∃ t, realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t ≠ 0 := by
  by_contra hcon
  have hcon' : ∀ t, realTrig (2 * m + 1) 0
      (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t = 0 :=
    fun t => by_contra fun h => hcon ⟨t, h⟩
  have h := odd_integral_abs_realTrig hp hpc
  simp only [hcon', abs_zero, intervalIntegral.integral_zero, mul_zero] at h
  exact (l1Norm_pos hp0).ne h

/-- Nonnegativity of the Fourier coefficients of `σ_n`, in the form used by Lemma 7.3. -/
private theorem odd_hkn {m : ℕ} : ∀ k ∈ Finset.Icc 1 (2 * m + 1),
    0 ≤ fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k :=
  fun _ hk => fourierCoeffR_sigmaOdd_dirichlet_nonneg (Finset.mem_Icc.mp hk).2

/-- A nonnegative complex number is its real part. -/
private theorem ofReal_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp h).2)

/-- The norm of a nonnegative complex number is its real part. -/
private theorem norm_eq_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  conv_lhs => rw [← ofReal_re_of_nonneg h]
  rw [Complex.norm_real, Real.norm_of_nonneg (Complex.nonneg_iff.mp h).1]

/-- `σ̂_n(0) = 0`. -/
private theorem fourierCoeffR_sigma_zero {m : ℕ} :
    fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) 0 = 0 := by
  have := fourierCoeffR_sigmaOdd_dirichlet (m := m) (k := 0) (Nat.zero_le _)
  simpa using this

/-- The equality in the form used by Lemma 7.3. -/
private theorem odd_heq_trig {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        |realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t| =
      (fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) 0).re * |(0 : ℝ)| +
        2 * ∑ k ∈ Finset.Icc 1 (2 * m + 1),
          (fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k).re *
            ‖if Even k then 0 else p.coeff (m + 1 + k / 2)‖ := by
  rw [odd_integral_abs_realTrig hp hpc, heq, sum_beta_dirichlet_odd hpc, abs_zero, mul_zero,
    zero_add]

/-! ### The proof of Lemma 7.7 -/

/-- The claim `|η_k| = α_k`, `1 ≤ k ≤ n` (7.23) (TeX lines 1418–1434), and also for even `k`
(both sides vanish), as needed by Lemma 7.4. -/
theorem odd_norm_eta_eq_alpha {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m + 1) (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖)
    {k : ℕ} (hk : k ≤ 2 * m + 1) :
    (‖taylorCoeff (tanTrigPhase (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) (2 * m + 1) 0
        (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2))) k‖ : ℂ) =
      taylorCoeff (tanHerglotz (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1)))) k := by
  have hσm := measurable_sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))
  have hσ := abs_sigmaOdd_le (2 * m + 1) (dirichlet (2 * m + 1))
  have hσ0 := fourierCoeffR_sigma_zero (m := m)
  have h0 : 0 ≤ fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) 0 :=
    hσ0 ▸ le_rfl
  have h1 : fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) 0 < 1 :=
    hσ0 ▸ zero_lt_one
  have hkn := odd_hkn (m := m)
  obtain ⟨hη, hα, hle⟩ := alpha_eta_of_equality hσm hσ h0 h1 hkn 0 _
    (odd_exists_realTrig_ne_zero hp0 hp hpc) (odd_heq_trig hp hpc heq)
  have hα0 : ∀ k, Even k →
      taylorCoeff (tanHerglotz (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1)))) k = 0 :=
    fun k hk => taylorCoeff_eq_zero_of_odd
      (tanHerglotz_neg (sigmaOdd_antiperiodic (odd_two_mul_add_one m) _)) hk
  have hη0 : ∀ k, Even k → taylorCoeff (tanTrigPhase
      (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) (2 * m + 1) 0
      (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2))) k = 0 := by
    intro k hk'
    refine taylorCoeff_eq_zero_of_odd (tanTrigPhase_neg ?_ ?_) hk'
    · rw [hσ0, zero_mul]
    · intro j hj he
      rw [fourierCoeffR_sigmaOdd_dirichlet (Finset.mem_Icc.mp hj).2]
      simp [he]
  by_cases he : Even k
  · rw [hη0 k he, hα0 k he]; simp
  · obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hjm : j ≤ m := by omega
    exact norm_eq_of_opNorm_toeplitz_odd (fun j _ => hα0 _ (even_two_mul j))
      (fun j _ => hη0 _ (even_two_mul j))
      (fun j hj => taylorCoeff_tanHerglotz_pos hσm hσ h0 hkn
        (by omega : 2 * j + 1 ≤ 2 * m + 1)
        (fourierCoeffR_sigmaOdd_dirichlet_odd_pos hj))
      (fun j hj => hle _ (by omega)) hη hα hjm

/-- The phases (7.24) (TeX lines 1436–1453): `σ̂_n(k) ph(ξ_k) = σ̂_n(k) e^{ikτ}`, `1 ≤ k ≤ n`,
for some `τ` (Lemma 7.4 with `x = 0`). -/
theorem odd_phase {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖) :
    ∃ τ : ℝ, ∀ k ∈ Finset.Icc 1 (2 * m + 1),
      fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          ph (if Even k then 0 else p.coeff (m + 1 + k / 2)) =
        fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          exp ((k : ℂ) * τ * I) := by
  have hσm := measurable_sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))
  have hσ := abs_sigmaOdd_le (2 * m + 1) (dirichlet (2 * m + 1))
  have hσ0 := fourierCoeffR_sigma_zero (m := m)
  have hkn := odd_hkn (m := m)
  have hπ : (π : ℂ) / 2 ≠ 0 := by
    have := Real.pi_pos
    exact div_ne_zero (by exact_mod_cast this.ne') two_ne_zero
  have hv1 : 0 < π / 2 * (fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) 1).re := by
    have h := fourierCoeffR_sigmaOdd_dirichlet_odd_pos (m := m) (Nat.zero_le m)
    have h1 := (Complex.pos_iff.mp (by simpa using h)).1
    positivity
  obtain ⟨τ, hτ⟩ := lemma7_4 (N := 2 * m + 1) (x := 0)
    (u := fun i => (π : ℂ) / 2 * (fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) i *
      ph (if Even i then 0 else p.coeff (m + 1 + i / 2))))
    (v := fun i => π / 2 *
      (fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) i).re)
    le_rfl Real.pi_div_two_pos (by
      intro k hk
      have hre0 := (Complex.nonneg_iff.mp (hkn k hk)).1
      have hπn : ‖(π : ℂ) / 2‖ = π / 2 := by simp
      rw [norm_mul, norm_mul, norm_eq_re_of_nonneg (hkn k hk), hπn]
      have := norm_ph_le_one (if Even k then 0 else p.coeff (m + 1 + k / 2))
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hre0) (sub_nonneg.2 this)]) hv1
    (by
      intro _ k hk he
      rw [fourierCoeffR_sigmaOdd_dirichlet (Finset.mem_Icc.mp hk).2]
      simp [he]) (by
      intro k hk
      have hk2 := (Finset.mem_Icc.mp hk).2
      rw [← tanTrigPhase_eq (d := 2 * m + 1) (x := 0)
          (ξ := fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) (by rw [hσ0]; simp),
        ← taylorCoeff_tanHerglotz_eq hσm hσ hkn (by rw [hσ0]; simp) hk2]
      exact odd_norm_eta_eq_alpha hp0 hp hpc heq hk2)
  refine ⟨τ, fun k hk => ?_⟩
  have h := hτ k hk
  beta_reduce at h
  push_cast at h
  rw [ofReal_re_of_nonneg (hkn k hk)] at h
  exact mul_left_cancel₀ hπ (h.trans (by ring))

/-- The zeros (TeX lines 1455–1482): with the phases of `odd_phase`, `p` vanishes at
`e^{i(2πj/(n+1) - 2τ)}`, `1 ≤ j ≤ n` (only the sign changes of `σ_n` in `(0, π)` are used). -/
theorem odd_roots {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖)
    {τ : ℝ}
    (hτ : ∀ k ∈ Finset.Icc 1 (2 * m + 1),
      fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          ph (if Even k then 0 else p.coeff (m + 1 + k / 2)) =
        fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          exp ((k : ℂ) * τ * I))
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (2 * m + 1)) :
    p.eval (exp (((2 * π * j / ((2 * m + 1 : ℕ) + 1) - 2 * τ : ℝ) : ℂ) * I)) = 0 := by
  have hσm := measurable_sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))
  have hσ := abs_sigmaOdd_le (2 * m + 1) (dirichlet (2 * m + 1))
  have hint := integral_realTrig_mul_shift_eq hσm (sigmaOdd_periodic _ _) hσ (le_refl 0)
    (fun k hk => ((Complex.nonneg_iff.mp (odd_hkn k hk)).2).symm) hτ (odd_heq_trig hp hpc heq)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
  have hi : i < 2 * m + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
  obtain ⟨hl, hr⟩ := sigmaOdd_dirichlet_jump hi
  have hn1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) + 1 := by positivity
  have hz := realTrig_eq_zero_of_jump hσm (sigmaOdd_periodic _ _) hσ hint
    (s := π * (i + 1) / (((2 * m + 1 : ℕ) : ℝ) + 1)) (div_pos Real.pi_pos hn1)
    (neg_one_pow_eq_or ℝ i) hl hr
  have h2 := odd_realTrig_eq hp hpc (π * (i + 1) / (((2 * m + 1 : ℕ) : ℝ) + 1) - τ)
  rw [hz, Complex.ofReal_zero] at h2
  have h3 := (mul_eq_zero.mp h2.symm).resolve_left (Complex.exp_ne_zero _)
  convert h3 using 3
  push_cast
  ring

/-- **Lemma 7.7** (p. 20): a nonzero conjugate reciprocal `p` of odd degree bound `n = 2m + 1`
attaining equality in Proposition 5.1 for `R = D_n` is `c D_n(e^{iθ} z)`, `c ≠ 0`. -/
theorem lemma7_7 {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m + 1)).eval (exp (↑θ * I) * z) := by
  obtain ⟨τ, hτ⟩ := odd_phase hp0 hp hpc heq
  obtain ⟨c, hc, h⟩ := exists_eq_const_mul_dirichlet hp0 hp (2 * τ)
    (fun j hj => odd_roots hp hpc heq hτ hj)
  exact ⟨c, hc, 2 * τ, h⟩

end WL1

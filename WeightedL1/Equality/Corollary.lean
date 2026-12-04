/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Equality.Even
public import WeightedL1.Equality.Odd

/-!
# M13, part 4. Corollary 1.2

The equality case and the uniqueness statement of Corollary 1.2 (blueprint M13, §10; TeX lines
1495–1616).  The inequality (1.4) is `corollary7_2` (M11).  With `|a_j| ≥ 1`, equality
`‖p‖_{L¹} = ‖D_n‖_{L¹}` forces `|a_j| = 1` and equality in (1.3); then every `Q_θ` attains
equality in Proposition 5.1 (`l1Norm_Qθ_eq_weightedCoeff_of_eq`, M10: the defect `E(θ)` vanishes);
at the `θ₀` killing the constant coefficient of `Q_{θ₀}`, Lemmas 7.5/7.7 force `Q_{θ₀} = 0`, i.e.
`p^* = -e^{-iθ₀} p` (`conjRecip_eq_of_Qθ_eq_zero`, M10), and Lemmas 7.5/7.7 applied to `λ p`,
`λ² = -e^{-iθ₀}`, conclude.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### Preliminaries -/

/-- Equality in (1.4) forces `|a_j| = 1` (7.26) and equality in (1.3) (7.27)
(TeX lines 1502–1511). -/
theorem norm_coeff_eq_one_of_l1Norm_eq {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) (h : l1Norm p = l1Norm (dirichlet n)) :
    (∀ j ≤ n, ‖p.coeff j‖ = 1) ∧
      l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖ := by
  have hb : ∀ j ≤ n, 0 < (beta (dirichlet n) j).re := fun j hj => re_beta_dirichlet_pos hj
  have hS := l1Norm_dirichlet_eq_sum n
  have h1 : ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re ≤
      ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖ :=
    Finset.sum_le_sum fun j hj => le_mul_of_one_le_right
      (hb j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).le
      (ha j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  have h2 := sum_beta_dirichlet_mul_le hp
  have hW : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖ := by
    linarith
  have hz : ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * (‖p.coeff j‖ - 1) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith
  have hnn : ∀ j ∈ Finset.range (n + 1), 0 ≤ (beta (dirichlet n) j).re * (‖p.coeff j‖ - 1) :=
    fun j hj => mul_nonneg (hb j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).le
      (sub_nonneg.2 (ha j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))
  refine ⟨fun j hj => ?_, hW⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz j (Finset.mem_range.2 (by omega))
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (hb j hj).ne'
  · linarith

/-- Lemmas 7.5 and 7.7 together: for `n ≥ 1`, a nonzero conjugate reciprocal `p` attaining
equality in Proposition 5.1 for `R = D_n` is `c D_n(e^{iθ} z)`, `c ≠ 0`. -/
theorem eq_const_mul_dirichlet_of_conjRecip {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet n).eval (exp ((θ : ℂ) * I) * z) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact lemma7_5 (by omega) hp0 hp hpc heq
  · exact lemma7_7 hp0 hp hpc heq

/-! ### The vanishing `Q_{θ₀} = 0` -/

/-- `Q_{θ₀} = 0` for `e^{iθ₀} = -a_0 / conj(a_n)` (TeX lines 1557–1572, with `j = 0`). -/
theorem exists_Qθ_eq_zero {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (h1 : ∀ j ≤ n, ‖p.coeff j‖ = 1)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∃ θ₀ : ℝ, Qθ n p θ₀ = 0 := by
  have hn0 : ‖p.coeff n‖ = 1 := h1 n le_rfl
  have hw : ‖-p.coeff 0 / conj (p.coeff n)‖ = 1 := by
    rw [norm_div, norm_neg, Complex.norm_conj, h1 0 (Nat.zero_le n), hn0, div_one]
  have hexp : exp ((Complex.arg (-p.coeff 0 / conj (p.coeff n)) : ℂ) * I) =
      -p.coeff 0 / conj (p.coeff n) := by
    have := Complex.norm_mul_exp_arg_mul_I (-p.coeff 0 / conj (p.coeff n))
    rwa [hw, Complex.ofReal_one, one_mul] at this
  have hcn : conj (p.coeff n) ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [Complex.norm_conj, hn0, norm_zero] at this
    exact one_ne_zero this
  refine ⟨Complex.arg (-p.coeff 0 / conj (p.coeff n)), ?_⟩
  by_contra hQ
  have hE := l1Norm_Qθ_eq_weightedCoeff_of_eq (isRefPoly_dirichlet n)
    (fun j hj => (lemma7_1_pos hj).le) hp heq (Complex.arg (-p.coeff 0 / conj (p.coeff n)))
  obtain ⟨c, hc, τ, hz⟩ := eq_const_mul_dirichlet_of_conjRecip hn hQ (natDegree_Qθ_le hp _)
    (conjRecip_Qθ hp _) hE
  have h0 := hz 0
  rw [mul_zero, eval_dirichlet_zero, mul_one, ← Polynomial.coeff_zero_eq_eval_zero,
    coeff_Qθ_eq_mul n p _ (Nat.zero_le n), hexp, Nat.sub_zero] at h0
  apply hc
  rw [← h0]
  field_simp
  ring

/-- With `λ = e^{i(π - θ₀)/2}` (so `λ² = -e^{-iθ₀}`), `λ p` is conjugate reciprocal
(TeX lines 1579–1584). -/
theorem conjRecip_rotate_of_Qθ_eq_zero {n : ℕ} {p : ℂ[X]} {θ₀ : ℝ} (h : Qθ n p θ₀ = 0) :
    conjRecip n (C (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) * p) =
      C (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) * p := by
  have h1 : conj (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) = exp (-((((π - θ₀) / 2 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_conj]; simp [map_ofNat]
  have h2 : -exp (-((θ₀ : ℂ) * I)) = exp (↑π * I) * exp (-((θ₀ : ℂ) * I)) := by
    rw [Complex.exp_pi_mul_I]; ring
  have hlam : conj (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) * -exp (-((θ₀ : ℂ) * I)) =
      exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I) := by
    rw [h1, h2, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [conjRecip_C_mul, conjRecip_eq_of_Qθ_eq_zero h, ← mul_assoc, ← Polynomial.C_mul, hlam]

/-! ### Corollary 1.2 -/

/-- If `p(z) = c D_n(e^{iτ} z)` and `|a_0| = 1`, then `|c| = 1` (TeX line 1597). -/
theorem exists_unimodular_of_eval_eq {n : ℕ} {p : ℂ[X]} {c : ℂ} {τ : ℝ}
    (h0 : ‖p.coeff 0‖ = 1)
    (h : ∀ z, p.eval z = c * (dirichlet n).eval (exp ((τ : ℂ) * I) * z)) :
    ∃ γ : ℝ, ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet n).eval (exp ((τ : ℂ) * I) * z) := by
  have hc : ‖c‖ = 1 := by
    have h' := h 0
    rw [mul_zero, eval_dirichlet_zero, mul_one, ← Polynomial.coeff_zero_eq_eval_zero] at h'
    rw [← h']
    exact h0
  refine ⟨Complex.arg c, fun z => ?_⟩
  have he : exp ((Complex.arg c : ℂ) * I) = c := by
    have := Complex.norm_mul_exp_arg_mul_I c
    rwa [hc, Complex.ofReal_one, one_mul] at this
  rw [he]
  exact h z

/-- The forward direction of the equality case for `n = 0`. -/
theorem corollary1_2_forward_zero {p : ℂ[X]} (hp : p.natDegree ≤ 0) (h1 : ‖p.coeff 0‖ = 1) :
    ∃ γ τ : ℝ, ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet 0).eval (exp ((τ : ℂ) * I) * z) := by
  have hp' := Polynomial.eq_C_of_natDegree_le_zero hp
  refine ⟨Complex.arg (p.coeff 0), 0, fun z => ?_⟩
  have hev : p.eval z = p.coeff 0 := by
    conv_lhs => rw [hp']
    simp
  have he : exp ((Complex.arg (p.coeff 0) : ℂ) * I) = p.coeff 0 := by
    have := Complex.norm_mul_exp_arg_mul_I (p.coeff 0)
    rwa [h1, Complex.ofReal_one, one_mul] at this
  rw [hev, he]
  simp [eval_dirichlet]

/-- The forward direction of the equality case for `n ≥ 1` (TeX lines 1502–1600). -/
theorem corollary1_2_forward_of_pos {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (h1 : ∀ j ≤ n, ‖p.coeff j‖ = 1)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∃ γ τ : ℝ, ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet n).eval (exp ((τ : ℂ) * I) * z) := by
  obtain ⟨θ₀, hQ⟩ := exists_Qθ_eq_zero hn hp h1 heq
  set lam : ℂ := exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I) with hlam
  have hlam1 : ‖lam‖ = 1 := by rw [hlam]; exact Complex.norm_exp_ofReal_mul_I _
  have hlam0 : lam ≠ 0 := Complex.exp_ne_zero _
  have hp0 : p ≠ 0 := by
    intro h
    have := h1 0 (Nat.zero_le n)
    rw [h, Polynomial.coeff_zero, norm_zero] at this
    exact zero_ne_one this
  have hq0 : C lam * p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hlam0) hp0
  have hqdeg : (C lam * p).natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hp
  have hqeq : l1Norm (C lam * p) =
      ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖(C lam * p).coeff j‖ := by
    rw [l1Norm_C_mul, hlam1, one_mul, heq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul, norm_mul, hlam1, one_mul]
  obtain ⟨c, _, τ, hτ⟩ := eq_const_mul_dirichlet_of_conjRecip hn hq0 hqdeg
    (conjRecip_rotate_of_Qθ_eq_zero hQ) hqeq
  obtain ⟨γ, hγ⟩ := exists_unimodular_of_eval_eq (h1 0 (Nat.zero_le n)) (c := lam⁻¹ * c)
    (τ := τ) (n := n) fun z => by
      have := hτ z
      rw [Polynomial.eval_mul, Polynomial.eval_C] at this
      rw [mul_assoc, ← this, ← mul_assoc, inv_mul_cancel₀ hlam0, one_mul]
  exact ⟨γ, τ, hγ⟩

/-- **Corollary 1.2** (p. 2), equality case: if `|a_j| ≥ 1` for `0 ≤ j ≤ n`, then
`‖p‖_{L¹} = ‖D_n‖_{L¹}` if and only if `p(z) = e^{iγ} D_n(e^{iτ} z)` for some `γ, τ ∈ ℝ`. -/
theorem corollary1_2_eq_iff {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) :
    l1Norm p = l1Norm (dirichlet n) ↔
      ∃ γ τ : ℝ, ∀ z, p.eval z = exp (↑γ * I) * (dirichlet n).eval (exp (↑τ * I) * z) := by
  constructor
  · intro h
    obtain ⟨h1, heq⟩ := norm_coeff_eq_one_of_l1Norm_eq hp ha h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact corollary1_2_forward_zero hp (h1 0 le_rfl)
    · exact corollary1_2_forward_of_pos hn hp h1 heq
  · rintro ⟨γ, τ, h⟩
    rw [l1Norm_eq_of_eval_eq h, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- If `p(z) = e^{iγ} D_n(e^{iτ} z)`, `n ≥ 1` and `a_0 = a_1 = 1`, then `p = D_n`
(TeX lines 1608–1615). -/
theorem eq_dirichlet_of_eval_eq {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} {γ τ : ℝ}
    (h : ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet n).eval (exp ((τ : ℂ) * I) * z))
    (h0 : p.coeff 0 = 1) (h1 : p.coeff 1 = 1) : p = dirichlet n := by
  have hp : p = C (exp ((γ : ℂ) * I)) * (dirichlet n).comp (C (exp ((τ : ℂ) * I)) * X) := by
    apply Polynomial.funext
    intro z
    simp [h z]
  have e0 : p.coeff 0 = exp ((γ : ℂ) * I) := by
    rw [hp, Polynomial.coeff_C_mul, coeff_dirichlet_comp]
    simp
  have e1 : p.coeff 1 = exp ((γ : ℂ) * I) * exp ((τ : ℂ) * I) := by
    rw [hp, Polynomial.coeff_C_mul, coeff_dirichlet_comp]
    simp [hn]
  have hγ : exp ((γ : ℂ) * I) = 1 := by rw [← e0]; exact h0
  have hτ : exp ((τ : ℂ) * I) = 1 := by
    rw [h1, hγ, one_mul] at e1
    exact e1.symm
  rw [hp, hγ, hτ]
  simp

/-- **Corollary 1.2** (p. 2), uniqueness: for `n ≥ 1`, if `|a_j| ≥ 1` and `a_0 = a_1 = 1`, the
Dirichlet kernel is the only minimizer. -/
theorem corollary1_2_unique {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) (h0 : p.coeff 0 = 1) (h1 : p.coeff 1 = 1) :
    l1Norm p = l1Norm (dirichlet n) ↔ p = dirichlet n := by
  constructor
  · intro h
    obtain ⟨γ, τ, hz⟩ := (corollary1_2_eq_iff hp ha).mp h
    exact eq_dirichlet_of_eval_eq hn hz h0 h1
  · rintro rfl; rfl

end WL1

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Defs

/-!
# M03 (part 1). The Euclidean operator norm of a square matrix

General facts about `opNorm A = ‖Matrix.toEuclideanCLM A‖` for `A : Matrix ι ι ℂ`, all stated
with plain vectors `x : ι → ℂ` and sums of squares `∑ i, ‖x i‖ ^ 2` (no `WithLp` in statements):

* the characterization `opNorm A ≤ M ↔ ∀ x, ∑ ‖(A x)_i‖² ≤ M² ∑ ‖x_i‖²`;
* homogeneity `opNorm (r • A) = ‖r‖ * opNorm A`;
* entrywise domination: `|B_ij| ≤ A_ij` (`ComplexOrder`) gives `opNorm B ≤ opNorm A`;
* the matrix Möbius lemma: `Y (1 + ā X) = X + a`, `‖X‖ ≤ 1`, `|a| ≤ 1` give `‖Y‖ ≤ 1`;
* existence of a maximizing unit vector and the eigenvector identity `A*Ay = ‖A‖² y` for a
  maximizer `y` (used in Lemma B.3).

See `blueprint/M03_Toeplitz.md`, §§1–3.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder Matrix

namespace WL1

variable {ι : Type*} [Fintype ι]

/-! ### Coordinates -/

/-- The squared Euclidean norm of `WithLp.toLp 2 x` is `∑ i, ‖x i‖ ^ 2`. -/
theorem norm_toLp_sq (x : ι → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

/-- If `|B_ij| ≤ A_ij` for all `i, j` (so that `A` is real and nonnegative), then
`|(B x)_i| ≤ ∑_j A_ij |x_j|`. -/
theorem norm_mulVec_le_sum_of_norm_le {A B : Matrix ι ι ℂ}
    (h : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j) (x : ι → ℂ) (i : ι) :
    ‖(B *ᵥ x) i‖ ≤ ∑ j, (A i j).re * ‖x j‖ := by
  have hre : ∀ j, ‖B i j‖ ≤ (A i j).re := fun j => by
    simpa using (Complex.le_def.1 (h i j)).1
  change ‖∑ j, B i j * x j‖ ≤ _
  calc ‖∑ j, B i j * x j‖ ≤ ∑ j, ‖B i j * x j‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hre j) (norm_nonneg _)

/-- For a matrix with real entries, `A |x|` is the real vector `(∑_j A_ij |x_j|)_i`. -/
theorem mulVec_ofReal_norm {A : Matrix ι ι ℂ} (h : ∀ i j, (A i j).im = 0) (x : ι → ℂ)
    (i : ι) :
    (A *ᵥ fun j => (‖x j‖ : ℂ)) i = ((∑ j, (A i j).re * ‖x j‖ : ℝ) : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (h i j))]

variable [DecidableEq ι]

/-! ### Sums of squares and the operator norm -/

/-- The operator norm is nonnegative. -/
theorem opNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ opNorm A := by
  exact norm_nonneg _

/-- `‖A x‖² ≤ ‖A‖² ‖x‖²`, with squared Euclidean norms written as sums. -/
theorem sum_norm_sq_mulVec_le (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ opNorm A ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 x)
  rw [Matrix.toEuclideanCLM_toLp] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, norm_toLp_sq, norm_toLp_sq] at h2
  exact h2

/-- If `‖A x‖² ≤ M² ‖x‖²` for every `x`, then `‖A‖ ≤ M`. -/
theorem opNorm_le_of_sum_norm_sq_le {A : Matrix ι ι ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖x i‖ ^ 2) :
    opNorm A ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  have hv := h v.ofLp
  rw [← norm_toLp_sq, ← norm_toLp_sq, ← Matrix.toEuclideanCLM_toLp, WithLp.toLp_ofLp,
    ← mul_pow] at hv
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) two_ne_zero).1 hv

/-- The operator norm in terms of sums of squares. -/
theorem opNorm_le_iff {A : Matrix ι ι ℂ} {M : ℝ} (hM : 0 ≤ M) :
    opNorm A ≤ M ↔ ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  refine ⟨fun hA x => ?_, opNorm_le_of_sum_norm_sq_le hM⟩
  calc ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ opNorm A ^ 2 * ∑ i, ‖x i‖ ^ 2 := sum_norm_sq_mulVec_le A x
    _ ≤ M ^ 2 * ∑ i, ‖x i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg A) hA 2)
        (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- `A` is a contraction iff `‖A x‖² ≤ ‖x‖²` for every `x`. -/
theorem opNorm_le_one_iff {A : Matrix ι ι ℂ} :
    opNorm A ≤ 1 ↔ ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
  rw [opNorm_le_iff zero_le_one]
  simp only [one_pow, one_mul]

/-- Homogeneity of the operator norm. -/
theorem opNorm_smul (r : ℂ) (A : Matrix ι ι ℂ) : opNorm (r • A) = ‖r‖ * opNorm A := by
  unfold opNorm
  rw [map_smul, norm_smul]

/-! ### Entrywise domination -/

/-- **Entrywise domination**: if `|B_ij| ≤ A_ij` for all `i, j`, then `‖B‖ ≤ ‖A‖`
(the argument of the paper, lines 346–362). -/
theorem opNorm_le_of_norm_le {A B : Matrix ι ι ℂ} (h : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j) :
    opNorm B ≤ opNorm A := by
  refine opNorm_le_of_sum_norm_sq_le (opNorm_nonneg A) fun x => ?_
  set y : ι → ℂ := fun j => (‖x j‖ : ℂ) with hy
  have hAim : ∀ i j, (A i j).im = 0 := fun i j => by
    simpa using (Complex.le_def.1 (h i j)).2.symm
  have hre : ∀ i j, ‖B i j‖ ≤ (A i j).re := fun i j => by
    simpa using (Complex.le_def.1 (h i j)).1
  have hs : ∀ i, 0 ≤ ∑ j, (A i j).re * ‖x j‖ := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg ((norm_nonneg _).trans (hre i j)) (norm_nonneg _)
  have hAy : ∀ i, ‖(A *ᵥ y) i‖ = ∑ j, (A i j).re * ‖x j‖ := fun i => by
    rw [hy, mulVec_ofReal_norm hAim x i, Complex.norm_of_nonneg (hs i)]
  calc ∑ i, ‖(B *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖(A *ᵥ y) i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hAy i]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le_sum_of_norm_le h x i) 2
    _ ≤ opNorm A ^ 2 * ∑ i, ‖y i‖ ^ 2 := sum_norm_sq_mulVec_le A y
    _ = opNorm A ^ 2 * ∑ i, ‖x i‖ ^ 2 := by simp [hy]

/-! ### Möbius transforms of contractions -/

/-- The scalar identity behind the Möbius lemma:
`|u + ā v|² - |v + a u|² = (1 - |a|²)(|u|² - |v|²)`. -/
theorem norm_sq_add_conj_mul_sub_norm_sq (u v a : ℂ) :
    ‖u + conj a * v‖ ^ 2 - ‖v + a * u‖ ^ 2 = (1 - ‖a‖ ^ 2) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- `1 + ā w ≠ 0` for `|a| < 1`, `|w| ≤ 1`. -/
theorem one_add_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + conj a * w ≠ 0 := by
  intro h
  have h1 : conj a * w = -1 := by linear_combination h
  have h2 : (1 : ℝ) = ‖a‖ * ‖w‖ := by
    have := congrArg norm h1
    simpa [norm_mul] using this.symm
  have := mul_le_of_le_one_right (norm_nonneg a) hw
  linarith

/-- `1 - ā w ≠ 0` for `|a| < 1`, `|w| ≤ 1`. -/
theorem one_sub_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - conj a * w ≠ 0 := by
  intro h
  have h1 : conj a * w = 1 := by linear_combination -h
  have h2 : (1 : ℝ) = ‖a‖ * ‖w‖ := by
    have := congrArg norm h1
    simpa [norm_mul] using this.symm
  have := mul_le_of_le_one_right (norm_nonneg a) hw
  linarith

/-- **Möbius lemma for matrices**: if `X` is a contraction, `|a| ≤ 1`, `1 + ā X` has a right
inverse `W` and `Y (1 + ā X) = X + a`, then `Y` is a contraction. -/
theorem opNorm_le_one_of_mul_eq {X Y W : Matrix ι ι ℂ} {a : ℂ} (ha : ‖a‖ ≤ 1)
    (hX : opNorm X ≤ 1) (hW : (1 + conj a • X) * W = 1) (hY : Y * (1 + conj a • X) = X + a • 1) :
    opNorm Y ≤ 1 := by
  refine opNorm_le_one_iff.2 fun x => ?_
  set u := W *ᵥ x with hu
  set v := X *ᵥ u
  have hx : ∀ i, x i = u i + conj a * v i := fun i => by
    have h1 : x = (1 + conj a • X) *ᵥ u := by
      rw [hu, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
    rw [h1, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rfl
  have hYx : ∀ i, (Y *ᵥ x) i = v i + a * u i := fun i => by
    have h1 : Y *ᵥ x = (X + a • 1) *ᵥ u := by
      rw [← hY, ← Matrix.mulVec_mulVec]
      congr 1
      rw [hu, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
    rw [h1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have key : ∑ i, ‖x i‖ ^ 2 - ∑ i, ‖(Y *ᵥ x) i‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (∑ i, ‖u i‖ ^ 2 - ∑ i, ‖v i‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx i, hYx i]
    exact norm_sq_add_conj_mul_sub_norm_sq (u i) (v i) a
  have h1 : 0 ≤ 1 - ‖a‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg a) ha)
  have h2 : ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 := opNorm_le_one_iff.1 hX u
  have := mul_nonneg h1 (sub_nonneg.2 h2)
  linarith

/-! ### Maximizers and the eigenvector identity -/

/-- In finite dimension the operator norm is attained at a unit vector. -/
theorem exists_sum_norm_sq_eq_one_and_eq_opNorm [Nonempty ι] (A : Matrix ι ι ℂ) :
    ∃ x : ι → ℂ, ∑ i, ‖x i‖ ^ 2 = 1 ∧ ∑ i, ‖(A *ᵥ x) i‖ ^ 2 = opNorm A ^ 2 := by
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  set S := Metric.sphere (0 : EuclideanSpace ℂ ι) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hne : S.Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨v, hv, hmax⟩ := hS.exists_isMaxOn hne (continuous_norm.comp T.continuous).continuousOn
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  have hle : ‖T‖ ≤ ‖T v‖ := by
    refine T.opNorm_le_bound (norm_nonneg _) fun w => ?_
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      set u := ((‖w‖⁻¹ : ℝ) : ℂ) • w
      have hu : u ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
          inv_mul_cancel₀ hwn]
      have hTw : T w = (‖w‖ : ℂ) • T u := by
        rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hwn, Complex.ofReal_one,
          one_smul]
      have := hmax hu
      simp only [Set.mem_ofPred_eq, Function.comp_apply] at this
      rw [hTw, norm_smul, Complex.norm_real, norm_norm]
      nlinarith [norm_nonneg w]
  have hge : ‖T v‖ ≤ ‖T‖ := by simpa [hv1] using T.le_opNorm v
  refine ⟨v.ofLp, ?_, ?_⟩
  · rw [← EuclideanSpace.norm_sq_eq, hv1, one_pow]
  · have : T v = WithLp.toLp 2 (A *ᵥ v.ofLp) := by
      rw [← Matrix.toEuclideanCLM_toLp, WithLp.toLp_ofLp]
    rw [← norm_toLp_sq, ← this, le_antisymm hge hle]
    rfl

/-- A vector at which a bounded operator on a Hilbert space attains its norm is an eigenvector
of `T* T` for the eigenvalue `‖T‖²`:
`‖T*Ty - ‖T‖²y‖² ≤ ‖T‖²(‖T‖²‖y‖² - ‖Ty‖²) = 0` (a short route to line 1858; NOTEBOOK C-10). -/
theorem adjoint_apply_apply_eq_of_norm_apply_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) {y : E}
    (hy : ‖T y‖ = ‖T‖ * ‖y‖) :
    ContinuousLinearMap.adjoint T (T y) = ((‖T‖ ^ 2 : ℝ) : ℂ) • y := by
  set N := ‖T‖
  have hw : ‖ContinuousLinearMap.adjoint T (T y)‖ ≤ N * (N * ‖y‖) := by
    calc ‖ContinuousLinearMap.adjoint T (T y)‖ ≤ ‖ContinuousLinearMap.adjoint T‖ * ‖T y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = N * (N * ‖y‖) := by
        rw [LinearIsometryEquiv.norm_map, hy]
  have hw2 : ‖ContinuousLinearMap.adjoint T (T y)‖ ^ 2 ≤ N ^ 4 * ‖y‖ ^ 2 := by
    calc ‖ContinuousLinearMap.adjoint T (T y)‖ ^ 2 ≤ (N * (N * ‖y‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw 2
      _ = N ^ 4 * ‖y‖ ^ 2 := by ring
  have hin : RCLike.re (inner ℂ (ContinuousLinearMap.adjoint T (T y))
      (((N ^ 2 : ℝ) : ℂ) • y)) = N ^ 4 * ‖y‖ ^ 2 := by
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    rw [hy]
    simp only [RCLike.re_to_complex]
    simp [pow_two, Complex.mul_re]
    ring
  have hz : ‖((N ^ 2 : ℝ) : ℂ) • y‖ ^ 2 = N ^ 4 * ‖y‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg N)]
    ring
  have hsub := norm_sub_sq (𝕜 := ℂ) (ContinuousLinearMap.adjoint T (T y))
    (((N ^ 2 : ℝ) : ℂ) • y)
  rw [hin, hz] at hsub
  have h0 : ‖ContinuousLinearMap.adjoint T (T y) - ((N ^ 2 : ℝ) : ℂ) • y‖ ^ 2 ≤ 0 := by
    linarith
  have h1 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h0 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 h1)

/-- Matrix form of `adjoint_apply_apply_eq_of_norm_apply_eq`: if `‖A y‖ = ‖A‖ ‖y‖`, then
`Aᴴ A y = ‖A‖² y`. -/
theorem conjTranspose_mulVec_mulVec_eq (A : Matrix ι ι ℂ) {y : ι → ℂ}
    (hy : ∑ i, ‖(A *ᵥ y) i‖ ^ 2 = opNorm A ^ 2 * ∑ i, ‖y i‖ ^ 2) :
    Aᴴ *ᵥ (A *ᵥ y) = ((opNorm A ^ 2 : ℝ) : ℂ) • y := by
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A with hT
  set y' : EuclideanSpace ℂ ι := WithLp.toLp 2 y with hy'
  have hTy : T y' = WithLp.toLp 2 (A *ᵥ y) := by
    rw [hT, hy', Matrix.toEuclideanCLM_toLp]
  have hnorm : ‖T y'‖ = ‖T‖ * ‖y'‖ := by
    have h2 : ‖T y'‖ ^ 2 = (‖T‖ * ‖y'‖) ^ 2 := by
      rw [hTy, mul_pow, hy', norm_toLp_sq, norm_toLp_sq]
      exact hy
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h2
  have h3 := adjoint_apply_apply_eq_of_norm_apply_eq T hnorm
  have hadj : ContinuousLinearMap.adjoint T = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Aᴴ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hT, ← map_star, Matrix.star_eq_conjTranspose]
  rw [hTy, hadj, Matrix.toEuclideanCLM_toLp] at h3
  have h4 : (WithLp.toLp 2 (Aᴴ *ᵥ (A *ᵥ y)) : EuclideanSpace ℂ ι) =
      WithLp.toLp 2 (((opNorm A ^ 2 : ℝ) : ℂ) • y) := by
    rw [h3, hy', WithLp.toLp_smul]
    rfl
  exact WithLp.toLp_injective 2 h4

end WL1

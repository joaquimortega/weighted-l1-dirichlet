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
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by sorry

/-- If `|B_ij| ≤ A_ij` for all `i, j` (so that `A` is real and nonnegative), then
`|(B x)_i| ≤ ∑_j A_ij |x_j|`. -/
theorem norm_mulVec_le_sum_of_norm_le {A B : Matrix ι ι ℂ}
    (h : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j) (x : ι → ℂ) (i : ι) :
    ‖(B *ᵥ x) i‖ ≤ ∑ j, (A i j).re * ‖x j‖ := by sorry

/-- For a matrix with real entries, `A |x|` is the real vector `(∑_j A_ij |x_j|)_i`. -/
theorem mulVec_ofReal_norm {A : Matrix ι ι ℂ} (h : ∀ i j, (A i j).im = 0) (x : ι → ℂ)
    (i : ι) :
    (A *ᵥ fun j => (‖x j‖ : ℂ)) i = ((∑ j, (A i j).re * ‖x j‖ : ℝ) : ℂ) := by sorry

variable [DecidableEq ι]

/-! ### Sums of squares and the operator norm -/

/-- The operator norm is nonnegative. -/
theorem opNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ opNorm A := by sorry

/-- `‖A x‖² ≤ ‖A‖² ‖x‖²`, with squared Euclidean norms written as sums. -/
theorem sum_norm_sq_mulVec_le (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ opNorm A ^ 2 * ∑ i, ‖x i‖ ^ 2 := by sorry

/-- If `‖A x‖² ≤ M² ‖x‖²` for every `x`, then `‖A‖ ≤ M`. -/
theorem opNorm_le_of_sum_norm_sq_le {A : Matrix ι ι ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖x i‖ ^ 2) :
    opNorm A ≤ M := by sorry

/-- The operator norm in terms of sums of squares. -/
theorem opNorm_le_iff {A : Matrix ι ι ℂ} {M : ℝ} (hM : 0 ≤ M) :
    opNorm A ≤ M ↔ ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖x i‖ ^ 2 := by sorry

/-- `A` is a contraction iff `‖A x‖² ≤ ‖x‖²` for every `x`. -/
theorem opNorm_le_one_iff {A : Matrix ι ι ℂ} :
    opNorm A ≤ 1 ↔ ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by sorry

/-- Homogeneity of the operator norm. -/
theorem opNorm_smul (r : ℂ) (A : Matrix ι ι ℂ) : opNorm (r • A) = ‖r‖ * opNorm A := by sorry

/-! ### Entrywise domination -/

/-- **Entrywise domination**: if `|B_ij| ≤ A_ij` for all `i, j`, then `‖B‖ ≤ ‖A‖`
(the argument of the paper, lines 346–362). -/
theorem opNorm_le_of_norm_le {A B : Matrix ι ι ℂ} (h : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j) :
    opNorm B ≤ opNorm A := by sorry

/-! ### Möbius transforms of contractions -/

/-- The scalar identity behind the Möbius lemma:
`|u + ā v|² - |v + a u|² = (1 - |a|²)(|u|² - |v|²)`. -/
theorem norm_sq_add_conj_mul_sub_norm_sq (u v a : ℂ) :
    ‖u + conj a * v‖ ^ 2 - ‖v + a * u‖ ^ 2 = (1 - ‖a‖ ^ 2) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by sorry

/-- `1 + ā w ≠ 0` for `|a| < 1`, `|w| ≤ 1`. -/
theorem one_add_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + conj a * w ≠ 0 := by sorry

/-- `1 - ā w ≠ 0` for `|a| < 1`, `|w| ≤ 1`. -/
theorem one_sub_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - conj a * w ≠ 0 := by sorry

/-- **Möbius lemma for matrices**: if `X` is a contraction, `|a| ≤ 1`, `1 + ā X` has a right
inverse `W` and `Y (1 + ā X) = X + a`, then `Y` is a contraction. -/
theorem opNorm_le_one_of_mul_eq {X Y W : Matrix ι ι ℂ} {a : ℂ} (ha : ‖a‖ ≤ 1)
    (hX : opNorm X ≤ 1) (hW : (1 + conj a • X) * W = 1) (hY : Y * (1 + conj a • X) = X + a • 1) :
    opNorm Y ≤ 1 := by sorry

/-! ### Maximizers and the eigenvector identity -/

/-- In finite dimension the operator norm is attained at a unit vector. -/
theorem exists_sum_norm_sq_eq_one_and_eq_opNorm [Nonempty ι] (A : Matrix ι ι ℂ) :
    ∃ x : ι → ℂ, ∑ i, ‖x i‖ ^ 2 = 1 ∧ ∑ i, ‖(A *ᵥ x) i‖ ^ 2 = opNorm A ^ 2 := by sorry

/-- A vector at which a bounded operator on a Hilbert space attains its norm is an eigenvector
of `T* T` for the eigenvalue `‖T‖²`:
`‖T*Ty - ‖T‖²y‖² ≤ ‖T‖²(‖T‖²‖y‖² - ‖Ty‖²) = 0` (a short route to line 1858; NOTEBOOK C-10). -/
theorem adjoint_apply_apply_eq_of_norm_apply_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) {y : E}
    (hy : ‖T y‖ = ‖T‖ * ‖y‖) :
    ContinuousLinearMap.adjoint T (T y) = ((‖T‖ ^ 2 : ℝ) : ℂ) • y := by sorry

/-- Matrix form of `adjoint_apply_apply_eq_of_norm_apply_eq`: if `‖A y‖ = ‖A‖ ‖y‖`, then
`Aᴴ A y = ‖A‖² y`. -/
theorem conjTranspose_mulVec_mulVec_eq (A : Matrix ι ι ℂ) {y : ι → ℂ}
    (hy : ∑ i, ‖(A *ᵥ y) i‖ ^ 2 = opNorm A ^ 2 * ∑ i, ‖y i‖ ^ 2) :
    Aᴴ *ᵥ (A *ᵥ y) = ((opNorm A ^ 2 : ℝ) : ℂ) • y := by sorry

end WL1

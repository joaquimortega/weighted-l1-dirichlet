/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Defs
public import WeightedL1.Toeplitz.OpNorm
public import WeightedL1.Toeplitz.Basic

/-!
# M03. Lower triangular Toeplitz matrices

Toeplitz matrices of power series, contractions, Lemmas B.3 and 7.6 (blueprint M03).

The general operator-norm facts are in `WeightedL1.Toeplitz.OpNorm`, the algebra and norm
estimates of Toeplitz matrices in `WeightedL1.Toeplitz.Basic`.  This file proves the equality
case of entrywise domination (Lemma B.3, with its Toeplitz form
`norm_eq_of_opNorm_toeplitz_eq`) and the parity reduction (Lemma 7.6).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder Matrix

namespace WL1

/-! ### Lemma B.3 -/

/-- Equality in a weighted triangle inequality: if `‖∑_j b_j x_j‖ = ∑_j a_j ‖x_j‖`, `‖b_j‖ ≤ a_j`
and every `x_j ≠ 0`, then `‖b_j‖ = a_j` for every `j`. -/
theorem norm_eq_of_norm_sum_mul_eq {κ : Type*} [Fintype κ] {b x : κ → ℂ} {a : κ → ℝ}
    (hb : ∀ j, ‖b j‖ ≤ a j) (hx : ∀ j, 0 < ‖x j‖)
    (h : ‖∑ j, b j * x j‖ = ∑ j, a j * ‖x j‖) : ∀ j, ‖b j‖ = a j := by sorry

/-- First half of Lemma B.3 (lines 1838–1856): if `|B_ij| ≤ A_ij`, `‖A‖ = ‖B‖` and `x` is a unit
vector at which `B` attains its norm, then with `y = |x|` all the inequalities
`|(Bx)_i| ≤ ∑_j A_ij |x_j| = (Ay)_i` are equalities, and `A` attains its norm at `y`. -/
theorem norm_mulVec_eq_sum_of_opNorm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hdom : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j) (hnorm : opNorm A = opNorm B)
    {x : ι → ℂ} (hx1 : ∑ i, ‖x i‖ ^ 2 = 1) (hxB : ∑ i, ‖(B *ᵥ x) i‖ ^ 2 = opNorm B ^ 2) :
    (∀ i, ‖(B *ᵥ x) i‖ = ∑ j, (A i j).re * ‖x j‖) ∧
      ∑ i, ‖(A *ᵥ fun j => (‖x j‖ : ℂ)) i‖ ^ 2 =
        opNorm A ^ 2 * ∑ i, ‖(‖x i‖ : ℂ)‖ ^ 2 := by sorry

/-- Positivity (lines 1861–1872): for a lower triangular `A` with positive entries on and below
the diagonal and a nonzero `y ≥ 0`, every coordinate of `Aᴴ A y` is positive. -/
theorem conjTranspose_mulVec_mulVec_pos {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hA : ∀ i j, j ≤ i → 0 < A i j) (hAu : ∀ i j, i < j → A i j = 0) {y : Fin (d + 1) → ℂ}
    (hy : ∀ j, 0 ≤ y j) (hy0 : y ≠ 0) (i : Fin (d + 1)) :
    0 < (Aᴴ *ᵥ (A *ᵥ y)) i := by sorry

/-- **Lemma B.3** (p. 27): if `A, B` are lower triangular, `A_{ij} > 0` and `|B_{ij}| ≤ A_{ij}`
for `j ≤ i`, and `‖A‖ = ‖B‖`, then `|B_{ij}| = A_{ij}` for `j ≤ i`. -/
theorem lemmaB_3 {d : ℕ} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hA : ∀ i j, j ≤ i → 0 < A i j) (hAu : ∀ i j, i < j → A i j = 0)
    (hBu : ∀ i j, i < j → B i j = 0) (hBA : ∀ i j, j ≤ i → (‖B i j‖ : ℂ) ≤ A i j)
    (hnorm : opNorm A = opNorm B) :
    ∀ i j, j ≤ i → (‖B i j‖ : ℂ) = A i j := by sorry

/-- Lemma B.3 for Toeplitz matrices: if `0 < a_k`, `|c_k| ≤ a_k` for `k ≤ d` and
`‖T_d(a)‖ = ‖T_d(c)‖`, then `|c_k| = a_k` for `k ≤ d`. -/
theorem norm_eq_of_opNorm_toeplitz_eq {d : ℕ} {a c : ℕ → ℂ} (ha : ∀ k ≤ d, 0 < a k)
    (hca : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ a k) (h : opNorm (toeplitz d a) = opNorm (toeplitz d c)) :
    ∀ k ≤ d, (‖c k‖ : ℂ) = a k := by sorry

/-! ### Lemma 7.6 -/

/-- Splitting a sum over `range (2n)` into even and odd indices. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ r ∈ Finset.range n, (f (2 * r) + f (2 * r + 1)) := by
  sorry

/-- `tconv c x i = 0` if `c_k = 0` for `k ≤ i`. -/
theorem tconv_eq_zero_of_left {c : ℕ → ℂ} {i : ℕ} (hc : ∀ k ≤ i, c k = 0) (x : ℕ → ℂ) :
    tconv c x i = 0 := by sorry

/-- `tconv c x i = 0` if `x_k = 0` for `k ≤ i`. -/
theorem tconv_eq_zero_of_right (c : ℕ → ℂ) {x : ℕ → ℂ} {i : ℕ} (hx : ∀ k ≤ i, x k = 0) :
    tconv c x i = 0 := by sorry

/-- Odd rows split by the parity of the column:
`(T(c) x)_{2r+1} = (T(c_1, c_3, …) x_even)_r + (T(c_0, c_2, …) x_odd)_r`. -/
theorem tconv_two_mul_add_one (c x : ℕ → ℂ) (r : ℕ) :
    tconv c x (2 * r + 1) = tconv (fun k => c (2 * k + 1)) (fun s => x (2 * s)) r +
      tconv (fun k => c (2 * k)) (fun s => x (2 * s + 1)) r := by sorry

/-- Even rows split by the parity of the column:
`(T(c) x)_{2r+2} = (T(c_0, c_2, …) x_even)_{r+1} + (T(c_1, c_3, …) x_odd)_r`. -/
theorem tconv_two_mul_add_two (c x : ℕ → ℂ) (r : ℕ) :
    tconv c x (2 * r + 2) = tconv (fun k => c (2 * k)) (fun s => x (2 * s)) (r + 1) +
      tconv (fun k => c (2 * k + 1)) (fun s => x (2 * s + 1)) r := by sorry

/-- Lemma 7.6, upper bound: `‖T_{2m+1}(c)‖ ≤ ‖T_m(c_1, c_3, …, c_{2m+1})‖` when `c_{2j} = 0`
for `j ≤ m`. -/
theorem opNorm_toeplitz_two_mul_add_one_le {m : ℕ} {c : ℕ → ℂ} (hc : ∀ j ≤ m, c (2 * j) = 0) :
    opNorm (toeplitz (2 * m + 1) c) ≤ opNorm (toeplitz m fun k => c (2 * k + 1)) := by sorry

/-- Lemma 7.6, lower bound (no hypothesis: `T_m(c_1, c_3, …)` is the submatrix of `T_{2m+1}(c)`
with odd rows and even columns): `‖T_m(c_1, c_3, …, c_{2m+1})‖ ≤ ‖T_{2m+1}(c)‖`. -/
theorem opNorm_toeplitz_odd_le (m : ℕ) (c : ℕ → ℂ) :
    opNorm (toeplitz m fun k => c (2 * k + 1)) ≤ opNorm (toeplitz (2 * m + 1) c) := by sorry

/-- **Lemma 7.6** (p. 19): if `c_{2j} = 0` for `0 ≤ j ≤ m`, then
`‖T_{2m+1}(c)‖ = ‖T_m(c_1, c_3, …, c_{2m+1})‖`. -/
theorem lemma7_6 {m : ℕ} {c : ℕ → ℂ} (hc : ∀ j ≤ m, c (2 * j) = 0) :
    opNorm (toeplitz (2 * m + 1) c) = opNorm (toeplitz m fun k => c (2 * k + 1)) := by sorry

end WL1

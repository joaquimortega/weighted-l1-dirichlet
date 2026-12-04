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
    (h : ‖∑ j, b j * x j‖ = ∑ j, a j * ‖x j‖) : ∀ j, ‖b j‖ = a j := by
  have h1 : ∑ j, ‖b j‖ * ‖x j‖ ≤ ∑ j, a j * ‖x j‖ :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)
  have h2 : ∑ j, a j * ‖x j‖ ≤ ∑ j, ‖b j‖ * ‖x j‖ := by
    rw [← h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
  have h3 : ∑ j, (a j - ‖b j‖) * ‖x j‖ = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (sub_nonneg.2 (hb j)) (norm_nonneg (x j)))).1 h3
  intro j
  have h5 := h4 j (Finset.mem_univ j)
  rcases mul_eq_zero.1 h5 with h6 | h6
  · linarith
  · exact absurd h6 (hx j).ne'

/-- First half of Lemma B.3 (lines 1840–1856): if `|B_ij| ≤ A_ij`, `‖A‖ = ‖B‖` and `x` is a unit
vector at which `B` attains its norm, then with `y = |x|` all the inequalities
`|(Bx)_i| ≤ ∑_j A_ij |x_j| = (Ay)_i` are equalities, and `A` attains its norm at `y`. -/
theorem norm_mulVec_eq_sum_of_opNorm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hdom : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j) (hnorm : opNorm A = opNorm B)
    {x : ι → ℂ} (hx1 : ∑ i, ‖x i‖ ^ 2 = 1) (hxB : ∑ i, ‖(B *ᵥ x) i‖ ^ 2 = opNorm B ^ 2) :
    (∀ i, ‖(B *ᵥ x) i‖ = ∑ j, (A i j).re * ‖x j‖) ∧
      ∑ i, ‖(A *ᵥ fun j => (‖x j‖ : ℂ)) i‖ ^ 2 =
        opNorm A ^ 2 * ∑ i, ‖(‖x i‖ : ℂ)‖ ^ 2 := by
  have him : ∀ i j, (A i j).im = 0 := fun i j => by
    have := (Complex.le_def.1 (hdom i j)).2; simpa using this.symm
  have hy1 : ∑ i, ‖(‖x i‖ : ℂ)‖ ^ 2 = 1 := by simpa using hx1
  have hAy : ∀ i, ‖(A *ᵥ fun j => (‖x j‖ : ℂ)) i‖ =
      ∑ j, (A i j).re * ‖x j‖ := fun i => by
    rw [mulVec_ofReal_norm him]
    refine Complex.norm_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg ?_ (norm_nonneg _))
    exact (norm_nonneg _).trans (by simpa using (Complex.le_def.1 (hdom i j)).1)
  have hle : ∀ i, ‖(B *ᵥ x) i‖ ≤ ∑ j, (A i j).re * ‖x j‖ :=
    norm_mulVec_le_sum_of_norm_le hdom x
  have hsq : ∀ i, ‖(B *ᵥ x) i‖ ^ 2 ≤ ‖(A *ᵥ fun j => (‖x j‖ : ℂ)) i‖ ^ 2 := fun i => by
    rw [hAy]; exact pow_le_pow_left₀ (norm_nonneg _) (hle i) 2
  have hA := sum_norm_sq_mulVec_le A fun j => (‖x j‖ : ℂ)
  rw [hy1, mul_one] at hA
  have hB : opNorm B ^ 2 ≤ ∑ i, ‖(A *ᵥ fun j => (‖x j‖ : ℂ)) i‖ ^ 2 := by
    rw [← hxB]; exact Finset.sum_le_sum fun i _ => hsq i
  have heq : ∑ i, ‖(A *ᵥ fun j => (‖x j‖ : ℂ)) i‖ ^ 2 = opNorm A ^ 2 := by
    rw [hnorm] at hA ⊢; exact le_antisymm hA hB
  refine ⟨fun i => ?_, by rw [heq, hy1, mul_one]⟩
  have h0 : ∑ i, (‖(A *ᵥ fun j => (‖x j‖ : ℂ)) i‖ ^ 2 - ‖(B *ᵥ x) i‖ ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, heq, hxB, hnorm]; ring
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hsq i))).1 h0 i
    (Finset.mem_univ i)
  have h2 : ‖(B *ᵥ x) i‖ ^ 2 = ‖(A *ᵥ fun j => (‖x j‖ : ℂ)) i‖ ^ 2 := by linarith
  rw [← hAy i]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- Positivity (lines 1861–1873): for a lower triangular `A` with positive entries on and below
the diagonal and a nonzero `y ≥ 0`, every coordinate of `Aᴴ A y` is positive. -/
theorem conjTranspose_mulVec_mulVec_pos {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hA : ∀ i j, j ≤ i → 0 < A i j) (hAu : ∀ i j, i < j → A i j = 0) {y : Fin (d + 1) → ℂ}
    (hy : ∀ j, 0 ≤ y j) (hy0 : y ≠ 0) (i : Fin (d + 1)) :
    0 < (Aᴴ *ᵥ (A *ᵥ y)) i := by
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j => by
    by_cases h : j ≤ i
    · exact (hA i j h).le
    · rw [hAu i j (not_le.1 h)]
  have hz : ∀ k, 0 ≤ (A *ᵥ y) k := fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hA0 k j) (hy j)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hy0
  have hj₀' : 0 < y j₀ := lt_of_le_of_ne (hy j₀) (Ne.symm hj₀)
  have hlast : 0 < (A *ᵥ y) (Fin.last d) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hA0 _ j) (hy j))
      ⟨j₀, Finset.mem_univ _, mul_pos (hA _ _ (Fin.le_last j₀)) hj₀'⟩
  have hstar : ∀ k, star (A k i) = A k i := fun k => by
    rw [Complex.star_def]
    exact Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 (hA0 k i)).2.symm
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hstar] at hlast ⊢
  refine Finset.sum_pos' (fun k _ => mul_nonneg (hA0 k i) (hz k)) ⟨Fin.last d,
    Finset.mem_univ _, mul_pos (hA _ _ (Fin.le_last i)) hlast⟩

/-- **Lemma B.3** (p. 27): if `A, B` are lower triangular, `A_{ij} > 0` and `|B_{ij}| ≤ A_{ij}`
for `j ≤ i`, and `‖A‖ = ‖B‖`, then `|B_{ij}| = A_{ij}` for `j ≤ i`. -/
theorem lemmaB_3 {d : ℕ} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hA : ∀ i j, j ≤ i → 0 < A i j) (hAu : ∀ i j, i < j → A i j = 0)
    (hBu : ∀ i j, i < j → B i j = 0) (hBA : ∀ i j, j ≤ i → (‖B i j‖ : ℂ) ≤ A i j)
    (hnorm : opNorm A = opNorm B) :
    ∀ i j, j ≤ i → (‖B i j‖ : ℂ) = A i j := by
  obtain ⟨x, hx1, hxB⟩ := exists_sum_norm_sq_eq_one_and_eq_opNorm B
  have hdom : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j := by
    intro i j
    by_cases h : j ≤ i
    · exact hBA i j h
    · rw [hBu i j (not_le.1 h), hAu i j (not_le.1 h)]; simp
  obtain ⟨heq, hAy⟩ := norm_mulVec_eq_sum_of_opNorm_eq hdom hnorm hx1 hxB
  have heig := conjTranspose_mulVec_mulVec_eq A hAy
  have hyn : ∀ j, (0 : ℂ) ≤ (‖x j‖ : ℂ) := fun j => Complex.zero_le_real.2 (norm_nonneg _)
  have hy0 : (fun j => (‖x j‖ : ℂ)) ≠ 0 := by
    intro h0
    have : ∑ i, ‖x i‖ ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
      have := congrFun h0 i; simp at this; simp [this]
    rw [hx1] at this; exact one_ne_zero this
  have hpos : ∀ j, 0 < ‖x j‖ := by
    intro j
    have h := conjTranspose_mulVec_mulVec_pos hA hAu hyn hy0 j
    rw [heig] at h
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    simp [← h0] at h
  intro i j _
  have hb : ∀ j, ‖B i j‖ ≤ (A i j).re := fun j => by
    have := (Complex.le_def.1 (hdom i j)).1; simpa using this
  have := norm_eq_of_norm_sum_mul_eq (b := fun j => B i j) (a := fun j => (A i j).re) hb hpos
    (heq i) j
  have him : (A i j).im = 0 := by have := (Complex.le_def.1 (hdom i j)).2; simpa using this.symm
  apply Complex.ext <;> simp [this, him]

/-- Lemma B.3 for Toeplitz matrices: if `0 < a_k`, `|c_k| ≤ a_k` for `k ≤ d` and
`‖T_d(a)‖ = ‖T_d(c)‖`, then `|c_k| = a_k` for `k ≤ d`. -/
theorem norm_eq_of_opNorm_toeplitz_eq {d : ℕ} {a c : ℕ → ℂ} (ha : ∀ k ≤ d, 0 < a k)
    (hca : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ a k) (h : opNorm (toeplitz d a) = opNorm (toeplitz d c)) :
    ∀ k ≤ d, (‖c k‖ : ℂ) = a k := by
  have hB := lemmaB_3 (A := toeplitz d a) (B := toeplitz d c)
    (fun i j hji => by
      simp only [toeplitz_apply, show (j : ℕ) ≤ i from hji, ↓reduceIte]
      exact ha _ ((Nat.sub_le _ _).trans (Fin.is_le i)))
    (fun i j h => toeplitz_apply_of_lt a h) (fun i j h => toeplitz_apply_of_lt c h)
    (fun i j hji => by
      simp only [toeplitz_apply, show (j : ℕ) ≤ i from hji, ↓reduceIte]
      exact hca _ ((Nat.sub_le _ _).trans (Fin.is_le i))) h
  intro k hk
  have := hB ⟨k, by omega⟩ 0 (Fin.zero_le _)
  simpa [toeplitz_apply] using this

/-! ### Lemma 7.6 -/

/-- Splitting a sum over `range (2n)` into even and odd indices. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ r ∈ Finset.range n, (f (2 * r) + f (2 * r + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- `tconv c x i = 0` if `c_k = 0` for `k ≤ i`. -/
theorem tconv_eq_zero_of_left {c : ℕ → ℂ} {i : ℕ} (hc : ∀ k ≤ i, c k = 0) (x : ℕ → ℂ) :
    tconv c x i = 0 := by
  unfold tconv
  exact Finset.sum_eq_zero fun j _ => by rw [hc (i - j) (Nat.sub_le i j), zero_mul]

/-- `tconv c x i = 0` if `x_k = 0` for `k ≤ i`. -/
theorem tconv_eq_zero_of_right (c : ℕ → ℂ) {x : ℕ → ℂ} {i : ℕ} (hx : ∀ k ≤ i, x k = 0) :
    tconv c x i = 0 := by
  unfold tconv
  exact Finset.sum_eq_zero fun j hj => by
    rw [hx j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), mul_zero]

/-- Odd rows split by the parity of the column:
`(T(c) x)_{2r+1} = (T(c_1, c_3, …) x_even)_r + (T(c_0, c_2, …) x_odd)_r`. -/
theorem tconv_two_mul_add_one (c x : ℕ → ℂ) (r : ℕ) :
    tconv c x (2 * r + 1) = tconv (fun k => c (2 * k + 1)) (fun s => x (2 * s)) r +
      tconv (fun k => c (2 * k)) (fun s => x (2 * s + 1)) r := by
  unfold tconv
  rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring,
    sum_range_two_mul (fun j => c (2 * r + 1 - j) * x j) (r + 1), Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have := Finset.mem_range.1 hs
    rw [show 2 * r + 1 - 2 * s = 2 * (r - s) + 1 by omega]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have := Finset.mem_range.1 hs
    rw [show 2 * r + 1 - (2 * s + 1) = 2 * (r - s) by omega]

/-- Even rows split by the parity of the column:
`(T(c) x)_{2r+2} = (T(c_0, c_2, …) x_even)_{r+1} + (T(c_1, c_3, …) x_odd)_r`. -/
theorem tconv_two_mul_add_two (c x : ℕ → ℂ) (r : ℕ) :
    tconv c x (2 * r + 2) = tconv (fun k => c (2 * k)) (fun s => x (2 * s)) (r + 1) +
      tconv (fun k => c (2 * k + 1)) (fun s => x (2 * s + 1)) r := by
  unfold tconv
  rw [Finset.sum_range_succ, show 2 * r + 2 = 2 * (r + 1) by ring,
    sum_range_two_mul (fun j => c (2 * (r + 1) - j) * x j) (r + 1), Finset.sum_add_distrib,
    Finset.sum_range_succ (fun s => c (2 * (r + 1 - s)) * x (2 * s)) (r + 1)]
  have h1 : ∀ s ∈ Finset.range (r + 1), c (2 * (r + 1) - 2 * s) * x (2 * s) =
      c (2 * (r + 1 - s)) * x (2 * s) := fun s _ => by
    rw [show 2 * (r + 1) - 2 * s = 2 * (r + 1 - s) by omega]
  have h2 : ∀ s ∈ Finset.range (r + 1), c (2 * (r + 1) - (2 * s + 1)) * x (2 * s + 1) =
      c (2 * (r - s) + 1) * x (2 * s + 1) := fun s hs => by
    have := Finset.mem_range.1 hs
    rw [show 2 * (r + 1) - (2 * s + 1) = 2 * (r - s) + 1 by omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp only [Nat.sub_self, mul_zero]
  ring

/-- Lemma 7.6, upper bound: `‖T_{2m+1}(c)‖ ≤ ‖T_m(c_1, c_3, …, c_{2m+1})‖` when `c_{2j} = 0`
for `j ≤ m`. -/
theorem opNorm_toeplitz_two_mul_add_one_le {m : ℕ} {c : ℕ → ℂ} (hc : ∀ j ≤ m, c (2 * j) = 0) :
    opNorm (toeplitz (2 * m + 1) c) ≤ opNorm (toeplitz m fun k => c (2 * k + 1)) := by
  refine opNorm_toeplitz_le_of_tconv (opNorm_nonneg _) fun x => ?_
  set N := opNorm (toeplitz m fun k => c (2 * k + 1))
  have hr : Finset.range (2 * m + 1 + 1) = Finset.range (2 * (m + 1)) := by ring_nf
  have hodd : ∀ r, r ≤ m → tconv c x (2 * r + 1) =
      tconv (fun k => c (2 * k + 1)) (fun s => x (2 * s)) r := fun r hr' => by
    rw [tconv_two_mul_add_one, tconv_eq_zero_of_left (c := fun k => c (2 * k)) (fun k hk =>
      hc k (hk.trans hr')), add_zero]
  have heven : ∀ r, r < m → tconv c x (2 * r + 2) =
      tconv (fun k => c (2 * k + 1)) (fun s => x (2 * s + 1)) r := fun r hr' => by
    rw [tconv_two_mul_add_two, tconv_eq_zero_of_left (c := fun k => c (2 * k)) (fun k hk =>
      hc k (by omega)), zero_add]
  have h0 : tconv c x 0 = 0 := by rw [tconv_zero, hc 0 (Nat.zero_le m), zero_mul]
  have hE : ∑ r ∈ Finset.range (m + 1), ‖tconv c x (2 * r)‖ ^ 2 ≤
      N ^ 2 * ∑ s ∈ Finset.range (m + 1), ‖x (2 * s + 1)‖ ^ 2 := by
    rw [Finset.sum_range_succ', mul_zero, h0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have h1 : ∑ r ∈ Finset.range m, ‖tconv c x (2 * (r + 1))‖ ^ 2 =
        ∑ r ∈ Finset.range m, ‖tconv (fun k => c (2 * k + 1)) (fun s => x (2 * s + 1)) r‖ ^ 2 :=
      Finset.sum_congr rfl fun r hr' => by
        rw [show 2 * (r + 1) = 2 * r + 2 by ring, heven r (Finset.mem_range.1 hr')]
    rw [h1]
    refine le_trans ?_ (sum_norm_sq_tconv_le m (fun k => c (2 * k + 1)) (fun s => x (2 * s + 1)))
    rw [Finset.sum_range_succ _ m]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hO : ∑ r ∈ Finset.range (m + 1), ‖tconv c x (2 * r + 1)‖ ^ 2 ≤
      N ^ 2 * ∑ s ∈ Finset.range (m + 1), ‖x (2 * s)‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun r hr' => by
      rw [hodd r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr'))]]
    exact sum_norm_sq_tconv_le m (fun k => c (2 * k + 1)) (fun s => x (2 * s))
  rw [hr, sum_range_two_mul, sum_range_two_mul]
  simp only [Finset.sum_add_distrib, sq]
  simp only [sq] at hE hO ⊢
  nlinarith [hE, hO]

/-- Lemma 7.6, lower bound (no hypothesis: `T_m(c_1, c_3, …)` is the submatrix of `T_{2m+1}(c)`
with odd rows and even columns): `‖T_m(c_1, c_3, …, c_{2m+1})‖ ≤ ‖T_{2m+1}(c)‖`. -/
theorem opNorm_toeplitz_odd_le (m : ℕ) (c : ℕ → ℂ) :
    opNorm (toeplitz m fun k => c (2 * k + 1)) ≤ opNorm (toeplitz (2 * m + 1) c) := by
  refine opNorm_toeplitz_le_of_tconv (opNorm_nonneg _) fun x => ?_
  set x' : ℕ → ℂ := fun i => if i % 2 = 0 then x (i / 2) else 0
  have he : ∀ s, x' (2 * s) = x s := fun s => by simp [x']
  have ho : ∀ s, x' (2 * s + 1) = 0 := fun s => by simp [x', Nat.add_mod]
  have hrow : ∀ r, tconv c x' (2 * r + 1) = tconv (fun k => c (2 * k + 1)) x r := fun r => by
    rw [tconv_two_mul_add_one, tconv_eq_zero_of_right _ (fun k _ => ho k), add_zero]
    simp only [he]
  have h2 := sum_norm_sq_tconv_le (2 * m + 1) c x'
  have hr : Finset.range (2 * m + 1 + 1) = Finset.range (2 * (m + 1)) := by ring_nf
  rw [hr, sum_range_two_mul, sum_range_two_mul] at h2
  simp only [he, ho, hrow, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h2
  refine le_trans ?_ h2
  exact Finset.sum_le_sum fun r _ => le_add_of_nonneg_left (sq_nonneg _)

/-- **Lemma 7.6** (p. 19): if `c_{2j} = 0` for `0 ≤ j ≤ m`, then
`‖T_{2m+1}(c)‖ = ‖T_m(c_1, c_3, …, c_{2m+1})‖`. -/
theorem lemma7_6 {m : ℕ} {c : ℕ → ℂ} (hc : ∀ j ≤ m, c (2 * j) = 0) :
    opNorm (toeplitz (2 * m + 1) c) = opNorm (toeplitz m fun k => c (2 * k + 1)) :=
  le_antisymm (opNorm_toeplitz_two_mul_add_one_le hc) (opNorm_toeplitz_odd_le m c)

end WL1

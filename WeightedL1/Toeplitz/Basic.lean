/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Toeplitz.OpNorm

/-!
# M03 (part 2). Lower triangular Toeplitz matrices

`toeplitz d c` (Defs) is the truncation to `ℂ^{d+1}` of multiplication by the power series
`∑ c_k z^k`.  This file proves:

* algebra: `toeplitz d` depends only on `c 0, …, c d`, is additive and homogeneous, and is
  multiplicative on power series (`toeplitz_mul`, the Cauchy product); hence the Toeplitz matrix
  of an invertible power series is invertible, and invertible factors can be cancelled;
* the action on vectors: `(T_d(c) x)_i = tconv c x i = ∑_{j ≤ i} c_{i-j} x_j`, and the
  characterization of `opNorm (toeplitz d c)` by sums over `Finset.range (d + 1)`;
* norms: the first column bound `∑_{k ≤ d} |c_k|² ≤ ‖T_d(c)‖²`, scaling, the shift lemma
  `‖T_{d+1}(0, e_1, …, e_{d+1})‖ = ‖T_d(e_1, …, e_{d+1})‖`, domination, and the Möbius lemma for
  Toeplitz matrices of power series.

See `blueprint/M03_Toeplitz.md`, §§4–6.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder Matrix

namespace WL1

/-! ### Entries and algebra -/

/-- The entries of `toeplitz d c`. -/
theorem toeplitz_apply (d : ℕ) (c : ℕ → ℂ) (i j : Fin (d + 1)) :
    toeplitz d c i j = if (j : ℕ) ≤ i then c ((i : ℕ) - j) else 0 := by
  rfl

/-- `toeplitz d c` is lower triangular. -/
theorem toeplitz_apply_of_lt {d : ℕ} (c : ℕ → ℂ) {i j : Fin (d + 1)} (h : i < j) :
    toeplitz d c i j = 0 := by
  rw [toeplitz_apply]
  have : ¬ (j : ℕ) ≤ i := by have := Fin.lt_def.1 h; omega
  simp [this]

/-- `toeplitz d c` only depends on `c 0, …, c d`. -/
theorem toeplitz_congr {d : ℕ} {a b : ℕ → ℂ} (h : ∀ k ≤ d, a k = b k) :
    toeplitz d a = toeplitz d b := by
  ext i j
  simp only [toeplitz_apply]
  split_ifs
  · exact h _ ((Nat.sub_le _ _).trans (Fin.is_le i))
  · rfl

/-- Two Toeplitz matrices are equal iff their sequences agree up to `d`. -/
theorem toeplitz_eq_toeplitz_iff {d : ℕ} {a b : ℕ → ℂ} :
    toeplitz d a = toeplitz d b ↔ ∀ k ≤ d, a k = b k := by
  refine ⟨fun h k hk => ?_, toeplitz_congr⟩
  have := congrFun (congrFun h ⟨k, by omega⟩) 0
  simpa [toeplitz_apply] using this

/-- `opNorm (toeplitz d c)` only depends on `c 0, …, c d`. -/
theorem opNorm_toeplitz_congr {d : ℕ} {a b : ℕ → ℂ} (h : ∀ k ≤ d, a k = b k) :
    opNorm (toeplitz d a) = opNorm (toeplitz d b) := by
  rw [toeplitz_congr h]

/-- `toeplitz d` is additive. -/
theorem toeplitz_add (d : ℕ) (a b : ℕ → ℂ) :
    toeplitz d (fun k => a k + b k) = toeplitz d a + toeplitz d b := by
  ext i j
  simp only [toeplitz_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `toeplitz d` is homogeneous. -/
theorem toeplitz_const_mul (d : ℕ) (r : ℂ) (a : ℕ → ℂ) :
    toeplitz d (fun k => r * a k) = r • toeplitz d a := by
  ext i j
  simp only [toeplitz_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The Toeplitz matrix of the constant power series `r` is `r • 1`. -/
theorem toeplitz_coeff_C (d : ℕ) (r : ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (PowerSeries.C r)) = r • 1 := by
  ext i j
  simp only [toeplitz_apply, PowerSeries.coeff_C, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have : ¬ ((j : ℕ) ≤ i ∧ (i : ℕ) - j = 0) := by omega
    by_cases hle : (j : ℕ) ≤ i
    · have : (i : ℕ) - j ≠ 0 := by omega
      simp [hle, this, hij]
    · simp [hle, hij]

/-- The Toeplitz matrix of the power series `1` is the identity. -/
theorem toeplitz_coeff_one (d : ℕ) :
    toeplitz d (fun k => PowerSeries.coeff k (1 : PowerSeries ℂ)) = 1 := by
  have := toeplitz_coeff_C d 1
  rwa [map_one, one_smul] at this

/-- `toeplitz d` is additive on power series. -/
theorem toeplitz_coeff_add (d : ℕ) (P Q : PowerSeries ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (P + Q)) =
      toeplitz d (fun k => PowerSeries.coeff k P) +
        toeplitz d (fun k => PowerSeries.coeff k Q) := by
  simp only [map_add]
  exact toeplitz_add d _ _

/-- `toeplitz d` is homogeneous on power series. -/
theorem toeplitz_coeff_C_mul (d : ℕ) (r : ℂ) (P : PowerSeries ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (PowerSeries.C r * P)) =
      r • toeplitz d (fun k => PowerSeries.coeff k P) := by
  simp only [PowerSeries.coeff_C_mul]
  exact toeplitz_const_mul d r _

/-- Reflection of a convolution sum. -/
private theorem sum_range_reflect_mul (a b : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), a (n - m) * b m = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
  rw [← Finset.sum_range_reflect (fun m => a (n - m) * b m) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have e1 : n + 1 - 1 - k = n - k := by omega
  have e2 : n - (n - k) = k := by omega
  simp only [e1, e2]

/-- Entries of a product of two Toeplitz matrices: a truncated Cauchy product. -/
theorem toeplitz_mul_toeplitz_apply {d : ℕ} (a b : ℕ → ℂ) (i j : Fin (d + 1)) :
    (toeplitz d a * toeplitz d b) i j =
      if (j : ℕ) ≤ i then ∑ k ∈ Finset.range ((i : ℕ) - j + 1), a k * b ((i : ℕ) - j - k)
      else 0 := by
  rw [Matrix.mul_apply]
  set g : ℕ → ℂ := fun l => (if l ≤ (i : ℕ) then a (i - l) else 0) *
    (if (j : ℕ) ≤ l then b (l - j) else 0) with hg
  have h1 : ∑ l : Fin (d + 1), toeplitz d a i l * toeplitz d b l j =
      ∑ l ∈ Finset.range (d + 1), g l := by
    rw [← Fin.sum_univ_eq_sum_range g (d + 1)]
    rfl
  rw [h1]
  have hi := i.isLt
  split_ifs with hji
  · have h2 : ∑ l ∈ Finset.range (d + 1), g l = ∑ l ∈ Finset.Ico (j : ℕ) (i + 1), g l := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro l hl
        simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢
        omega
      · intro l _ hn
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
        simp only [hg]
        rcases hn with hn | hn
        · simp [show ¬ (j : ℕ) ≤ l by omega]
        · simp [show ¬ l ≤ (i : ℕ) by omega]
    rw [h2, Finset.sum_Ico_eq_sum_range g (j : ℕ) (i + 1)]
    have h3 : (i : ℕ) + 1 - j = ((i : ℕ) - j) + 1 := by omega
    rw [h3]
    rw [← sum_range_reflect_mul a b ((i : ℕ) - j)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    simp only [hg, show j + m ≤ (i : ℕ) by omega, show (j : ℕ) ≤ j + m by omega, ↓reduceIte]
    congr 2 <;> omega
  · refine Finset.sum_eq_zero fun l _ => ?_
    simp only [hg]
    by_cases h : l ≤ (i : ℕ)
    · simp [show ¬ (j : ℕ) ≤ l by omega]
    · simp [h]

/-- **`toeplitz d` is multiplicative** on power series: `T_d(fg) = T_d(f) T_d(g)`. -/
theorem toeplitz_mul {d : ℕ} (f g : PowerSeries ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (f * g)) =
      toeplitz d (fun k => PowerSeries.coeff k f) *
        toeplitz d (fun k => PowerSeries.coeff k g) := by
  ext i j
  rw [toeplitz_mul_toeplitz_apply, toeplitz_apply]
  split_ifs
  · rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => PowerSeries.coeff p f *
        PowerSeries.coeff q g)]
  · rfl

/-- The Toeplitz matrix of `P⁻¹` is a right inverse of that of `P` when `P(0) ≠ 0`. -/
theorem toeplitz_mul_inv (d : ℕ) {P : PowerSeries ℂ} (hP : PowerSeries.constantCoeff P ≠ 0) :
    toeplitz d (fun k => PowerSeries.coeff k P) * toeplitz d (fun k => PowerSeries.coeff k P⁻¹) =
      1 := by
  rw [← toeplitz_mul, PowerSeries.mul_inv_cancel P hP, toeplitz_coeff_one]

/-- Cancellation of an invertible factor in truncated products of power series: if
`P S ≡ P' S` modulo `z^{n+1}` and `S(0) ≠ 0`, then `P ≡ P'` modulo `z^{n+1}`. -/
theorem coeff_eq_of_coeff_mul_eq {n : ℕ} {P P' S : PowerSeries ℂ}
    (hS : PowerSeries.constantCoeff S ≠ 0)
    (h : ∀ k ≤ n, PowerSeries.coeff k (P * S) = PowerSeries.coeff k (P' * S)) :
    ∀ k ≤ n, PowerSeries.coeff k P = PowerSeries.coeff k P' := by
  have h1 : toeplitz n (fun k => PowerSeries.coeff k (P * S)) =
      toeplitz n (fun k => PowerSeries.coeff k (P' * S)) := toeplitz_congr h
  rw [toeplitz_mul, toeplitz_mul] at h1
  have h2 : toeplitz n (fun k => PowerSeries.coeff k P) =
      toeplitz n (fun k => PowerSeries.coeff k P') := by
    calc toeplitz n (fun k => PowerSeries.coeff k P)
        = toeplitz n (fun k => PowerSeries.coeff k P) *
          (toeplitz n (fun k => PowerSeries.coeff k S) *
            toeplitz n (fun k => PowerSeries.coeff k S⁻¹)) := by
          rw [toeplitz_mul_inv n hS, Matrix.mul_one]
      _ = (toeplitz n (fun k => PowerSeries.coeff k P) *
            toeplitz n (fun k => PowerSeries.coeff k S)) *
            toeplitz n (fun k => PowerSeries.coeff k S⁻¹) := by rw [Matrix.mul_assoc]
      _ = (toeplitz n (fun k => PowerSeries.coeff k P') *
            toeplitz n (fun k => PowerSeries.coeff k S)) *
            toeplitz n (fun k => PowerSeries.coeff k S⁻¹) := by rw [h1]
      _ = toeplitz n (fun k => PowerSeries.coeff k P') := by
          rw [Matrix.mul_assoc, toeplitz_mul_inv n hS, Matrix.mul_one]
  exact toeplitz_eq_toeplitz_iff.1 h2

/-! ### The action on vectors -/

/-- `tconv c x i = ∑_{j ≤ i} c_{i-j} x_j`: the `i`-th coordinate of `T(c) x` for sequences
(the action of the infinite lower triangular Toeplitz matrix). -/
def tconv (c x : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (i + 1), c (i - j) * x j

/-- `tconv c x 0 = c 0 * x 0`. -/
theorem tconv_zero (c x : ℕ → ℂ) : tconv c x 0 = c 0 * x 0 := by
  simp [tconv]

/-- `tconv c x i` only depends on `c 0, …, c i` and `x 0, …, x i`. -/
theorem tconv_congr {c c' x x' : ℕ → ℂ} {i : ℕ} (hc : ∀ k ≤ i, c k = c' k)
    (hx : ∀ k ≤ i, x k = x' k) : tconv c x i = tconv c' x' i := by
  unfold tconv
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [hc (i - j) (Nat.sub_le i j), hx j hj']

/-- The Toeplitz matrix acts on (the restriction of) a sequence by `tconv`. -/
theorem toeplitz_mulVec_apply {d : ℕ} (c x : ℕ → ℂ) (i : Fin (d + 1)) :
    (toeplitz d c *ᵥ fun j : Fin (d + 1) => x j) i = tconv c x i := by
  have hi := i.isLt
  simp only [Matrix.mulVec, dotProduct, toeplitz_apply, ite_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ (i : ℕ) then c (i - j) * x j else 0) (d + 1),
    ← Finset.sum_filter]
  unfold tconv
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- `‖T_d(c) x‖² ≤ ‖T_d(c)‖² ‖x‖²`, as sums over `range (d + 1)`. -/
theorem sum_norm_sq_tconv_le (d : ℕ) (c x : ℕ → ℂ) :
    ∑ i ∈ Finset.range (d + 1), ‖tconv c x i‖ ^ 2 ≤
      opNorm (toeplitz d c) ^ 2 * ∑ j ∈ Finset.range (d + 1), ‖x j‖ ^ 2 := by
  have h := sum_norm_sq_mulVec_le (toeplitz d c) (fun j : Fin (d + 1) => x j)
  simp only [toeplitz_mulVec_apply] at h
  rwa [Fin.sum_univ_eq_sum_range (fun i => ‖tconv c x i‖ ^ 2) (d + 1),
    Fin.sum_univ_eq_sum_range (fun j => ‖x j‖ ^ 2) (d + 1)] at h

/-- A bound `‖T_d(c) x‖² ≤ M² ‖x‖²` for all sequences `x` gives `‖T_d(c)‖ ≤ M`. -/
theorem opNorm_toeplitz_le_of_tconv {d : ℕ} {c : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : ℕ → ℂ, ∑ i ∈ Finset.range (d + 1), ‖tconv c x i‖ ^ 2 ≤
      M ^ 2 * ∑ j ∈ Finset.range (d + 1), ‖x j‖ ^ 2) :
    opNorm (toeplitz d c) ≤ M := by
  refine opNorm_le_of_sum_norm_sq_le hM fun y => ?_
  set x : ℕ → ℂ := fun j => if h : j < d + 1 then y ⟨j, h⟩ else 0
  have hxy : (fun j : Fin (d + 1) => x j) = y := by
    funext j; simp only [x, j.isLt, ↓reduceDIte]
  rw [← hxy]
  simp only [toeplitz_mulVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖tconv c x i‖ ^ 2) (d + 1),
    Fin.sum_univ_eq_sum_range (fun j => ‖x j‖ ^ 2) (d + 1)]
  exact h x

/-! ### Norm estimates -/

/-- **First column**: `∑_{k ≤ d} |c_k|² ≤ ‖T_d(c)‖²`. -/
theorem sum_norm_sq_le_opNorm_toeplitz_sq (d : ℕ) (c : ℕ → ℂ) :
    ∑ k ∈ Finset.range (d + 1), ‖c k‖ ^ 2 ≤ opNorm (toeplitz d c) ^ 2 := by
  set x : ℕ → ℂ := fun j => if j = 0 then (1 : ℂ) else 0 with hx
  have h1 : ∀ i, tconv c x i = c i := fun i => by
    unfold tconv
    rw [Finset.sum_eq_single 0]
    · simp [hx]
    · intro j _ hj
      simp [hx, hj]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos i)) h
  have h2 : ∑ j ∈ Finset.range (d + 1), ‖x j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [hx]
    · intro j _ hj
      simp [hx, hj]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos d)) h
  have h := sum_norm_sq_tconv_le d c x
  simp only [h1] at h
  rwa [h2, mul_one] at h

/-- `|c_k| ≤ ‖T_d(c)‖` for `k ≤ d`. -/
theorem norm_le_opNorm_toeplitz {d : ℕ} (c : ℕ → ℂ) {k : ℕ} (hk : k ≤ d) :
    ‖c k‖ ≤ opNorm (toeplitz d c) := by
  have h1 : ‖c k‖ ^ 2 ≤ ∑ j ∈ Finset.range (d + 1), ‖c j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖c j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (opNorm_nonneg _) two_ne_zero).1
    (h1.trans (sum_norm_sq_le_opNorm_toeplitz_sq d c))

/-- If `‖T_d(c)‖ ≤ 1` and `|c_0| = 1`, then `c_k = 0` for `1 ≤ k ≤ d`. -/
theorem eq_zero_of_opNorm_toeplitz_le_one {d : ℕ} {c : ℕ → ℂ} (h : opNorm (toeplitz d c) ≤ 1)
    (h0 : ‖c 0‖ = 1) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) : c k = 0 := by
  have h1 := sum_norm_sq_le_opNorm_toeplitz_sq d c
  have h2 : opNorm (toeplitz d c) ^ 2 ≤ 1 := pow_le_one₀ (opNorm_nonneg _) h
  rw [Finset.sum_range_succ', h0] at h1
  have h3 : ∑ k ∈ Finset.range d, ‖c (k + 1)‖ ^ 2 ≤ 0 := by linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖c (k + 1)‖)).1
    (le_antisymm h3 (Finset.sum_nonneg fun k _ => sq_nonneg _)) (k - 1)
    (Finset.mem_range.2 (by omega))
  have h5 : k - 1 + 1 = k := by omega
  rw [h5] at h4
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

/-- The norm of a Toeplitz matrix with `c_k = 0` for `1 ≤ k ≤ d` (a scalar matrix) is `|c_0|`. -/
theorem opNorm_toeplitz_of_eq_zero {d : ℕ} {c : ℕ → ℂ} (hc : ∀ k, 1 ≤ k → k ≤ d → c k = 0) :
    opNorm (toeplitz d c) = ‖c 0‖ := by
  refine le_antisymm (opNorm_toeplitz_le_of_tconv (norm_nonneg _) fun x => ?_)
    (norm_le_opNorm_toeplitz c (Nat.zero_le d))
  have h1 : ∀ i ∈ Finset.range (d + 1), ‖tconv c x i‖ ^ 2 = ‖c 0‖ ^ 2 * ‖x i‖ ^ 2 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have : tconv c x i = c 0 * x i := by
      unfold tconv
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        have : j < i := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hji
        rw [hc (i - j) (by omega) (by omega), zero_mul]
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_self i)) h
    rw [this, norm_mul, mul_pow]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]

/-- **Scaling**: `‖T_d(r c)‖ = |r| ‖T_d(c)‖`. -/
theorem opNorm_toeplitz_smul (d : ℕ) (r : ℂ) (c : ℕ → ℂ) :
    opNorm (toeplitz d fun k => r * c k) = ‖r‖ * opNorm (toeplitz d c) := by
  rw [toeplitz_const_mul, opNorm_smul]

/-- `tconv e x 0 = 0` when `e 0 = 0`. -/
theorem tconv_zero_of_eq_zero {e : ℕ → ℂ} (he : e 0 = 0) (x : ℕ → ℂ) : tconv e x 0 = 0 := by
  rw [tconv_zero, he, zero_mul]

/-- Shifting the sequence: `(T(0, e_1, e_2, …) x)_{i+1} = (T(e_1, e_2, …) x)_i`. -/
theorem tconv_succ_of_eq_zero {e : ℕ → ℂ} (he : e 0 = 0) (x : ℕ → ℂ) (i : ℕ) :
    tconv e x (i + 1) = tconv (fun k => e (k + 1)) x i := by
  unfold tconv
  rw [Finset.sum_range_succ, Nat.sub_self, he, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have : i + 1 - j = (i - j) + 1 := by omega
  rw [this]

/-- **Shift lemma**: `‖T_{d+1}(0, e_1, …, e_{d+1})‖ = ‖T_d(e_1, …, e_{d+1})‖`. -/
theorem opNorm_toeplitz_succ_of_eq_zero {d : ℕ} {e : ℕ → ℂ} (he : e 0 = 0) :
    opNorm (toeplitz (d + 1) e) = opNorm (toeplitz d fun k => e (k + 1)) := by
  refine le_antisymm (opNorm_toeplitz_le_of_tconv (opNorm_nonneg _) fun x => ?_)
    (opNorm_toeplitz_le_of_tconv (opNorm_nonneg _) fun x => ?_)
  · rw [Finset.sum_range_succ' (fun i => ‖tconv e x i‖ ^ 2), tconv_zero_of_eq_zero he,
      norm_zero]
    have h1 : ∑ i ∈ Finset.range (d + 1), ‖tconv e x (i + 1)‖ ^ 2 =
        ∑ i ∈ Finset.range (d + 1), ‖tconv (fun k => e (k + 1)) x i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [tconv_succ_of_eq_zero he]
    have h5 := sum_norm_sq_tconv_le d (fun k => e (k + 1)) x
    rw [Finset.sum_range_succ (fun j => ‖x j‖ ^ 2) (d + 1), mul_add]
    have := mul_nonneg (sq_nonneg (opNorm (toeplitz d fun k => e (k + 1)))) (sq_nonneg ‖x (d + 1)‖)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith
  · set xt : ℕ → ℂ := fun j => if j ≤ d then x j else 0 with hxt
    have h1 : ∑ i ∈ Finset.range (d + 1), ‖tconv (fun k => e (k + 1)) x i‖ ^ 2 =
        ∑ i ∈ Finset.range (d + 1), ‖tconv e xt (i + 1)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [tconv_succ_of_eq_zero he]
      congr 2
      exact tconv_congr (fun _ _ => rfl) fun k hk => by
        simp only [hxt, show k ≤ d by omega, ↓reduceIte]
    have h5 := sum_norm_sq_tconv_le (d + 1) e xt
    rw [Finset.sum_range_succ' (fun i => ‖tconv e xt i‖ ^ 2), tconv_zero_of_eq_zero he,
      norm_zero] at h5
    rw [Finset.sum_range_succ (fun j => ‖xt j‖ ^ 2) (d + 1)] at h5
    have h6 : ∑ j ∈ Finset.range (d + 1), ‖xt j‖ ^ 2 = ∑ j ∈ Finset.range (d + 1), ‖x j‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj => by
        have := Finset.mem_range.1 hj
        simp only [hxt, show j ≤ d by omega, ↓reduceIte]
    have h7 : xt (d + 1) = 0 := by simp [hxt]
    rw [h1]
    simpa [h6, h7] using h5

/-- **Domination** (Proposition 4.3, lines 346–362): if `|c_k| ≤ a_k` for `k ≤ d` (in
`ComplexOrder`, so `a_k` is real), then `‖T_d(c)‖ ≤ ‖T_d(a)‖`. -/
theorem opNorm_toeplitz_le_of_norm_le {d : ℕ} {c a : ℕ → ℂ} (h : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ a k) :
    opNorm (toeplitz d c) ≤ opNorm (toeplitz d a) := by
  refine opNorm_le_of_norm_le fun i j => ?_
  rw [toeplitz_apply, toeplitz_apply]
  split_ifs
  · exact h _ ((Nat.sub_le _ _).trans (Fin.is_le i))
  · simp

/-- Domination with a real majorant `φ`: if `|c_k| ≤ φ_k` for `k ≤ d`, then
`‖T_d(c)‖ ≤ ‖T_d(φ)‖`. -/
theorem opNorm_toeplitz_le_of_norm_le_ofReal {d : ℕ} {c : ℕ → ℂ} {φ : ℕ → ℝ}
    (h : ∀ k ≤ d, ‖c k‖ ≤ φ k) :
    opNorm (toeplitz d c) ≤ opNorm (toeplitz d fun k => (φ k : ℂ)) := by
  exact opNorm_toeplitz_le_of_norm_le fun k hk => Complex.real_le_real.2 (h k hk)

/-- **Möbius lemma for Toeplitz matrices**: if `‖T_d(Q)‖ ≤ 1`, `|a| < 1` and
`P (1 + ā Q) ≡ Q + a` modulo `z^{d+1}`, then `‖T_d(P)‖ ≤ 1`
(`T_d(P) = (T_d(Q) + a)(1 + ā T_d(Q))⁻¹`). -/
theorem opNorm_toeplitz_mobius_le_one {d : ℕ} {P Q : PowerSeries ℂ} {a : ℂ} (ha : ‖a‖ < 1)
    (hQ : opNorm (toeplitz d fun k => PowerSeries.coeff k Q) ≤ 1)
    (hPQ : ∀ k ≤ d, PowerSeries.coeff k (P * (1 + PowerSeries.C (conj a) * Q)) =
      PowerSeries.coeff k (Q + PowerSeries.C a)) :
    opNorm (toeplitz d fun k => PowerSeries.coeff k P) ≤ 1 := by
  set S : PowerSeries ℂ := 1 + PowerSeries.C (conj a) * Q with hSdef
  have hQ0 : ‖PowerSeries.constantCoeff Q‖ ≤ 1 := by
    have := norm_le_opNorm_toeplitz (fun k => PowerSeries.coeff k Q) (Nat.zero_le d)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact this.trans hQ
  have hS0 : PowerSeries.constantCoeff S ≠ 0 := by
    simp only [hSdef, map_add, map_one, map_mul, PowerSeries.constantCoeff_C]
    exact one_add_conj_mul_ne_zero ha hQ0
  have h2 : toeplitz d (fun k => PowerSeries.coeff k S) =
      1 + conj a • toeplitz d (fun k => PowerSeries.coeff k Q) := by
    simp only [hSdef]
    rw [toeplitz_coeff_add, toeplitz_coeff_one, toeplitz_coeff_C_mul]
  have h3 : toeplitz d (fun k => PowerSeries.coeff k (Q + PowerSeries.C a)) =
      toeplitz d (fun k => PowerSeries.coeff k Q) + a • 1 := by
    rw [toeplitz_coeff_add, toeplitz_coeff_C]
  have hY : toeplitz d (fun k => PowerSeries.coeff k P) *
      (1 + conj a • toeplitz d (fun k => PowerSeries.coeff k Q)) =
        toeplitz d (fun k => PowerSeries.coeff k Q) + a • 1 := by
    rw [← h2, ← toeplitz_mul, toeplitz_congr hPQ, h3]
  have hW : (1 + conj a • toeplitz d (fun k => PowerSeries.coeff k Q)) *
      toeplitz d (fun k => PowerSeries.coeff k S⁻¹) = 1 := by
    rw [← h2]
    exact toeplitz_mul_inv d hS0
  exact opNorm_le_one_of_mul_eq ha.le hQ hW hY

end WL1

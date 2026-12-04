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
    toeplitz d c i j = if (j : ℕ) ≤ i then c ((i : ℕ) - j) else 0 := by sorry

/-- `toeplitz d c` is lower triangular. -/
theorem toeplitz_apply_of_lt {d : ℕ} (c : ℕ → ℂ) {i j : Fin (d + 1)} (h : i < j) :
    toeplitz d c i j = 0 := by sorry

/-- `toeplitz d c` only depends on `c 0, …, c d`. -/
theorem toeplitz_congr {d : ℕ} {a b : ℕ → ℂ} (h : ∀ k ≤ d, a k = b k) :
    toeplitz d a = toeplitz d b := by sorry

/-- Two Toeplitz matrices are equal iff their sequences agree up to `d`. -/
theorem toeplitz_eq_toeplitz_iff {d : ℕ} {a b : ℕ → ℂ} :
    toeplitz d a = toeplitz d b ↔ ∀ k ≤ d, a k = b k := by sorry

/-- `opNorm (toeplitz d c)` only depends on `c 0, …, c d`. -/
theorem opNorm_toeplitz_congr {d : ℕ} {a b : ℕ → ℂ} (h : ∀ k ≤ d, a k = b k) :
    opNorm (toeplitz d a) = opNorm (toeplitz d b) := by sorry

/-- `toeplitz d` is additive. -/
theorem toeplitz_add (d : ℕ) (a b : ℕ → ℂ) :
    toeplitz d (fun k => a k + b k) = toeplitz d a + toeplitz d b := by sorry

/-- `toeplitz d` is homogeneous. -/
theorem toeplitz_const_mul (d : ℕ) (r : ℂ) (a : ℕ → ℂ) :
    toeplitz d (fun k => r * a k) = r • toeplitz d a := by sorry

/-- The Toeplitz matrix of the constant power series `r` is `r • 1`. -/
theorem toeplitz_coeff_C (d : ℕ) (r : ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (PowerSeries.C r)) = r • 1 := by sorry

/-- The Toeplitz matrix of the power series `1` is the identity. -/
theorem toeplitz_coeff_one (d : ℕ) :
    toeplitz d (fun k => PowerSeries.coeff k (1 : PowerSeries ℂ)) = 1 := by sorry

/-- `toeplitz d` is additive on power series. -/
theorem toeplitz_coeff_add (d : ℕ) (P Q : PowerSeries ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (P + Q)) =
      toeplitz d (fun k => PowerSeries.coeff k P) +
        toeplitz d (fun k => PowerSeries.coeff k Q) := by sorry

/-- `toeplitz d` is homogeneous on power series. -/
theorem toeplitz_coeff_C_mul (d : ℕ) (r : ℂ) (P : PowerSeries ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (PowerSeries.C r * P)) =
      r • toeplitz d (fun k => PowerSeries.coeff k P) := by sorry

/-- Entries of a product of two Toeplitz matrices: a truncated Cauchy product. -/
theorem toeplitz_mul_toeplitz_apply {d : ℕ} (a b : ℕ → ℂ) (i j : Fin (d + 1)) :
    (toeplitz d a * toeplitz d b) i j =
      if (j : ℕ) ≤ i then ∑ k ∈ Finset.range ((i : ℕ) - j + 1), a k * b ((i : ℕ) - j - k)
      else 0 := by sorry

/-- **`toeplitz d` is multiplicative** on power series: `T_d(fg) = T_d(f) T_d(g)`. -/
theorem toeplitz_mul {d : ℕ} (f g : PowerSeries ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (f * g)) =
      toeplitz d (fun k => PowerSeries.coeff k f) *
        toeplitz d (fun k => PowerSeries.coeff k g) := by sorry

/-- The Toeplitz matrix of `P⁻¹` is a right inverse of that of `P` when `P(0) ≠ 0`. -/
theorem toeplitz_mul_inv (d : ℕ) {P : PowerSeries ℂ} (hP : PowerSeries.constantCoeff P ≠ 0) :
    toeplitz d (fun k => PowerSeries.coeff k P) * toeplitz d (fun k => PowerSeries.coeff k P⁻¹) =
      1 := by sorry

/-- Cancellation of an invertible factor in truncated products of power series: if
`P S ≡ P' S` modulo `z^{n+1}` and `S(0) ≠ 0`, then `P ≡ P'` modulo `z^{n+1}`. -/
theorem coeff_eq_of_coeff_mul_eq {n : ℕ} {P P' S : PowerSeries ℂ}
    (hS : PowerSeries.constantCoeff S ≠ 0)
    (h : ∀ k ≤ n, PowerSeries.coeff k (P * S) = PowerSeries.coeff k (P' * S)) :
    ∀ k ≤ n, PowerSeries.coeff k P = PowerSeries.coeff k P' := by sorry

/-! ### The action on vectors -/

/-- `tconv c x i = ∑_{j ≤ i} c_{i-j} x_j`: the `i`-th coordinate of `T(c) x` for sequences
(the action of the infinite lower triangular Toeplitz matrix). -/
def tconv (c x : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (i + 1), c (i - j) * x j

/-- `tconv c x 0 = c 0 * x 0`. -/
theorem tconv_zero (c x : ℕ → ℂ) : tconv c x 0 = c 0 * x 0 := by sorry

/-- `tconv c x i` only depends on `c 0, …, c i` and `x 0, …, x i`. -/
theorem tconv_congr {c c' x x' : ℕ → ℂ} {i : ℕ} (hc : ∀ k ≤ i, c k = c' k)
    (hx : ∀ k ≤ i, x k = x' k) : tconv c x i = tconv c' x' i := by sorry

/-- The Toeplitz matrix acts on (the restriction of) a sequence by `tconv`. -/
theorem toeplitz_mulVec_apply {d : ℕ} (c x : ℕ → ℂ) (i : Fin (d + 1)) :
    (toeplitz d c *ᵥ fun j : Fin (d + 1) => x j) i = tconv c x i := by sorry

/-- `‖T_d(c) x‖² ≤ ‖T_d(c)‖² ‖x‖²`, as sums over `range (d + 1)`. -/
theorem sum_norm_sq_tconv_le (d : ℕ) (c x : ℕ → ℂ) :
    ∑ i ∈ Finset.range (d + 1), ‖tconv c x i‖ ^ 2 ≤
      opNorm (toeplitz d c) ^ 2 * ∑ j ∈ Finset.range (d + 1), ‖x j‖ ^ 2 := by sorry

/-- A bound `‖T_d(c) x‖² ≤ M² ‖x‖²` for all sequences `x` gives `‖T_d(c)‖ ≤ M`. -/
theorem opNorm_toeplitz_le_of_tconv {d : ℕ} {c : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : ℕ → ℂ, ∑ i ∈ Finset.range (d + 1), ‖tconv c x i‖ ^ 2 ≤
      M ^ 2 * ∑ j ∈ Finset.range (d + 1), ‖x j‖ ^ 2) :
    opNorm (toeplitz d c) ≤ M := by sorry

/-! ### Norm estimates -/

/-- **First column**: `∑_{k ≤ d} |c_k|² ≤ ‖T_d(c)‖²`. -/
theorem sum_norm_sq_le_opNorm_toeplitz_sq (d : ℕ) (c : ℕ → ℂ) :
    ∑ k ∈ Finset.range (d + 1), ‖c k‖ ^ 2 ≤ opNorm (toeplitz d c) ^ 2 := by sorry

/-- `|c_k| ≤ ‖T_d(c)‖` for `k ≤ d`. -/
theorem norm_le_opNorm_toeplitz {d : ℕ} (c : ℕ → ℂ) {k : ℕ} (hk : k ≤ d) :
    ‖c k‖ ≤ opNorm (toeplitz d c) := by sorry

/-- If `‖T_d(c)‖ ≤ 1` and `|c_0| = 1`, then `c_k = 0` for `1 ≤ k ≤ d`. -/
theorem eq_zero_of_opNorm_toeplitz_le_one {d : ℕ} {c : ℕ → ℂ} (h : opNorm (toeplitz d c) ≤ 1)
    (h0 : ‖c 0‖ = 1) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) : c k = 0 := by sorry

/-- The norm of a Toeplitz matrix with `c_k = 0` for `1 ≤ k ≤ d` (a scalar matrix) is `|c_0|`. -/
theorem opNorm_toeplitz_of_eq_zero {d : ℕ} {c : ℕ → ℂ} (hc : ∀ k, 1 ≤ k → k ≤ d → c k = 0) :
    opNorm (toeplitz d c) = ‖c 0‖ := by sorry

/-- **Scaling**: `‖T_d(r c)‖ = |r| ‖T_d(c)‖`. -/
theorem opNorm_toeplitz_smul (d : ℕ) (r : ℂ) (c : ℕ → ℂ) :
    opNorm (toeplitz d fun k => r * c k) = ‖r‖ * opNorm (toeplitz d c) := by sorry

/-- `tconv e x 0 = 0` when `e 0 = 0`. -/
theorem tconv_zero_of_eq_zero {e : ℕ → ℂ} (he : e 0 = 0) (x : ℕ → ℂ) : tconv e x 0 = 0 := by
  sorry

/-- Shifting the sequence: `(T(0, e_1, e_2, …) x)_{i+1} = (T(e_1, e_2, …) x)_i`. -/
theorem tconv_succ_of_eq_zero {e : ℕ → ℂ} (he : e 0 = 0) (x : ℕ → ℂ) (i : ℕ) :
    tconv e x (i + 1) = tconv (fun k => e (k + 1)) x i := by sorry

/-- **Shift lemma**: `‖T_{d+1}(0, e_1, …, e_{d+1})‖ = ‖T_d(e_1, …, e_{d+1})‖`. -/
theorem opNorm_toeplitz_succ_of_eq_zero {d : ℕ} {e : ℕ → ℂ} (he : e 0 = 0) :
    opNorm (toeplitz (d + 1) e) = opNorm (toeplitz d fun k => e (k + 1)) := by sorry

/-- **Domination** (Proposition 4.3, lines 346–362): if `|c_k| ≤ a_k` for `k ≤ d` (in
`ComplexOrder`, so `a_k` is real), then `‖T_d(c)‖ ≤ ‖T_d(a)‖`. -/
theorem opNorm_toeplitz_le_of_norm_le {d : ℕ} {c a : ℕ → ℂ} (h : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ a k) :
    opNorm (toeplitz d c) ≤ opNorm (toeplitz d a) := by sorry

/-- Domination with a real majorant `φ`: if `|c_k| ≤ φ_k` for `k ≤ d`, then
`‖T_d(c)‖ ≤ ‖T_d(φ)‖`. -/
theorem opNorm_toeplitz_le_of_norm_le_ofReal {d : ℕ} {c : ℕ → ℂ} {φ : ℕ → ℝ}
    (h : ∀ k ≤ d, ‖c k‖ ≤ φ k) :
    opNorm (toeplitz d c) ≤ opNorm (toeplitz d fun k => (φ k : ℂ)) := by sorry

/-- **Möbius lemma for Toeplitz matrices**: if `‖T_d(Q)‖ ≤ 1`, `|a| < 1` and
`P (1 + ā Q) ≡ Q + a` modulo `z^{d+1}`, then `‖T_d(P)‖ ≤ 1`
(`T_d(P) = (T_d(Q) + a)(1 + ā T_d(Q))⁻¹`). -/
theorem opNorm_toeplitz_mobius_le_one {d : ℕ} {P Q : PowerSeries ℂ} {a : ℂ} (ha : ‖a‖ < 1)
    (hQ : opNorm (toeplitz d fun k => PowerSeries.coeff k Q) ≤ 1)
    (hPQ : ∀ k ≤ d, PowerSeries.coeff k (P * (1 + PowerSeries.C (conj a) * Q)) =
      PowerSeries.coeff k (Q + PowerSeries.C a)) :
    opNorm (toeplitz d fun k => PowerSeries.coeff k P) ≤ 1 := by sorry

end WL1

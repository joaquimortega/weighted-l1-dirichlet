/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Arbitrary

/-!
# M11. The Dirichlet kernel

The Dirichlet kernel on the circle, Lemma 7.1 and Corollary 7.2 (blueprint M11).

## Main results

* `dirichlet_eval_circle`: `D_n(e^{it}) = e^{int/2} sin((n+1)t/2) / sin(t/2)`.
* `sigmaEven_dirichlet`, `sigmaOdd_dirichlet`: the explicit signs `σ_*` and `σ_n` for `R = D_n`,
  and `sigmaEven_dirichlet_of_mem`, `sigmaOdd_dirichlet_of_mem`: their constant values between
  consecutive zeros (used for the sign changes in Lemmas 7.5 and 7.7).
* `lemma7_1`, `lemma7_1_pos`: the weights `β_j(D_n)` and their positivity.
* `corollary7_2`: the inequality (1.4) of Corollary 1.2.
* Polynomial API used by M13: `coeff_dirichlet`, `isRefPoly_dirichlet`,
  `coeff_dirichlet_comp`, `dirichlet_eval_exp_two_pi`, `injective_exp_two_pi_mul_div`.

## Implementation notes

* `integral_exp_mul_sign_sin_tan` (private, new): the common core of
  `integral_exp_mul_sign_sin_of_ne` (blueprint 5.6), stated for an arbitrary `q ≠ 0` with the two
  hypotheses `(-e^{ix})^{n+1} = -1` and `cos(x/2) ≠ 0`; the hypothesis `j ≤ n` is used only to
  get `cos(x/2) > 0` in `integral_exp_mul_sign_sin_of_ne`.
* Everything else follows the blueprint (§7 tested recipes), with `simp [..]` in place of the
  deprecated `if_pos`/`if_neg`.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The Dirichlet kernel as a polynomial -/

/-- The coefficients of `D_n = ∑_{j=0}^n z^j`: `1` for `j ≤ n` and `0` otherwise. -/
theorem coeff_dirichlet (n j : ℕ) : (dirichlet n).coeff j = if j ≤ n then 1 else 0 := by
  simp only [dirichlet, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]; simp

/-- `D_n` has degree at most `n`. -/
theorem natDegree_dirichlet_le (n : ℕ) : (dirichlet n).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_dirichlet]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)

/-- `D_n ≠ 0`. -/
theorem dirichlet_ne_zero (n : ℕ) : dirichlet n ≠ 0 := by
  intro h
  have := coeff_dirichlet n 0
  rw [h] at this
  simp at this

/-- `D_n` is a reference polynomial (1.1) of degree at most `n`. -/
theorem isRefPoly_dirichlet (n : ℕ) : IsRefPoly n (dirichlet n) := by
  refine ⟨dirichlet_ne_zero n, natDegree_dirichlet_le n, fun j => ?_, fun j hj => ?_⟩
  · rw [coeff_dirichlet]; split_ifs
    · exact zero_le_one
    · exact le_rfl
  · have h1 : n - j ≤ n := Nat.sub_le n j
    rw [coeff_dirichlet, coeff_dirichlet]
    simp [h1, hj]

/-- Evaluation of `D_n` as a geometric sum. -/
theorem eval_dirichlet (n : ℕ) (z : ℂ) :
    (dirichlet n).eval z = ∑ j ∈ Finset.range (n + 1), z ^ j := by
  simp [dirichlet]

/-- `D_n(z) (z - 1) = z^{n+1} - 1`. -/
theorem eval_dirichlet_mul_sub_one (n : ℕ) (z : ℂ) :
    (dirichlet n).eval z * (z - 1) = z ^ (n + 1) - 1 := by
  rw [eval_dirichlet, geom_sum_mul]

/-- `D_n(0) = 1`. -/
theorem eval_dirichlet_zero (n : ℕ) : (dirichlet n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_dirichlet]; simp

/-- `D_n(1) = n + 1`. -/
theorem eval_dirichlet_one (n : ℕ) : (dirichlet n).eval 1 = (n : ℂ) + 1 := by
  rw [eval_dirichlet]
  simp

/-- The rotated kernel `D_n(w z)` has the coefficients `w^j`, `j ≤ n`. -/
theorem coeff_dirichlet_comp (n j : ℕ) (w : ℂ) :
    ((dirichlet n).comp (C w * X)).coeff j = if j ≤ n then w ^ j else 0 := by
  simp only [dirichlet, Polynomial.sum_comp, Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp

/-- The rotated kernel `D_n(w z)` has degree at most `n`. -/
theorem natDegree_dirichlet_comp_le (n : ℕ) (w : ℂ) :
    ((dirichlet n).comp (C w * X)).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_dirichlet_comp]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)

/-- `D_n` vanishes at the nontrivial `(n+1)`-th roots of unity `e^{2πij/(n+1)}`, `1 ≤ j ≤ n`. -/
theorem dirichlet_eval_exp_two_pi {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (dirichlet n).eval (exp (((2 * π * j / (n + 1) : ℝ) : ℂ) * I)) = 0 := by
  set w : ℂ := exp (((2 * π * j / (n + 1) : ℝ) : ℂ) * I) with hw
  have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h1 : w ^ (n + 1) = 1 := by
    rw [hw, ← Complex.exp_nat_mul]
    have : ((n + 1 : ℕ) : ℂ) * (((2 * π * j / (n + 1) : ℝ) : ℂ) * I) = j * (2 * π * I) := by
      push_cast; field_simp
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  have h2 : w ≠ 1 := by
    intro h
    have h3 : exp (2 * π * I * j / ((n + 1 : ℕ) : ℂ)) = 1 := by
      rw [← h, hw]; congr 1; push_cast; ring
    rw [Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (Nat.succ_ne_zero n)] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  have h4 := eval_dirichlet_mul_sub_one n w
  rw [h1, sub_self] at h4
  exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h2)

/-- The points `e^{i(2πj/(n+1) - θ)}`, `0 ≤ j ≤ n`, are pairwise distinct. -/
theorem injective_exp_two_pi_mul_div (n : ℕ) (θ : ℝ) :
    Function.Injective fun j : Fin (n + 1) =>
      exp (((2 * π * ((j : ℕ) : ℝ) / (n + 1) - θ : ℝ) : ℂ) * I) := by
  intro i j hij
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hij
  have h1 : (((2 * π * ((i : ℕ) : ℝ) / (n + 1) - θ : ℝ) : ℂ)) =
      (((2 * π * ((j : ℕ) : ℝ) / (n + 1) - θ : ℝ) : ℂ)) + k * (2 * π) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hk]; ring
  have h2 : (2 * π * ((i : ℕ) : ℝ) / (n + 1) - θ : ℝ) =
      (2 * π * ((j : ℕ) : ℝ) / (n + 1) - θ : ℝ) + k * (2 * π) := by
    exact_mod_cast h1
  have h3 : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) = k * (n + 1) := by
    field_simp at h2
    have hp := Real.pi_ne_zero
    apply mul_left_cancel₀ hp
    linarith
  have h4 : (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) = k * ((n : ℤ) + 1) := by exact_mod_cast h3
  have h5 : ((n : ℤ) + 1) ∣ (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) := ⟨k, by rw [h4]; ring⟩
  have := i.2
  have := j.2
  have h6 : (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h5
    rw [abs_lt]; constructor <;> omega
  apply Fin.ext
  omega

/-! ### The Dirichlet kernel on the circle -/

/-- `e^{ix} - 1 = 2i e^{ix/2} sin(x/2)`. -/
private theorem exp_mul_I_sub_one_eq (x : ℝ) :
    exp ((x : ℂ) * I) - 1 = 2 * I * exp (((x / 2 : ℝ) : ℂ) * I) * ((Real.sin (x / 2) : ℝ) : ℂ) := by
  have he : exp ((x : ℂ) * I) = exp (((x / 2 : ℝ) : ℂ) * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hne : exp (((x / 2 : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  rw [he, Complex.ofReal_sin, Complex.sin]
  have hinv : exp (-(((x / 2 : ℝ) : ℂ)) * I) = (exp (((x / 2 : ℝ) : ℂ) * I))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [hinv]
  field_simp
  rw [Complex.I_sq]; ring

/-- `1 + e^{ix} = 2 e^{ix/2} cos(x/2)`. -/
private theorem one_add_exp_mul_I_eq (x : ℝ) :
    1 + exp ((x : ℂ) * I) = 2 * exp (((x / 2 : ℝ) : ℂ) * I) * ((Real.cos (x / 2) : ℝ) : ℂ) := by
  have he : exp ((x : ℂ) * I) = exp (((x / 2 : ℝ) : ℂ) * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hne : exp (((x / 2 : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  rw [he, Complex.ofReal_cos, Complex.cos]
  have hinv : exp (-(((x / 2 : ℝ) : ℂ)) * I) = (exp (((x / 2 : ℝ) : ℂ) * I))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [hinv]
  field_simp
  ring

/-- `(e^{ix} - 1) / (1 + e^{ix}) = i tan(x/2)` when `cos(x/2) ≠ 0`. -/
private theorem exp_mul_I_sub_one_div_one_add {x : ℝ} (hx : Real.cos (x / 2) ≠ 0) :
    (exp ((x : ℂ) * I) - 1) / (1 + exp ((x : ℂ) * I)) = I * ((Real.tan (x / 2) : ℝ) : ℂ) := by
  have := Complex.ofReal_ne_zero.2 hx
  have := Complex.exp_ne_zero (((x / 2 : ℝ) : ℂ) * I)
  rw [exp_mul_I_sub_one_eq, one_add_exp_mul_I_eq, Real.tan_eq_sin_div_cos]
  push_cast
  field_simp

/-- The closed form of `D_n` on the circle, valid for every `t`:
`D_n(e^{it}) sin(t/2) = e^{int/2} sin((n+1)t/2)`. -/
theorem dirichlet_eval_circle_mul_sin (n : ℕ) (t : ℝ) :
    (dirichlet n).eval (exp ((t : ℂ) * I)) * ((Real.sin (t / 2) : ℝ) : ℂ) =
      exp (((n * t / 2 : ℝ) : ℂ) * I) * ((Real.sin ((n + 1) * t / 2) : ℝ) : ℂ) := by
  have h1 := eval_dirichlet_mul_sub_one n (exp ((t : ℂ) * I))
  have h2 : exp ((t : ℂ) * I) ^ (n + 1) = exp ((((n + 1) * t : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2, exp_mul_I_sub_one_eq ((n + 1) * t), exp_mul_I_sub_one_eq t] at h1
  have hne : (2 * I * exp (((t / 2 : ℝ) : ℂ) * I)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.exp_ne_zero _)
  have h3 : exp ((((n + 1) * t / 2 : ℝ) : ℂ) * I) =
      exp (((t / 2 : ℝ) : ℂ) * I) * exp (((n * t / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h3] at h1
  apply mul_left_cancel₀ hne
  linear_combination h1

/-- `D_n(e^{it}) = e^{int/2} sin((n+1)t/2) / sin(t/2)` when `sin(t/2) ≠ 0` (proof of Lemma 7.1,
TeX line 905). -/
theorem dirichlet_eval_circle {n : ℕ} {t : ℝ} (ht : Real.sin (t / 2) ≠ 0) :
    (dirichlet n).eval (exp ((t : ℂ) * I)) =
      exp (((n * t / 2 : ℝ) : ℂ) * I) *
        ((Real.sin ((n + 1) * t / 2) / Real.sin (t / 2) : ℝ) : ℂ) := by
  have hc : ((Real.sin (t / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  have h : ((Real.sin ((n + 1) * t / 2) / Real.sin (t / 2) : ℝ) : ℂ) =
      ((Real.sin ((n + 1) * t / 2) : ℝ) : ℂ) / ((Real.sin (t / 2) : ℝ) : ℂ) :=
    Complex.ofReal_div _ _
  rw [h, ← mul_div_assoc, eq_div_iff hc]
  exact dirichlet_eval_circle_mul_sin n t

/-- `sign (a / b) = sign a` for `b > 0`. -/
private theorem sign_div_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Real.sign (a / b) = Real.sign a := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (div_neg_of_neg_of_pos h hb)]
  · rw [h, zero_div]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (div_pos h hb)]

/-- The sign of `sin` on `(kπ, (k+1)π)` is `(-1)^k`. -/
private theorem sign_sin_of_mem_Ioo {k : ℕ} {y : ℝ} (hy : y ∈ Set.Ioo (k * π) ((k + 1) * π)) :
    Real.sign (Real.sin y) = (-1) ^ k := by
  obtain ⟨h1, h2⟩ := hy
  have hs : 0 < Real.sin (y - k * π) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hy' : Real.sin y = (-1) ^ k * Real.sin (y - k * π) := by
    rw [← Real.sin_add_nat_mul_pi]; ring_nf
  rw [hy']
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, one_mul, Real.sign_of_pos hs]
  · rw [ho.neg_one_pow, neg_one_mul, Real.sign_of_neg (by linarith)]

/-- The phase of `D_n` on the circle (TeX line 909): for `0 < t < 2π`,
`ph(D_n(e^{it})) = e^{int/2} sgn(sin((n+1)t/2))`. -/
theorem ph_dirichlet_eval_circle {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht : t < 2 * π) :
    ph ((dirichlet n).eval (exp ((t : ℂ) * I))) =
      exp (((n * t / 2 : ℝ) : ℂ) * I) * ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) := by
  have hs : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [dirichlet_eval_circle hs.ne', ph_mul_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I _),
    ph_ofReal, sign_div_of_pos _ hs]

/-! ### The signs `σ_*` and `σ_n` of the Dirichlet kernel -/

/-- `σ_*` of (4.2) for `R = D_{2m}`: `σ_*(t) = sgn(sin((2m+1)t/2))` for `0 < t < 2π`. -/
theorem sigmaEven_dirichlet {m : ℕ} {t : ℝ} (ht0 : 0 < t) (ht : t < 2 * π) :
    sigmaEven m (dirichlet (2 * m)) t = Real.sign (Real.sin ((2 * m + 1) * t / 2)) := by
  have hs : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  unfold sigmaEven
  rw [dirichlet_eval_circle hs.ne', ← mul_assoc, ← Complex.exp_add]
  have h : -((m : ℂ) * t * I) + (((((2 * m : ℕ) : ℝ) * t / 2 : ℝ) : ℂ) * I) = 0 := by
    push_cast; ring
  rw [h, Complex.exp_zero, one_mul, Complex.ofReal_re]
  push_cast
  exact sign_div_of_pos _ hs

/-- `σ_*` for `R = D_{2m}` equals `(-1)^k` between the consecutive zeros `2πk/(2m+1)` and
`2π(k+1)/(2m+1)`, `0 ≤ k ≤ 2m` (TeX lines 1249–1256). -/
theorem sigmaEven_dirichlet_of_mem {m k : ℕ} (hk : k ≤ 2 * m) {t : ℝ}
    (ht : t ∈ Set.Ioo (2 * π * k / (2 * m + 1)) (2 * π * (k + 1) / (2 * m + 1))) :
    sigmaEven m (dirichlet (2 * m)) t = (-1) ^ k := by
  have hpos : (0 : ℝ) < 2 * m + 1 := by positivity
  obtain ⟨h1, h2⟩ := ht
  have hk' : (k : ℝ) + 1 ≤ 2 * m + 1 := by exact_mod_cast Nat.succ_le_succ hk
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) h1
  have ht1 : t < 2 * π := by
    refine lt_of_lt_of_le h2 ?_
    rw [div_le_iff₀ hpos]
    nlinarith [Real.pi_pos]
  rw [sigmaEven_dirichlet ht0 ht1]
  apply sign_sin_of_mem_Ioo
  rw [div_lt_iff₀ hpos] at h1
  rw [lt_div_iff₀ hpos] at h2
  constructor <;> nlinarith [Real.pi_pos]

/-- `σ_n` of (5.4) for `R = D_n`: `σ_n(t) = sgn(sin((n+1)t))` for `0 < t < π`. -/
theorem sigmaOdd_dirichlet {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht : t < π) :
    sigmaOdd n (dirichlet n) t = Real.sign (Real.sin ((n + 1) * t)) := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 ht
  unfold sigmaOdd
  have h2 : exp (2 * (t : ℂ) * I) = exp (((2 * t : ℝ) : ℂ) * I) := by push_cast; rfl
  have hs2 : Real.sin (2 * t / 2) ≠ 0 := by rw [mul_div_cancel_left₀ _ two_ne_zero]; exact hs.ne'
  rw [h2, dirichlet_eval_circle hs2, ← mul_assoc, ← Complex.exp_add]
  have h : -((n : ℂ) * t * I) + (((n : ℝ) * (2 * t) / 2 : ℝ) : ℂ) * I = 0 := by
    push_cast; ring
  rw [h, Complex.exp_zero, one_mul, Complex.ofReal_re]
  rw [show ((n : ℝ) + 1) * (2 * t) / 2 = (n + 1) * t by ring, mul_div_cancel_left₀ _ two_ne_zero]
  exact sign_div_of_pos _ hs

/-- `σ_n` for `R = D_n` equals `(-1)^k` between the consecutive zeros `πk/(n+1)` and
`π(k+1)/(n+1)`, `0 ≤ k ≤ n` (TeX lines 1465–1476, restricted to `(0, π)`). -/
theorem sigmaOdd_dirichlet_of_mem {n k : ℕ} (hk : k ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo (π * k / (n + 1)) (π * (k + 1) / (n + 1))) :
    sigmaOdd n (dirichlet n) t = (-1) ^ k := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨h1, h2⟩ := ht
  have hk' : (k : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hk
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) h1
  have ht1 : t < π := by
    refine lt_of_lt_of_le h2 ?_
    rw [div_le_iff₀ hpos]
    nlinarith [Real.pi_pos]
  rw [sigmaOdd_dirichlet ht0 ht1]
  apply sign_sin_of_mem_Ioo
  rw [div_lt_iff₀ hpos] at h1
  rw [lt_div_iff₀ hpos] at h2
  constructor <;> nlinarith [Real.pi_pos]

/-- The sign change of `σ_*` (`R = D_{2m}`) at `s = 2π(i+1)/(2m+1)`, `i < 2m`: `(-1)^i` on
`(s - 2π/(2m+1), s)` and `-(-1)^i` on `(s, s + 2π/(2m+1))` (TeX lines 1249–1256; the form of
the hypotheses of `realTrig_eq_zero_of_jump`, M13). -/
theorem sigmaEven_dirichlet_jump {m i : ℕ} (hi : i < 2 * m) :
    (∀ t ∈ Set.Ioo (2 * π * (i + 1) / (2 * m + 1) - 2 * π / (2 * m + 1))
        (2 * π * (i + 1) / (2 * m + 1)), sigmaEven m (dirichlet (2 * m)) t = (-1) ^ i) ∧
      ∀ t ∈ Set.Ioo (2 * π * (i + 1) / (2 * m + 1))
        (2 * π * (i + 1) / (2 * m + 1) + 2 * π / (2 * m + 1)),
        sigmaEven m (dirichlet (2 * m)) t = -(-1) ^ i := by
  constructor
  · intro t ht
    apply sigmaEven_dirichlet_of_mem (k := i) (by omega)
    have : 2 * π * (i + 1) / (2 * m + 1) - 2 * π / (2 * m + 1) = 2 * π * i / (2 * m + 1) := by
      ring
    rwa [this] at ht
  · intro t ht
    rw [sigmaEven_dirichlet_of_mem (k := i + 1) (by omega), pow_succ]
    · ring
    · have : 2 * π * (i + 1) / (2 * m + 1) + 2 * π / (2 * m + 1) =
          2 * π * ((i + 1 : ℕ) + 1) / (2 * m + 1) := by push_cast; ring
      rw [this] at ht; push_cast at ht ⊢; exact ht

/-- The sign change of `σ_n` (`R = D_n`) at `s = π(i+1)/(n+1)`, `i < n`: `(-1)^i` on
`(s - π/(n+1), s)` and `-(-1)^i` on `(s, s + π/(n+1))` (TeX lines 1465–1476). -/
theorem sigmaOdd_dirichlet_jump {n i : ℕ} (hi : i < n) :
    (∀ t ∈ Set.Ioo (π * (i + 1) / (n + 1) - π / (n + 1)) (π * (i + 1) / (n + 1)),
        sigmaOdd n (dirichlet n) t = (-1) ^ i) ∧
      ∀ t ∈ Set.Ioo (π * (i + 1) / (n + 1)) (π * (i + 1) / (n + 1) + π / (n + 1)),
        sigmaOdd n (dirichlet n) t = -(-1) ^ i := by
  constructor
  · intro t ht
    apply sigmaOdd_dirichlet_of_mem (k := i) (by omega)
    have : π * (i + 1) / (n + 1) - π / (n + 1) = π * i / (n + 1) := by ring
    rwa [this] at ht
  · intro t ht
    rw [sigmaOdd_dirichlet_of_mem (k := i + 1) (by omega), pow_succ]
    · ring
    · have : π * (i + 1) / (n + 1) + π / (n + 1) = π * ((i + 1 : ℕ) + 1) / (n + 1) := by
        push_cast; ring
      rw [this] at ht; push_cast at ht ⊢; exact ht

/-! ### Lemma 7.1 -/

/-- `β_j(D_n) = (2π)⁻¹ ∫₀^{2π} e^{i(j - n/2)t} sgn(sin((n+1)t/2)) dt` (TeX line 914). -/
theorem beta_dirichlet_eq_integral (n j : ℕ) :
    beta (dirichlet n) j = (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      exp ((((j - n / 2 : ℝ) * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) := by
  unfold beta
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
  intro t ht
  simp only
  rw [ph_dirichlet_eval_circle ht.1 ht.2, map_mul, Complex.conj_ofReal, ← mul_assoc]
  congr 1
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- On the `k`-th interval `(2πk/(n+1), 2π(k+1)/(n+1))`, `sgn(sin((n+1)t/2)) = (-1)^k`, so the
integral of `e^{iqt} sgn(sin((n+1)t/2))` over it is `(-1)^k ∫ e^{iqt}`. -/
theorem integral_exp_mul_sign_sin_piece (n k : ℕ) (q : ℝ) :
    ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
        exp (((q * t : ℝ) : ℂ) * I) * ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      (-1 : ℂ) ^ k * ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
        exp (((q * t : ℝ) : ℂ) * I) := by
  have hle : (2 * π * k / (n + 1) : ℝ) ≤ 2 * π * (k + 1) / (n + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Real.pi_pos]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hle
  intro t ht
  simp only
  rw [sign_sin_of_mem_Ioo, mul_comm]
  · push_cast; rfl
  · have hpos : (0 : ℝ) < n + 1 := by positivity
    obtain ⟨h1, h2⟩ := ht
    rw [div_lt_iff₀ hpos] at h1
    rw [lt_div_iff₀ hpos] at h2
    constructor <;> nlinarith [Real.pi_pos]

/-- The integrand of (7.3) is interval integrable on the `k`-th interval. -/
theorem intervalIntegrable_exp_mul_sign_sin_piece (n k : ℕ) (q : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => exp (((q * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ))
      MeasureTheory.volume (2 * π * k / (n + 1)) (2 * π * (k + 1) / (n + 1)) := by
  have hle : (2 * π * k / (n + 1) : ℝ) ≤ 2 * π * (k + 1) / (n + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Real.pi_pos]
  have hc : Continuous fun t : ℝ => (-1 : ℂ) ^ k * exp (((q * t : ℝ) : ℂ) * I) := by
    fun_prop
  refine (hc.intervalIntegrable _ _).congr_uIoo ?_
  rw [Set.uIoo_of_le hle]
  intro t ht
  have hpos : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨h1, h2⟩ := ht
  rw [div_lt_iff₀ hpos] at h1
  rw [lt_div_iff₀ hpos] at h2
  have : Real.sign (Real.sin ((n + 1) * t / 2)) = (-1) ^ k := by
    apply sign_sin_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  simp only
  rw [this, mul_comm]
  push_cast; rfl

/-- Splitting the integral of (7.3) into the `n + 1` intervals `(2πk/(n+1), 2π(k+1)/(n+1))` on
which `sgn(sin((n+1)t/2)) = (-1)^k` (TeX lines 921–927). -/
theorem integral_exp_mul_sign_sin_eq_sum (n : ℕ) (q : ℝ) :
    ∫ t in (0 : ℝ)..2 * π, exp (((q * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k *
        ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
          exp (((q * t : ℝ) : ℂ) * I) := by
  set a : ℕ → ℝ := fun k => 2 * π * k / (n + 1) with ha
  have h0 : a 0 = 0 := by simp [ha]
  have hn : a (n + 1) = 2 * π := by
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [ha]; push_cast; field_simp
  have key := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (f := fun t : ℝ => exp (((q * t : ℝ) : ℂ) * I) *
      ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ)) (a := a) (n := n + 1)
    (fun k _ => by
      have := intervalIntegrable_exp_mul_sign_sin_piece n k q
      have e : a (k + 1) = 2 * π * (k + 1) / (n + 1) := by simp only [ha]; push_cast; rfl
      rw [e]; exact this)
  rw [h0, hn] at key
  rw [← key]
  apply Finset.sum_congr rfl
  intro k _
  have e : a (k + 1) = 2 * π * (k + 1) / (n + 1) := by simp only [ha]; push_cast; rfl
  rw [e]
  exact integral_exp_mul_sign_sin_piece n k q

/-- The integral of `e^{iqt}` over the `k`-th interval, `q ≠ 0`, with `x = 2πq/(n+1)`:
`e^{ikx} (e^{ix} - 1) / (iq)` (TeX line 926). -/
theorem integral_exp_mul_I_piece {q : ℝ} (hq : q ≠ 0) (n k : ℕ) :
    ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
        exp (((q * t : ℝ) : ℂ) * I) =
      exp (((k * (2 * π * q / (n + 1)) : ℝ) : ℂ) * I) *
        (exp (((2 * π * q / (n + 1) : ℝ) : ℂ) * I) - 1) / ((q : ℂ) * I) := by
  have hc : (q : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hq) Complex.I_ne_zero
  have h1 : ∀ t : ℝ, exp (((q * t : ℝ) : ℂ) * I) = exp (((q : ℂ) * I) * t) := fun t => by
    congr 1; push_cast; ring
  simp_rw [h1]
  rw [integral_exp_mul_complex hc]
  have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : (q : ℂ) * I * ((2 * π * (k + 1) / (n + 1) : ℝ) : ℂ) =
      (((k * (2 * π * q / (n + 1)) : ℝ) : ℂ) * I) + (((2 * π * q / (n + 1) : ℝ) : ℂ) * I) := by
    push_cast; field_simp
  have h3 : (q : ℂ) * I * ((2 * π * k / (n + 1) : ℝ) : ℂ) =
      (((k * (2 * π * q / (n + 1)) : ℝ) : ℂ) * I) := by
    push_cast; field_simp
  rw [h2, h3, Complex.exp_add]
  ring

/-- The alternating geometric sum `∑_{k<N} (-1)^k e^{ikx} = 2 / (1 + e^{ix})` when
`(-e^{ix})^N = -1` and `1 + e^{ix} ≠ 0` (TeX lines 928–933). -/
theorem sum_neg_one_pow_mul_exp {N : ℕ} {x : ℝ} (hx : 1 + exp ((x : ℂ) * I) ≠ 0)
    (hN : (-exp ((x : ℂ) * I)) ^ N = -1) :
    ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * exp (((k * x : ℝ) : ℂ) * I) =
      2 / (1 + exp ((x : ℂ) * I)) := by
  have hterm : ∀ k : ℕ, (-1 : ℂ) ^ k * exp (((k * x : ℝ) : ℂ) * I) = (-exp ((x : ℂ) * I)) ^ k :=
    fun k => by
      rw [neg_pow (cexp ((x : ℂ) * I)), ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hr : -exp ((x : ℂ) * I) ≠ 1 := fun h => hx (by linear_combination -h)
  simp_rw [hterm]
  rw [geom_sum_eq hr N, hN]
  have : -exp ((x : ℂ) * I) - 1 = -(1 + exp ((x : ℂ) * I)) := by ring
  rw [this]; field_simp; ring

/-- `(-e^{ix})^{n+1} = -1` for `x = 2π(j - n/2)/(n+1)`, `j ∈ ℕ` (TeX line 928). -/
theorem neg_exp_pow_eq_neg_one (n j : ℕ) :
    (-exp (((2 * π * (j - n / 2) / (n + 1) : ℝ) : ℂ) * I)) ^ (n + 1) = -1 := by
  rw [neg_pow, ← Complex.exp_nat_mul]
  have h1 : ((n + 1 : ℕ) : ℂ) * (((2 * π * (j - n / 2) / (n + 1) : ℝ) : ℂ) * I) =
      j * (2 * π * I) - n * (π * I) := by
    have : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast; field_simp
  rw [h1, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]
  have : ((-1 : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [pow_succ]; field_simp

/-- The integral (7.3) in terms of `q` and the alternating geometric sum. -/
private theorem integral_exp_mul_sign_sin_tan {n : ℕ} {q : ℝ} (hq : q ≠ 0)
    (hN : (-exp (((2 * π * q / (n + 1) : ℝ) : ℂ) * I)) ^ (n + 1) = -1)
    (hcos : Real.cos (2 * π * q / (n + 1) / 2) ≠ 0) :
    ∫ t in (0 : ℝ)..2 * π, exp (((q * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      ((2 * Real.tan (2 * π * q / (n + 1) / 2) / q : ℝ) : ℂ) := by
  rw [integral_exp_mul_sign_sin_eq_sum]
  simp_rw [integral_exp_mul_I_piece hq]
  generalize 2 * π * q / (n + 1) = x at hN hcos ⊢
  have h1 : 1 + exp ((x : ℂ) * I) ≠ 0 := by
    rw [one_add_exp_mul_I_eq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
      (Complex.ofReal_ne_zero.2 hcos)
  have hsum : ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (exp (((k * x : ℝ) : ℂ) * I) *
      (exp ((x : ℂ) * I) - 1) / ((q : ℂ) * I)) =
      (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * exp (((k * x : ℝ) : ℂ) * I)) *
        ((exp ((x : ℂ) * I) - 1) / ((q : ℂ) * I)) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  rw [hsum, sum_neg_one_pow_mul_exp h1 hN]
  have h2 := exp_mul_I_sub_one_div_one_add hcos
  have h3 : 2 / (1 + exp ((x : ℂ) * I)) * ((exp ((x : ℂ) * I) - 1) / ((q : ℂ) * I)) =
      2 * ((exp ((x : ℂ) * I) - 1) / (1 + exp ((x : ℂ) * I))) / ((q : ℂ) * I) := by
    field_simp
  rw [h3, h2]
  push_cast
  field_simp

/-- The integral (7.3) for `j ≠ n/2`: `2 tan(π(j - n/2)/(n+1)) / (j - n/2)` (TeX lines
917–937). -/
theorem integral_exp_mul_sign_sin_of_ne {n j : ℕ} (hj : j ≤ n) (hjn : 2 * j ≠ n) :
    ∫ t in (0 : ℝ)..2 * π, exp ((((j - n / 2 : ℝ) * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      ((2 * Real.tan (π * (j - n / 2) / (n + 1)) / (j - n / 2) : ℝ) : ℂ) := by
  have hq0 : ((j : ℝ) - n / 2) ≠ 0 := by
    intro h
    apply hjn
    have : (2 * j : ℝ) = n := by linarith
    exact_mod_cast this
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have := Nat.cast_nonneg (α := ℝ) j
  have e : 2 * π * ((j : ℝ) - n / 2) / (n + 1) / 2 = π * ((j : ℝ) - n / 2) / (n + 1) := by ring
  have hcos : 0 < Real.cos (2 * π * ((j : ℝ) - n / 2) / (n + 1) / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    rw [e]
    constructor
    · rw [lt_div_iff₀ hn1]; nlinarith [Real.pi_pos]
    · rw [div_lt_iff₀ hn1]; nlinarith [Real.pi_pos]
  rw [integral_exp_mul_sign_sin_tan hq0 (neg_exp_pow_eq_neg_one n j) hcos.ne', e]

/-- `∑_{k<N} (-1)^k = 1` for odd `N`. -/
private theorem sum_range_neg_one_pow_of_odd {N : ℕ} (hN : Odd N) :
    ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k = 1 := by
  obtain ⟨a, rfl⟩ := hN
  induction a with
  | zero => simp
  | succ a ih =>
    have e : 2 * (a + 1) + 1 = (2 * a + 1) + 1 + 1 := by ring
    have h1 : (-1 : ℂ) ^ (2 * a + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ (-1 : ℂ) (2 * a + 1), h1]
    ring

/-- The integral (7.3) for `j = n/2`: `2π/(n+1)` (TeX lines 944–951). -/
theorem integral_exp_mul_sign_sin_of_eq {n j : ℕ} (hjn : 2 * j = n) :
    ∫ t in (0 : ℝ)..2 * π, exp ((((j - n / 2 : ℝ) * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      ((2 * π / (n + 1) : ℝ) : ℂ) := by
  have hq : ((j : ℝ) - n / 2) = 0 := by
    have : (2 * j : ℝ) = n := by exact_mod_cast hjn
    linarith
  rw [hq, integral_exp_mul_sign_sin_eq_sum]
  have h : ∀ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k *
      ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
        exp (((0 * t : ℝ) : ℂ) * I) = (-1 : ℂ) ^ k * ((2 * π / (n + 1) : ℝ) : ℂ) := by
    intro k _
    congr 1
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    congr 1
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul,
    sum_range_neg_one_pow_of_odd ⟨j, by omega⟩, one_mul]

/-- **Lemma 7.1** (p. 13): the weights of the Dirichlet kernel,
`β_j(D_n) = tan(π(j - n/2)/(n+1)) / (π(j - n/2))` for `j ≠ n/2` and `β_{n/2}(D_n) = 1/(n+1)`. -/
theorem lemma7_1 {n j : ℕ} (hj : j ≤ n) :
    beta (dirichlet n) j =
      ((if 2 * j = n then ((n : ℝ) + 1)⁻¹
        else Real.tan (π * ((j : ℝ) - n / 2) / (n + 1)) / (π * ((j : ℝ) - n / 2)) : ℝ) : ℂ) := by
  rw [beta_dirichlet_eq_integral]
  split_ifs with h
  · rw [integral_exp_mul_sign_sin_of_eq h]
    have : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast
    field_simp
  · rw [integral_exp_mul_sign_sin_of_ne hj h]
    have hq : ((j : ℝ) - n / 2) ≠ 0 := by
      intro h'
      apply h
      have : (2 * j : ℝ) = n := by linarith
      exact_mod_cast this
    have := Complex.ofReal_ne_zero.2 hq
    push_cast at this
    push_cast
    field_simp

/-- **Lemma 7.1** (p. 13): `β_j(D_n) > 0` for `0 ≤ j ≤ n`. -/
theorem lemma7_1_pos {n j : ℕ} (hj : j ≤ n) : 0 < beta (dirichlet n) j := by
  rw [lemma7_1 hj]
  apply Complex.zero_lt_real.mpr
  split_ifs with h
  · positivity
  · have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have := Nat.cast_nonneg (α := ℝ) j
    have hq : ((j : ℝ) - n / 2) ≠ 0 := by
      intro h'
      apply h
      have : (2 * j : ℝ) = n := by linarith
      exact_mod_cast this
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · apply div_pos_of_neg_of_neg
      · apply Real.tan_neg_of_neg_of_pi_div_two_lt
        · exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hn1
        · rw [lt_div_iff₀ hn1]; nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    · apply div_pos
      · apply Real.tan_pos_of_pos_of_lt_pi_div_two
        · exact div_pos (by nlinarith [Real.pi_pos]) hn1
        · rw [div_lt_iff₀ hn1]; nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]

/-- The weights of `D_n` are real (Lemma 2.1 (1)). -/
theorem ofReal_re_beta_dirichlet (n j : ℕ) :
    (((beta (dirichlet n) j).re : ℝ) : ℂ) = beta (dirichlet n) j := by
  exact Complex.ext (by simp) (by simpa using ((isRefPoly_dirichlet n).im_beta j).symm)

/-- `Re β_j(D_n) > 0` for `0 ≤ j ≤ n`. -/
theorem re_beta_dirichlet_pos {n j : ℕ} (hj : j ≤ n) : 0 < (beta (dirichlet n) j).re := by
  exact (Complex.pos_iff.mp (lemma7_1_pos hj)).1

/-! ### Corollary 7.2 -/

/-- `‖D_n‖_{L¹} = ∑_{j=0}^n β_j(D_n)` (Lemma 2.2 / Theorem 1.1 with `p = R = D_n`). -/
theorem l1Norm_dirichlet_eq_sum (n : ℕ) :
    l1Norm (dirichlet n) = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re := by
  rw [theorem1_1_eq (natDegree_dirichlet_le n) (isRefPoly_dirichlet n).coeff_nonneg]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp [coeff_dirichlet, hj']

/-- The weighted inequality (1.3) for `R = D_n`: `∑_j β_j(D_n) |a_j| ≤ ‖p‖_{L¹}`. -/
theorem sum_beta_dirichlet_mul_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖ ≤ l1Norm p := by
  exact theorem1_1_weighted (isRefPoly_dirichlet n) (fun j hj => (lemma7_1_pos hj).le) hp

/-- **Corollary 7.2** (p. 14), which is the inequality (1.4) of **Corollary 1.2**: if
`|a_j| ≥ 1` for `0 ≤ j ≤ n`, then `‖p‖_{L¹} ≥ ‖D_n‖_{L¹}`. -/
theorem corollary7_2 {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) :
    l1Norm (dirichlet n) ≤ l1Norm p := by
  rw [l1Norm_dirichlet_eq_sum]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (sum_beta_dirichlet_mul_le hp)
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact le_mul_of_one_le_right (re_beta_dirichlet_pos hj').le (ha j hj')

end WL1

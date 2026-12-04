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
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The Dirichlet kernel as a polynomial -/

/-- The coefficients of `D_n = ∑_{j=0}^n z^j`: `1` for `j ≤ n` and `0` otherwise. -/
theorem coeff_dirichlet (n j : ℕ) : (dirichlet n).coeff j = if j ≤ n then 1 else 0 := by
  sorry

/-- `D_n` has degree at most `n`. -/
theorem natDegree_dirichlet_le (n : ℕ) : (dirichlet n).natDegree ≤ n := by
  sorry

/-- `D_n ≠ 0`. -/
theorem dirichlet_ne_zero (n : ℕ) : dirichlet n ≠ 0 := by
  sorry

/-- `D_n` is a reference polynomial (1.1) of degree at most `n`. -/
theorem isRefPoly_dirichlet (n : ℕ) : IsRefPoly n (dirichlet n) := by
  sorry

/-- Evaluation of `D_n` as a geometric sum. -/
theorem eval_dirichlet (n : ℕ) (z : ℂ) :
    (dirichlet n).eval z = ∑ j ∈ Finset.range (n + 1), z ^ j := by
  sorry

/-- `D_n(z) (z - 1) = z^{n+1} - 1`. -/
theorem eval_dirichlet_mul_sub_one (n : ℕ) (z : ℂ) :
    (dirichlet n).eval z * (z - 1) = z ^ (n + 1) - 1 := by
  sorry

/-- `D_n(0) = 1`. -/
theorem eval_dirichlet_zero (n : ℕ) : (dirichlet n).eval 0 = 1 := by
  sorry

/-- `D_n(1) = n + 1`. -/
theorem eval_dirichlet_one (n : ℕ) : (dirichlet n).eval 1 = (n : ℂ) + 1 := by
  sorry

/-- The rotated kernel `D_n(w z)` has the coefficients `w^j`, `j ≤ n`. -/
theorem coeff_dirichlet_comp (n j : ℕ) (w : ℂ) :
    ((dirichlet n).comp (C w * X)).coeff j = if j ≤ n then w ^ j else 0 := by
  sorry

/-- The rotated kernel `D_n(w z)` has degree at most `n`. -/
theorem natDegree_dirichlet_comp_le (n : ℕ) (w : ℂ) :
    ((dirichlet n).comp (C w * X)).natDegree ≤ n := by
  sorry

/-- `D_n` vanishes at the nontrivial `(n+1)`-th roots of unity `e^{2πij/(n+1)}`, `1 ≤ j ≤ n`. -/
theorem dirichlet_eval_exp_two_pi {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (dirichlet n).eval (exp (((2 * π * j / (n + 1) : ℝ) : ℂ) * I)) = 0 := by
  sorry

/-- The points `e^{i(2πj/(n+1) - θ)}`, `0 ≤ j ≤ n`, are pairwise distinct. -/
theorem injective_exp_two_pi_mul_div (n : ℕ) (θ : ℝ) :
    Function.Injective fun j : Fin (n + 1) =>
      exp (((2 * π * ((j : ℕ) : ℝ) / (n + 1) - θ : ℝ) : ℂ) * I) := by
  sorry

/-! ### The Dirichlet kernel on the circle -/

/-- `e^{ix} - 1 = 2i e^{ix/2} sin(x/2)`. -/
private theorem exp_mul_I_sub_one_eq (x : ℝ) :
    exp ((x : ℂ) * I) - 1 = 2 * I * exp (((x / 2 : ℝ) : ℂ) * I) * ((Real.sin (x / 2) : ℝ) : ℂ) := by
  sorry

/-- `1 + e^{ix} = 2 e^{ix/2} cos(x/2)`. -/
private theorem one_add_exp_mul_I_eq (x : ℝ) :
    1 + exp ((x : ℂ) * I) = 2 * exp (((x / 2 : ℝ) : ℂ) * I) * ((Real.cos (x / 2) : ℝ) : ℂ) := by
  sorry

/-- `(e^{ix} - 1) / (1 + e^{ix}) = i tan(x/2)` when `cos(x/2) ≠ 0`. -/
private theorem exp_mul_I_sub_one_div_one_add {x : ℝ} (hx : Real.cos (x / 2) ≠ 0) :
    (exp ((x : ℂ) * I) - 1) / (1 + exp ((x : ℂ) * I)) = I * ((Real.tan (x / 2) : ℝ) : ℂ) := by
  sorry

/-- The closed form of `D_n` on the circle, valid for every `t`:
`D_n(e^{it}) sin(t/2) = e^{int/2} sin((n+1)t/2)`. -/
theorem dirichlet_eval_circle_mul_sin (n : ℕ) (t : ℝ) :
    (dirichlet n).eval (exp ((t : ℂ) * I)) * ((Real.sin (t / 2) : ℝ) : ℂ) =
      exp (((n * t / 2 : ℝ) : ℂ) * I) * ((Real.sin ((n + 1) * t / 2) : ℝ) : ℂ) := by
  sorry

/-- `D_n(e^{it}) = e^{int/2} sin((n+1)t/2) / sin(t/2)` when `sin(t/2) ≠ 0` (proof of Lemma 7.1,
TeX line 905). -/
theorem dirichlet_eval_circle {n : ℕ} {t : ℝ} (ht : Real.sin (t / 2) ≠ 0) :
    (dirichlet n).eval (exp ((t : ℂ) * I)) =
      exp (((n * t / 2 : ℝ) : ℂ) * I) *
        ((Real.sin ((n + 1) * t / 2) / Real.sin (t / 2) : ℝ) : ℂ) := by
  sorry

/-- The phase of a real number is its sign. -/
private theorem ph_ofReal_eq_sign (r : ℝ) : ph (r : ℂ) = ((Real.sign r : ℝ) : ℂ) := by
  sorry

/-- `ph (u w) = u ph(w)` when `|u| = 1`. -/
private theorem ph_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) : ph (u * w) = u * ph w := by
  sorry

/-- `sign (a / b) = sign a` for `b > 0`. -/
private theorem sign_div_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Real.sign (a / b) = Real.sign a := by
  sorry

/-- The sign of `sin` on `(kπ, (k+1)π)` is `(-1)^k`. -/
private theorem sign_sin_of_mem_Ioo {k : ℕ} {y : ℝ} (hy : y ∈ Set.Ioo (k * π) ((k + 1) * π)) :
    Real.sign (Real.sin y) = (-1) ^ k := by
  sorry

/-- The phase of `D_n` on the circle (TeX line 909): for `0 < t < 2π`,
`ph(D_n(e^{it})) = e^{int/2} sgn(sin((n+1)t/2))`. -/
theorem ph_dirichlet_eval_circle {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht : t < 2 * π) :
    ph ((dirichlet n).eval (exp ((t : ℂ) * I))) =
      exp (((n * t / 2 : ℝ) : ℂ) * I) * ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) := by
  sorry

/-! ### The signs `σ_*` and `σ_n` of the Dirichlet kernel -/

/-- `σ_*` of (4.2) for `R = D_{2m}`: `σ_*(t) = sgn(sin((2m+1)t/2))` for `0 < t < 2π`. -/
theorem sigmaEven_dirichlet {m : ℕ} {t : ℝ} (ht0 : 0 < t) (ht : t < 2 * π) :
    sigmaEven m (dirichlet (2 * m)) t = Real.sign (Real.sin ((2 * m + 1) * t / 2)) := by
  sorry

/-- `σ_*` for `R = D_{2m}` equals `(-1)^k` between the consecutive zeros `2πk/(2m+1)` and
`2π(k+1)/(2m+1)`, `0 ≤ k ≤ 2m` (TeX lines 1249–1256). -/
theorem sigmaEven_dirichlet_of_mem {m k : ℕ} (hk : k ≤ 2 * m) {t : ℝ}
    (ht : t ∈ Set.Ioo (2 * π * k / (2 * m + 1)) (2 * π * (k + 1) / (2 * m + 1))) :
    sigmaEven m (dirichlet (2 * m)) t = (-1) ^ k := by
  sorry

/-- `σ_n` of (5.4) for `R = D_n`: `σ_n(t) = sgn(sin((n+1)t))` for `0 < t < π`. -/
theorem sigmaOdd_dirichlet {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht : t < π) :
    sigmaOdd n (dirichlet n) t = Real.sign (Real.sin ((n + 1) * t)) := by
  sorry

/-- `σ_n` for `R = D_n` equals `(-1)^k` between the consecutive zeros `πk/(n+1)` and
`π(k+1)/(n+1)`, `0 ≤ k ≤ n` (TeX lines 1465–1476, restricted to `(0, π)`). -/
theorem sigmaOdd_dirichlet_of_mem {n k : ℕ} (hk : k ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo (π * k / (n + 1)) (π * (k + 1) / (n + 1))) :
    sigmaOdd n (dirichlet n) t = (-1) ^ k := by
  sorry

/-- The sign change of `σ_*` (`R = D_{2m}`) at `s = 2π(i+1)/(2m+1)`, `i < 2m`: `(-1)^i` on
`(s - 2π/(2m+1), s)` and `-(-1)^i` on `(s, s + 2π/(2m+1))` (TeX lines 1249–1256; the form of
the hypotheses of `realTrig_eq_zero_of_jump`, M13). -/
theorem sigmaEven_dirichlet_jump {m i : ℕ} (hi : i < 2 * m) :
    (∀ t ∈ Set.Ioo (2 * π * (i + 1) / (2 * m + 1) - 2 * π / (2 * m + 1))
        (2 * π * (i + 1) / (2 * m + 1)), sigmaEven m (dirichlet (2 * m)) t = (-1) ^ i) ∧
      ∀ t ∈ Set.Ioo (2 * π * (i + 1) / (2 * m + 1))
        (2 * π * (i + 1) / (2 * m + 1) + 2 * π / (2 * m + 1)),
        sigmaEven m (dirichlet (2 * m)) t = -(-1) ^ i := by
  sorry

/-- The sign change of `σ_n` (`R = D_n`) at `s = π(i+1)/(n+1)`, `i < n`: `(-1)^i` on
`(s - π/(n+1), s)` and `-(-1)^i` on `(s, s + π/(n+1))` (TeX lines 1465–1476). -/
theorem sigmaOdd_dirichlet_jump {n i : ℕ} (hi : i < n) :
    (∀ t ∈ Set.Ioo (π * (i + 1) / (n + 1) - π / (n + 1)) (π * (i + 1) / (n + 1)),
        sigmaOdd n (dirichlet n) t = (-1) ^ i) ∧
      ∀ t ∈ Set.Ioo (π * (i + 1) / (n + 1)) (π * (i + 1) / (n + 1) + π / (n + 1)),
        sigmaOdd n (dirichlet n) t = -(-1) ^ i := by
  sorry

/-! ### Lemma 7.1 -/

/-- `β_j(D_n) = (2π)⁻¹ ∫₀^{2π} e^{i(j - n/2)t} sgn(sin((n+1)t/2)) dt` (TeX line 914). -/
theorem beta_dirichlet_eq_integral (n j : ℕ) :
    beta (dirichlet n) j = (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      exp ((((j - n / 2 : ℝ) * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) := by
  sorry

/-- On the `k`-th interval `(2πk/(n+1), 2π(k+1)/(n+1))`, `sgn(sin((n+1)t/2)) = (-1)^k`, so the
integral of `e^{iqt} sgn(sin((n+1)t/2))` over it is `(-1)^k ∫ e^{iqt}`. -/
theorem integral_exp_mul_sign_sin_piece (n k : ℕ) (q : ℝ) :
    ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
        exp (((q * t : ℝ) : ℂ) * I) * ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      (-1 : ℂ) ^ k * ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
        exp (((q * t : ℝ) : ℂ) * I) := by
  sorry

/-- The integrand of (7.1) is interval integrable on the `k`-th interval. -/
theorem intervalIntegrable_exp_mul_sign_sin_piece (n k : ℕ) (q : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => exp (((q * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ))
      MeasureTheory.volume (2 * π * k / (n + 1)) (2 * π * (k + 1) / (n + 1)) := by
  sorry

/-- Splitting the integral of (7.1) into the `n + 1` intervals `(2πk/(n+1), 2π(k+1)/(n+1))` on
which `sgn(sin((n+1)t/2)) = (-1)^k` (TeX lines 921–927). -/
theorem integral_exp_mul_sign_sin_eq_sum (n : ℕ) (q : ℝ) :
    ∫ t in (0 : ℝ)..2 * π, exp (((q * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k *
        ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
          exp (((q * t : ℝ) : ℂ) * I) := by
  sorry

/-- The integral of `e^{iqt}` over the `k`-th interval, `q ≠ 0`, with `x = 2πq/(n+1)`:
`e^{ikx} (e^{ix} - 1) / (iq)` (TeX line 926). -/
theorem integral_exp_mul_I_piece {q : ℝ} (hq : q ≠ 0) (n k : ℕ) :
    ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
        exp (((q * t : ℝ) : ℂ) * I) =
      exp (((k * (2 * π * q / (n + 1)) : ℝ) : ℂ) * I) *
        (exp (((2 * π * q / (n + 1) : ℝ) : ℂ) * I) - 1) / ((q : ℂ) * I) := by
  sorry

/-- The alternating geometric sum `∑_{k<N} (-1)^k e^{ikx} = 2 / (1 + e^{ix})` when
`(-e^{ix})^N = -1` and `1 + e^{ix} ≠ 0` (TeX lines 928–933). -/
theorem sum_neg_one_pow_mul_exp {N : ℕ} {x : ℝ} (hx : 1 + exp ((x : ℂ) * I) ≠ 0)
    (hN : (-exp ((x : ℂ) * I)) ^ N = -1) :
    ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * exp (((k * x : ℝ) : ℂ) * I) =
      2 / (1 + exp ((x : ℂ) * I)) := by
  sorry

/-- `(-e^{ix})^{n+1} = -1` for `x = 2π(j - n/2)/(n+1)`, `j ∈ ℕ` (TeX line 928). -/
theorem neg_exp_pow_eq_neg_one (n j : ℕ) :
    (-exp (((2 * π * (j - n / 2) / (n + 1) : ℝ) : ℂ) * I)) ^ (n + 1) = -1 := by
  sorry

/-- The integral (7.1) for `j ≠ n/2`: `2 tan(π(j - n/2)/(n+1)) / (j - n/2)` (TeX lines
917–937). -/
theorem integral_exp_mul_sign_sin_of_ne {n j : ℕ} (hj : j ≤ n) (hjn : 2 * j ≠ n) :
    ∫ t in (0 : ℝ)..2 * π, exp ((((j - n / 2 : ℝ) * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      ((2 * Real.tan (π * (j - n / 2) / (n + 1)) / (j - n / 2) : ℝ) : ℂ) := by
  sorry

/-- `∑_{k<N} (-1)^k = 1` for odd `N`. -/
private theorem sum_range_neg_one_pow_of_odd {N : ℕ} (hN : Odd N) :
    ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k = 1 := by
  sorry

/-- The integral (7.1) for `j = n/2`: `2π/(n+1)` (TeX lines 944–951). -/
theorem integral_exp_mul_sign_sin_of_eq {n j : ℕ} (hjn : 2 * j = n) :
    ∫ t in (0 : ℝ)..2 * π, exp ((((j - n / 2 : ℝ) * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      ((2 * π / (n + 1) : ℝ) : ℂ) := by
  sorry

/-- **Lemma 7.1** (p. 13): the weights of the Dirichlet kernel,
`β_j(D_n) = tan(π(j - n/2)/(n+1)) / (π(j - n/2))` for `j ≠ n/2` and `β_{n/2}(D_n) = 1/(n+1)`. -/
theorem lemma7_1 {n j : ℕ} (hj : j ≤ n) :
    beta (dirichlet n) j =
      ((if 2 * j = n then ((n : ℝ) + 1)⁻¹
        else Real.tan (π * ((j : ℝ) - n / 2) / (n + 1)) / (π * ((j : ℝ) - n / 2)) : ℝ) : ℂ) := by
  sorry

/-- **Lemma 7.1** (p. 13): `β_j(D_n) > 0` for `0 ≤ j ≤ n`. -/
theorem lemma7_1_pos {n j : ℕ} (hj : j ≤ n) : 0 < beta (dirichlet n) j := by sorry

/-- The weights of `D_n` are real (Lemma 2.1 (1)). -/
theorem ofReal_re_beta_dirichlet (n j : ℕ) :
    (((beta (dirichlet n) j).re : ℝ) : ℂ) = beta (dirichlet n) j := by
  sorry

/-- `Re β_j(D_n) > 0` for `0 ≤ j ≤ n`. -/
theorem re_beta_dirichlet_pos {n j : ℕ} (hj : j ≤ n) : 0 < (beta (dirichlet n) j).re := by
  sorry

/-- Symmetry of the weights of `D_n`: `β_{n-j}(D_n) = β_j(D_n)` (Lemma 2.1 (2)). -/
theorem beta_dirichlet_symm {n j : ℕ} (hj : j ≤ n) :
    beta (dirichlet n) (n - j) = beta (dirichlet n) j := by
  sorry

/-! ### Corollary 7.2 -/

/-- `‖D_n‖_{L¹} = ∑_{j=0}^n β_j(D_n)` (Lemma 2.2 / Theorem 1.1 with `p = R = D_n`). -/
theorem l1Norm_dirichlet_eq_sum (n : ℕ) :
    l1Norm (dirichlet n) = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re := by
  sorry

/-- The weighted inequality (1.3) for `R = D_n`: `∑_j β_j(D_n) |a_j| ≤ ‖p‖_{L¹}`. -/
theorem sum_beta_dirichlet_mul_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖ ≤ l1Norm p := by
  sorry

/-- **Corollary 7.2** (p. 14), which is the inequality (1.4) of **Corollary 1.2**: if
`|a_j| ≥ 1` for `0 ≤ j ≤ n`, then `‖p‖_{L¹} ≥ ‖D_n‖_{L¹}`. -/
theorem corollary7_2 {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) :
    l1Norm (dirichlet n) ≤ l1Norm p := by sorry

end WL1

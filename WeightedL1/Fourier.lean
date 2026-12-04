/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Defs

/-!
# M01. Circle integrals and polynomials on the circle

Orthogonality of exponentials on `[0, 2π]`, polynomials evaluated on the unit circle, the `L¹`
norm API, conjugate reciprocals on the circle, shifts of Fourier coefficients (blueprint M01).

## Main declarations

* `integral_exp_int_mul`, `integral_exp_mul_exp_neg`, `integral_exp_ofReal_mul`: integrals of
  exponentials (orthogonality on `[0, 2π]`, real frequencies on arbitrary intervals).
* The phase `ph`: `norm_ph_le_one`, `mul_conj_ph`, `ph_conj`, `ph_mul_of_norm_eq_one`,
  `ph_ofReal`, `measurable_ph`.
* Integrals of periodic functions: `integral_comp_add_of_periodic`, `integral_comp_two_pi_sub`,
  `integral_comp_two_mul_of_periodic`; the bound `abs_integral_mul_le`.
* Polynomials on the circle: `eval_circle`, `coeff_eq_integral`, `ae_eval_circle_ne_zero`.
* The `L¹` norm: `norm_coeff_le_l1Norm`, `l1Norm_pos`, `l1Norm_C_mul`, `l1Norm_add_le`,
  `l1Norm_sub_le`, `l1Norm_comp_rotate`, `l1Norm_conjRecip`.
* Conjugate reciprocals: `coeff_conjRecip`, `conjRecip_conjRecip`, `conjRecip_eval_circle`.
* Fourier coefficients of real functions: `fourierCoeffR_neg`, `norm_fourierCoeffR_le`,
  `fourierCoeffR_shift`; orthogonality against real trigonometric polynomials:
  `integral_realTrig_mul`.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### Exponentials on the circle -/

/-- The circle parametrization `t ↦ e^{it}` is `2π`-periodic. -/
theorem periodic_exp_ofReal_mul_I : Function.Periodic (fun t : ℝ => exp (↑t * I)) (2 * π) := by
  sorry

/-- `t ↦ e^{ikt}` is `2π`-periodic for an integer frequency `k`. -/
theorem periodic_exp_int_mul (k : ℤ) :
    Function.Periodic (fun t : ℝ => exp (↑k * ↑t * I)) (2 * π) := by
  sorry

/-- `|e^{ijt}| = 1`. -/
theorem norm_exp_nat_mul (j : ℕ) (t : ℝ) : ‖exp (↑j * ↑t * I)‖ = 1 := by
  sorry

/-- `|e^{ikt}| = 1`. -/
theorem norm_exp_int_mul (k : ℤ) (t : ℝ) : ‖exp (↑k * ↑t * I)‖ = 1 := by
  sorry

/-- `conj (e^{ix}) = e^{-ix}` for real `x`. -/
theorem conj_exp_ofReal_mul_I (x : ℝ) : conj (exp (↑x * I)) = exp (-(↑x * I)) := by
  sorry

/-- `conj (e^{ijt}) = e^{-ijt}`. -/
theorem conj_exp_nat_mul (j : ℕ) (t : ℝ) : conj (exp (↑j * ↑t * I)) = exp (-(↑j * ↑t * I)) := by
  sorry

/-- `conj (e^{ikt}) = e^{-ikt}`. -/
theorem conj_exp_int_mul (k : ℤ) (t : ℝ) : conj (exp (↑k * ↑t * I)) = exp (-(↑k * ↑t * I)) := by
  sorry

/-- `∫_a^b e^{iqt} dt = (e^{iqb} - e^{iqa}) / (iq)` for a real frequency `q ≠ 0`. -/
theorem integral_exp_ofReal_mul {q : ℝ} (hq : q ≠ 0) (a b : ℝ) :
    ∫ t in a..b, exp (↑q * ↑t * I) = (exp (↑q * ↑b * I) - exp (↑q * ↑a * I)) / (↑q * I) := by
  sorry

/-- Orthogonality: `∫₀^{2π} e^{ikt} dt = 2π` if `k = 0` and `0` otherwise. -/
theorem integral_exp_int_mul (k : ℤ) :
    ∫ t in (0 : ℝ)..2 * π, exp (↑k * ↑t * I) = if k = 0 then (2 * π : ℂ) else 0 := by
  sorry

/-- `integral_exp_int_mul` for a natural frequency. -/
theorem integral_exp_nat_mul (k : ℕ) :
    ∫ t in (0 : ℝ)..2 * π, exp (↑k * ↑t * I) = if k = 0 then (2 * π : ℂ) else 0 := by
  sorry

/-- Orthogonality: `∫₀^{2π} e^{ijt} e^{-ikt} dt = 2π` if `j = k` and `0` otherwise. -/
theorem integral_exp_mul_exp_neg (j k : ℤ) :
    ∫ t in (0 : ℝ)..2 * π, exp (↑j * ↑t * I) * exp (-(↑k * ↑t * I)) =
      if j = k then (2 * π : ℂ) else 0 := by
  sorry

/-! ### The phase `ph z = z / |z|` -/

/-- `ph 0 = 0`. -/
@[simp]
theorem ph_zero : ph 0 = 0 := by
  sorry

/-- `|ph z| ≤ 1` (it is `0` at `z = 0`). -/
theorem norm_ph_le_one (z : ℂ) : ‖ph z‖ ≤ 1 := by
  sorry

/-- `|ph z| = 1` for `z ≠ 0`. -/
theorem norm_ph {z : ℂ} (hz : z ≠ 0) : ‖ph z‖ = 1 := by
  sorry

/-- `ph (conj z) = conj (ph z)`. -/
theorem ph_conj (z : ℂ) : ph (conj z) = conj (ph z) := by
  sorry

/-- `z · conj (ph z) = |z|`. -/
theorem mul_conj_ph (z : ℂ) : z * conj (ph z) = ‖z‖ := by
  sorry

/-- `|z| · ph z = z`. -/
theorem norm_mul_ph (z : ℂ) : (‖z‖ : ℂ) * ph z = z := by
  sorry

/-- `ph (c z) = c ph z` for `|c| = 1`. -/
theorem ph_mul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) : ph (c * z) = c * ph z := by
  sorry

/-- The phase of a real number is its sign. -/
theorem ph_ofReal (x : ℝ) : ph x = (Real.sign x : ℂ) := by
  sorry

/-- The phase is measurable (it is continuous off `0`). -/
@[fun_prop]
theorem measurable_ph : Measurable ph := by
  sorry

/-- `Re (v · conj (ph u)) = Re (v · conj u) / |u|` (both sides vanish at `u = 0`). -/
theorem re_mul_conj_ph (v u : ℂ) : (v * conj (ph u)).re = (v * conj u).re / ‖u‖ := by
  sorry

/-! ### Integrability and integrals over `[0, 2π]` -/

/-- A measurable function bounded by a constant is interval integrable. -/
theorem intervalIntegrable_of_norm_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {C : ℝ}
    (hf : AEStronglyMeasurable f volume) (h : ∀ t, ‖f t‖ ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  sorry

/-- A measurable real function bounded by a constant is interval integrable. -/
theorem intervalIntegrable_of_abs_le {σ : ℝ → ℝ} {C : ℝ} (hσm : Measurable σ)
    (hσ : ∀ t, |σ t| ≤ C) (a b : ℝ) : IntervalIntegrable σ volume a b := by
  sorry

/-- An interval integrable real function times a continuous complex function is interval
integrable. -/
theorem intervalIntegrable_ofReal_mul {σ : ℝ → ℝ} {g : ℝ → ℂ} {a b : ℝ}
    (hσ : IntervalIntegrable σ volume a b) (hg : Continuous g) :
    IntervalIntegrable (fun t => (σ t : ℂ) * g t) volume a b := by
  sorry

/-- `∫ Re (c f) = Re (c ∫ f)` for an interval integrable complex function `f`. -/
theorem integral_re_const_mul {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (c : ℂ) : ∫ t in a..b, (c * f t).re = (c * ∫ t in a..b, f t).re := by
  sorry

/-- `|∫_a^b T σ| ≤ M ∫_a^b |T|` when `|σ| ≤ M` (no measurability of `σ` is needed: a
non-integrable product has integral `0`). -/
theorem abs_integral_mul_le {T σ : ℝ → ℝ} {M a b : ℝ} (hab : a ≤ b)
    (hT : IntervalIntegrable T volume a b) (hσ : ∀ t, |σ t| ≤ M) :
    |∫ t in a..b, T t * σ t| ≤ M * ∫ t in a..b, |T t| := by
  sorry

/-- The integral over a period of a `2π`-periodic function is invariant under translation. -/
theorem integral_comp_add_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f (2 * π)) (θ : ℝ) :
    ∫ t in (0 : ℝ)..2 * π, f (t + θ) = ∫ t in (0 : ℝ)..2 * π, f t := by
  sorry

/-- The reflection `t ↦ 2π - t` preserves integrals over `[0, 2π]`. -/
theorem integral_comp_two_pi_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ t in (0 : ℝ)..2 * π, f (2 * π - t) = ∫ t in (0 : ℝ)..2 * π, f t := by
  sorry

/-- `∫₀^{2π} f(2t) dt = ∫₀^{2π} f(t) dt` for an integrable `2π`-periodic `f`. -/
theorem integral_comp_two_mul_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f (2 * π)) (hfi : IntervalIntegrable f volume 0 (2 * π)) :
    ∫ t in (0 : ℝ)..2 * π, f (2 * t) = ∫ t in (0 : ℝ)..2 * π, f t := by
  sorry

/-! ### Polynomials on the circle -/

/-- A polynomial of degree at most `n` on the circle: `p(e^{it}) = ∑_{j=0}^n a_j e^{ijt}`. -/
theorem eval_circle {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (t : ℝ) :
    p.eval (exp (↑t * I)) = ∑ j ∈ Finset.range (n + 1), p.coeff j * exp (↑j * ↑t * I) := by
  sorry

/-- `t ↦ p(e^{it})` is continuous. -/
theorem continuous_eval_circle (p : ℂ[X]) : Continuous fun t : ℝ => p.eval (exp (↑t * I)) := by
  sorry

/-- `t ↦ p(e^{it})` is `2π`-periodic. -/
theorem periodic_eval_circle (p : ℂ[X]) :
    Function.Periodic (fun t : ℝ => p.eval (exp (↑t * I))) (2 * π) := by
  sorry

/-- A polynomial with real coefficients commutes with conjugation. -/
theorem eval_conj_of_im_coeff {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (z : ℂ) :
    R.eval (conj z) = conj (R.eval z) := by
  sorry

/-- The coefficients are the Fourier coefficients on the circle:
`a_j = (2π)⁻¹ ∫₀^{2π} p(e^{it}) e^{-ijt} dt`. -/
theorem coeff_eq_integral (p : ℂ[X]) (j : ℕ) :
    p.coeff j =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, p.eval (exp (↑t * I)) * exp (-(↑j * ↑t * I)) := by
  sorry

/-- Each fiber of `t ↦ e^{it}` is countable (a coset of `2πℤ`, or empty). -/
theorem countable_setOf_exp_mul_I_eq (z : ℂ) : {t : ℝ | exp (↑t * I) = z}.Countable := by
  sorry

/-- A nonzero polynomial vanishes at countably many points `e^{it}`, `t ∈ ℝ`. -/
theorem countable_setOf_eval_circle_eq_zero {p : ℂ[X]} (hp : p ≠ 0) :
    {t : ℝ | p.eval (exp (↑t * I)) = 0}.Countable := by
  sorry

/-- A nonzero polynomial does not vanish at `e^{it}` for almost every `t`. -/
theorem ae_eval_circle_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᵐ t : ℝ, p.eval (exp (↑t * I)) ≠ 0 := by
  sorry

/-- The rotated polynomial `p(e^{iτ} z)`. -/
theorem eval_comp_rotate (p : ℂ[X]) (τ : ℝ) (z : ℂ) :
    (p.comp (C (exp (↑τ * I)) * X)).eval z = p.eval (exp (↑τ * I) * z) := by
  sorry

/-! ### The `L¹` norm -/

/-- The `L¹` norm as a complex number. -/
theorem ofReal_l1Norm (p : ℂ[X]) :
    (l1Norm p : ℂ) = (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (‖p.eval (exp (↑t * I))‖ : ℂ) := by
  sorry

/-- `t ↦ |p(e^{it})|` is interval integrable (it is continuous). -/
theorem intervalIntegrable_norm_eval_circle (p : ℂ[X]) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖p.eval (exp (↑t * I))‖) volume a b := by
  sorry

/-- `‖p‖_{L¹} ≥ 0`. -/
theorem l1Norm_nonneg (p : ℂ[X]) : 0 ≤ l1Norm p := by
  sorry

/-- `‖0‖_{L¹} = 0`. -/
@[simp]
theorem l1Norm_zero : l1Norm 0 = 0 := by
  sorry

/-- `|a_j| ≤ ‖p‖_{L¹}`. -/
theorem norm_coeff_le_l1Norm (p : ℂ[X]) (j : ℕ) : ‖p.coeff j‖ ≤ l1Norm p := by
  sorry

/-- `‖p‖_{L¹} > 0` for `p ≠ 0`. -/
theorem l1Norm_pos {p : ℂ[X]} (hp : p ≠ 0) : 0 < l1Norm p := by
  sorry

/-- `‖c p‖_{L¹} = |c| ‖p‖_{L¹}`. -/
theorem l1Norm_C_mul (c : ℂ) (p : ℂ[X]) : l1Norm (C c * p) = ‖c‖ * l1Norm p := by
  sorry

/-- `‖-p‖_{L¹} = ‖p‖_{L¹}`. -/
@[simp]
theorem l1Norm_neg (p : ℂ[X]) : l1Norm (-p) = l1Norm p := by
  sorry

/-- The triangle inequality `‖p + q‖_{L¹} ≤ ‖p‖_{L¹} + ‖q‖_{L¹}`. -/
theorem l1Norm_add_le (p q : ℂ[X]) : l1Norm (p + q) ≤ l1Norm p + l1Norm q := by
  sorry

/-- The reverse triangle inequality `|‖p‖ - ‖q‖| ≤ ‖p - q‖`. -/
theorem l1Norm_sub_le (p q : ℂ[X]) : |l1Norm p - l1Norm q| ≤ l1Norm (p - q) := by
  sorry

/-- Two polynomials with the same modulus on the circle have the same `L¹` norm. -/
theorem l1Norm_congr {p q : ℂ[X]}
    (h : ∀ t : ℝ, ‖p.eval (exp (↑t * I))‖ = ‖q.eval (exp (↑t * I))‖) : l1Norm p = l1Norm q := by
  sorry

/-- Rotation invariance: `‖p(e^{iτ} ·)‖_{L¹} = ‖p‖_{L¹}`. -/
theorem l1Norm_comp_rotate (p : ℂ[X]) (τ : ℝ) :
    l1Norm (p.comp (C (exp (↑τ * I)) * X)) = l1Norm p := by
  sorry

/-- If `p(z) = c q(e^{iτ} z)` for all `z`, then `‖p‖_{L¹} = |c| ‖q‖_{L¹}`. -/
theorem l1Norm_eq_of_eval_eq {p q : ℂ[X]} {c : ℂ} {τ : ℝ}
    (h : ∀ z, p.eval z = c * q.eval (exp (↑τ * I) * z)) : l1Norm p = ‖c‖ * l1Norm q := by
  sorry

/-! ### Conjugate reciprocal polynomials -/

/-- The coefficients of `p*`: `conj a_{n-j}` for `j ≤ n`, `0` for `j > n`. -/
theorem coeff_conjRecip (n : ℕ) (p : ℂ[X]) (j : ℕ) :
    (conjRecip n p).coeff j = if j ≤ n then conj (p.coeff (n - j)) else 0 := by
  sorry

/-- `deg p* ≤ n`. -/
theorem natDegree_conjRecip_le (n : ℕ) (p : ℂ[X]) : (conjRecip n p).natDegree ≤ n := by
  sorry

/-- `p** = p` for `deg p ≤ n`. -/
theorem conjRecip_conjRecip {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    conjRecip n (conjRecip n p) = p := by
  sorry

/-- `(p + q)* = p* + q*`. -/
theorem conjRecip_add (n : ℕ) (p q : ℂ[X]) :
    conjRecip n (p + q) = conjRecip n p + conjRecip n q := by
  sorry

/-- `(c p)* = conj c · p*`. -/
theorem conjRecip_C_mul (n : ℕ) (c : ℂ) (p : ℂ[X]) :
    conjRecip n (C c * p) = C (conj c) * conjRecip n p := by
  sorry

/-- On the circle, `p*(e^{it}) = e^{int} conj (p(e^{it}))`. -/
theorem conjRecip_eval_circle {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (t : ℝ) :
    (conjRecip n p).eval (exp (↑t * I)) = exp (↑n * ↑t * I) * conj (p.eval (exp (↑t * I))) := by
  sorry

/-- `‖p*‖_{L¹} = ‖p‖_{L¹}`. -/
theorem l1Norm_conjRecip {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    l1Norm (conjRecip n p) = l1Norm p := by
  sorry

/-- A conjugate reciprocal polynomial relative to `n` has degree at most `n`. -/
theorem natDegree_le_of_conjRecip_eq {n : ℕ} {p : ℂ[X]} (hpc : conjRecip n p = p) :
    p.natDegree ≤ n := by
  sorry

/-- The coefficients of a conjugate reciprocal polynomial satisfy `a_{n-j} = conj a_j`. -/
theorem coeff_reflect_of_conjRecip_eq {n : ℕ} {p : ℂ[X]} (hpc : conjRecip n p = p) {j : ℕ}
    (hj : j ≤ n) : p.coeff (n - j) = conj (p.coeff j) := by
  sorry

/-- A palindromic polynomial with real coefficients is conjugate reciprocal. -/
theorem conjRecip_eq_self {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) :
    conjRecip n R = R := by
  sorry

/-- A reference polynomial has real coefficients. -/
theorem IsRefPoly.im_coeff {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) (j : ℕ) :
    (R.coeff j).im = 0 := by
  sorry

/-- A reference polynomial is conjugate reciprocal. -/
theorem IsRefPoly.conjRecip_eq {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) : conjRecip n R = R := by
  sorry

/-! ### Fourier coefficients of real functions -/

/-- `σ̂(0)` is the (real) mean of `σ`. -/
theorem fourierCoeffR_zero (σ : ℝ → ℝ) :
    fourierCoeffR σ 0 = (((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, σ t : ℝ) : ℂ) := by
  sorry

/-- `conj σ̂(k) = (2π)⁻¹ ∫₀^{2π} σ(t) e^{ikt} dt`. -/
theorem conj_fourierCoeffR (σ : ℝ → ℝ) (k : ℤ) :
    conj (fourierCoeffR σ k) =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (σ t : ℂ) * exp (↑k * ↑t * I) := by
  sorry

/-- `σ̂(-k) = conj σ̂(k)` for real `σ`. -/
theorem fourierCoeffR_neg (σ : ℝ → ℝ) (k : ℤ) :
    fourierCoeffR σ (-k) = conj (fourierCoeffR σ k) := by
  sorry

/-- The Fourier coefficients of `-σ` are `-σ̂`. -/
theorem fourierCoeffR_neg_fun (σ : ℝ → ℝ) (k : ℤ) :
    fourierCoeffR (fun t => -σ t) k = -fourierCoeffR σ k := by
  sorry

/-- `|σ̂(k)| ≤ 1` when `|σ| ≤ 1`. -/
theorem norm_fourierCoeffR_le {σ : ℝ → ℝ} (hσ : ∀ t, |σ t| ≤ 1) (k : ℤ) :
    ‖fourierCoeffR σ k‖ ≤ 1 := by
  sorry

/-- The shift formula: for `2π`-periodic `σ`, the Fourier coefficients of `σ(· + θ)` are
`e^{ikθ} σ̂(k)`. -/
theorem fourierCoeffR_shift {σ : ℝ → ℝ} (hσ : Function.Periodic σ (2 * π)) (θ : ℝ) (k : ℤ) :
    fourierCoeffR (fun t => σ (t + θ)) k = exp (↑k * ↑θ * I) * fourierCoeffR σ k := by
  sorry

/-- The Fourier coefficients of a constant. -/
theorem fourierCoeffR_const (c : ℝ) (k : ℤ) :
    fourierCoeffR (fun _ => c) k = if k = 0 then (c : ℂ) else 0 := by
  sorry

/-- Fourier coefficients only depend on the a.e. class on `(0, 2π]`. -/
theorem fourierCoeffR_congr_ae {σ τ : ℝ → ℝ}
    (h : σ =ᵐ[volume.restrict (Set.Ioc 0 (2 * π))] τ) (k : ℤ) :
    fourierCoeffR σ k = fourierCoeffR τ k := by
  sorry

/-! ### Real trigonometric polynomials -/

/-- A real trigonometric polynomial is continuous. -/
theorem continuous_realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) : Continuous (realTrig d ξ₀ ξ) := by
  sorry

/-- A real trigonometric polynomial is `2π`-periodic. -/
theorem periodic_realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    Function.Periodic (realTrig d ξ₀ ξ) (2 * π) := by
  sorry

/-- `T(t) = ξ₀ + ∑_{k=1}^d (ξ_k e^{ikt} + conj ξ_k e^{-ikt})`. -/
theorem ofReal_realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) (t : ℝ) :
    (realTrig d ξ₀ ξ t : ℂ) =
      ξ₀ + ∑ k ∈ Finset.Icc 1 d,
        (ξ k * exp (↑k * ↑t * I) + conj (ξ k) * exp (-(↑k * ↑t * I))) := by
  sorry

/-- Pointwise expansion of `T σ` used in the orthogonality computation. -/
theorem realTrig_mul_eq (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) (σ : ℝ → ℝ) (t : ℝ) :
    realTrig d ξ₀ ξ t * σ t =
      ξ₀ * σ t + 2 * ∑ k ∈ Finset.Icc 1 d, (ξ k * ((σ t : ℂ) * exp (↑k * ↑t * I))).re := by
  sorry

/-- Fourier orthogonality against an integrable real function:
`(2π)⁻¹ ∫₀^{2π} T σ = ξ₀ Re σ̂(0) + 2 ∑_{k=1}^d Re (ξ_k conj σ̂(k))`. -/
theorem integral_realTrig_mul (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) {σ : ℝ → ℝ}
    (hσ : IntervalIntegrable σ volume 0 (2 * π)) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * σ t =
      ξ₀ * (fourierCoeffR σ 0).re +
        2 * ∑ k ∈ Finset.Icc 1 d, (ξ k * conj (fourierCoeffR σ k)).re := by
  sorry

/-- A real trigonometric polynomial that is not identically zero has positive `L¹` norm. -/
theorem integral_abs_realTrig_pos {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    (h : ∃ t, realTrig d ξ₀ ξ t ≠ 0) : 0 < ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  sorry

end WL1

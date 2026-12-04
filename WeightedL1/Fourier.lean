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
  intro t
  have h : ((t + 2 * π : ℝ) : ℂ) * I = ↑t * I + 2 * π * I := by push_cast; ring
  simp only [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- `t ↦ e^{ikt}` is `2π`-periodic for an integer frequency `k`. -/
theorem periodic_exp_int_mul (k : ℤ) :
    Function.Periodic (fun t : ℝ => exp (↑k * ↑t * I)) (2 * π) := by
  intro t
  have h : (k : ℂ) * ((t + 2 * π : ℝ) : ℂ) * I = ↑k * ↑t * I + ((k : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  change exp (↑k * ↑(t + 2 * π) * I) = _
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `|e^{ijt}| = 1`. -/
theorem norm_exp_nat_mul (j : ℕ) (t : ℝ) : ‖exp (↑j * ↑t * I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- `|e^{ikt}| = 1`. -/
theorem norm_exp_int_mul (k : ℤ) (t : ℝ) : ‖exp (↑k * ↑t * I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- `conj (e^{ix}) = e^{-ix}` for real `x`. -/
theorem conj_exp_ofReal_mul_I (x : ℝ) : conj (exp (↑x * I)) = exp (-(↑x * I)) := by
  simp [← Complex.exp_conj]

/-- `conj (e^{ijt}) = e^{-ijt}`. -/
theorem conj_exp_nat_mul (j : ℕ) (t : ℝ) : conj (exp (↑j * ↑t * I)) = exp (-(↑j * ↑t * I)) := by
  simp [← Complex.exp_conj]

/-- `conj (e^{ikt}) = e^{-ikt}`. -/
theorem conj_exp_int_mul (k : ℤ) (t : ℝ) : conj (exp (↑k * ↑t * I)) = exp (-(↑k * ↑t * I)) := by
  simp [← Complex.exp_conj]

/-- `∫_a^b e^{iqt} dt = (e^{iqb} - e^{iqa}) / (iq)` for a real frequency `q ≠ 0`. -/
theorem integral_exp_ofReal_mul {q : ℝ} (hq : q ≠ 0) (a b : ℝ) :
    ∫ t in a..b, exp (↑q * ↑t * I) = (exp (↑q * ↑b * I) - exp (↑q * ↑a * I)) / (↑q * I) := by
  have hc : ((q : ℂ) * I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hq) I_ne_zero
  have := integral_exp_mul_complex (a := a) (b := b) hc
  simp_rw [mul_right_comm _ _ I] at this ⊢
  exact this

/-- Orthogonality: `∫₀^{2π} e^{ikt} dt = 2π` if `k = 0` and `0` otherwise. -/
theorem integral_exp_int_mul (k : ℤ) :
    ∫ t in (0 : ℝ)..2 * π, exp (↑k * ↑t * I) = if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : ((k : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    have := integral_exp_mul_complex (a := 0) (b := 2 * π) hc
    simp_rw [mul_right_comm _ _ I] at this ⊢
    rw [this]
    have h1 : (k : ℂ) * I * ↑(2 * π) = ((k : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- `integral_exp_int_mul` for a natural frequency. -/
theorem integral_exp_nat_mul (k : ℕ) :
    ∫ t in (0 : ℝ)..2 * π, exp (↑k * ↑t * I) = if k = 0 then (2 * π : ℂ) else 0 := by
  have := integral_exp_int_mul (k : ℤ)
  push_cast at this
  simpa using this

/-- Orthogonality: `∫₀^{2π} e^{ijt} e^{-ikt} dt = 2π` if `j = k` and `0` otherwise. -/
theorem integral_exp_mul_exp_neg (j k : ℤ) :
    ∫ t in (0 : ℝ)..2 * π, exp (↑j * ↑t * I) * exp (-(↑k * ↑t * I)) =
      if j = k then (2 * π : ℂ) else 0 := by
  have h : ∀ t : ℝ, exp (↑j * ↑t * I) * exp (-(↑k * ↑t * I)) = exp (↑(j - k) * ↑t * I) :=
    fun t => by rw [← Complex.exp_add]; push_cast; ring_nf
  simp_rw [h, integral_exp_int_mul, sub_eq_zero]

/-! ### The phase `ph z = z / |z|` -/

/-- `ph 0 = 0`. -/
@[simp]
theorem ph_zero : ph 0 = 0 := by
  simp [ph]

/-- `|ph z| ≤ 1` (it is `0` at `z = 0`). -/
theorem norm_ph_le_one (z : ℂ) : ‖ph z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · unfold ph
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

/-- `|ph z| = 1` for `z ≠ 0`. -/
theorem norm_ph {z : ℂ} (hz : z ≠ 0) : ‖ph z‖ = 1 := by
  unfold ph
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

/-- `ph (conj z) = conj (ph z)`. -/
theorem ph_conj (z : ℂ) : ph (conj z) = conj (ph z) := by
  unfold ph
  rw [map_div₀, Complex.conj_ofReal, Complex.norm_conj]

/-- `z · conj (ph z) = |z|`. -/
theorem mul_conj_ph (z : ℂ) : z * conj (ph z) = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · unfold ph
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj']
    have : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp

/-- `|z| · ph z = z`. -/
theorem norm_mul_ph (z : ℂ) : (‖z‖ : ℂ) * ph z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · unfold ph
    have : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp

/-- `ph (c z) = c ph z` for `|c| = 1`. -/
theorem ph_mul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) : ph (c * z) = c * ph z := by
  unfold ph
  rw [norm_mul, hc, one_mul, mul_div_assoc]

/-- The phase of a real number is its sign. -/
theorem ph_ofReal (x : ℝ) : ph x = (Real.sign x : ℂ) := by
  unfold ph
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases lt_trichotomy x 0 with h | h | h
  · rw [abs_of_neg h, Real.sign_of_neg h]
    have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne
    push_cast
    field_simp
  · simp [h]
  · rw [abs_of_pos h, Real.sign_of_pos h]
    have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
    push_cast
    field_simp

/-- The phase is measurable (it is continuous off `0`). -/
@[fun_prop]
theorem measurable_ph : Measurable ph := by
  unfold ph; fun_prop

/-- `Re (v · conj (ph u)) = Re (v · conj u) / |u|` (both sides vanish at `u = 0`). -/
theorem re_mul_conj_ph (v u : ℂ) : (v * conj (ph u)).re = (v * conj u).re / ‖u‖ := by
  unfold ph
  rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.div_ofReal_re]

/-! ### Integrability and integrals over `[0, 2π]` -/

/-- A measurable function bounded by a constant is interval integrable. -/
theorem intervalIntegrable_of_norm_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {C : ℝ}
    (hf : AEStronglyMeasurable f volume) (h : ∀ t, ‖f t‖ ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  exact IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const
    hf.restrict (ae_of_all _ h)

/-- A measurable real function bounded by a constant is interval integrable. -/
theorem intervalIntegrable_of_abs_le {σ : ℝ → ℝ} {C : ℝ} (hσm : Measurable σ)
    (hσ : ∀ t, |σ t| ≤ C) (a b : ℝ) : IntervalIntegrable σ volume a b := by
  exact intervalIntegrable_of_norm_le hσm.aestronglyMeasurable
    (fun t => by rw [Real.norm_eq_abs]; exact hσ t) a b

/-- An interval integrable real function times a continuous complex function is interval
integrable. -/
theorem intervalIntegrable_ofReal_mul {σ : ℝ → ℝ} {g : ℝ → ℂ} {a b : ℝ}
    (hσ : IntervalIntegrable σ volume a b) (hg : Continuous g) :
    IntervalIntegrable (fun t => (σ t : ℂ) * g t) volume a b := by
  exact IntervalIntegrable.mul_continuousOn
    (⟨hσ.1.ofReal, hσ.2.ofReal⟩ : IntervalIntegrable (fun t => (σ t : ℂ)) volume a b)
    hg.continuousOn

/-- `∫ Re (c f) = Re (c ∫ f)` for an interval integrable complex function `f`. -/
theorem integral_re_const_mul {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (c : ℂ) : ∫ t in a..b, (c * f t).re = (c * ∫ t in a..b, f t).re := by
  have := intervalIntegral.intervalIntegral_re (hf.const_mul c)
  simp only [RCLike.re_to_complex] at this
  rw [this, intervalIntegral.integral_const_mul]

/-- `|∫_a^b T σ| ≤ M ∫_a^b |T|` when `|σ| ≤ M` (no measurability of `σ` is needed: a
non-integrable product has integral `0`). -/
theorem abs_integral_mul_le {T σ : ℝ → ℝ} {M a b : ℝ} (hab : a ≤ b)
    (hT : IntervalIntegrable T volume a b) (hσ : ∀ t, |σ t| ≤ M) :
    |∫ t in a..b, T t * σ t| ≤ M * ∫ t in a..b, |T t| := by
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun t _ => ?_)
    (hT.abs.const_mul M)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hσ t) (abs_nonneg _)

/-- The integral over a period of a `2π`-periodic function is invariant under translation. -/
theorem integral_comp_add_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f (2 * π)) (θ : ℝ) :
    ∫ t in (0 : ℝ)..2 * π, f (t + θ) = ∫ t in (0 : ℝ)..2 * π, f t := by
  rw [intervalIntegral.integral_comp_add_right f θ, zero_add, add_comm (2 * π) θ]
  have := hf.intervalIntegral_add_eq θ 0
  rw [zero_add] at this
  exact this

/-- The reflection `t ↦ 2π - t` preserves integrals over `[0, 2π]`. -/
theorem integral_comp_two_pi_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ t in (0 : ℝ)..2 * π, f (2 * π - t) = ∫ t in (0 : ℝ)..2 * π, f t := by
  rw [intervalIntegral.integral_comp_sub_left f (2 * π), sub_self, sub_zero]

/-- `∫₀^{2π} f(2t) dt = ∫₀^{2π} f(t) dt` for an integrable `2π`-periodic `f`. -/
theorem integral_comp_two_mul_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f (2 * π)) (hfi : IntervalIntegrable f volume 0 (2 * π)) :
    ∫ t in (0 : ℝ)..2 * π, f (2 * t) = ∫ t in (0 : ℝ)..2 * π, f t := by
  rw [intervalIntegral.integral_comp_mul_left f two_ne_zero, mul_zero]
  have h := hf.intervalIntegral_add_zsmul_eq 2 0 (hf.intervalIntegrable₀ (by positivity) hfi)
  simp only [zero_add] at h
  rw [show (2 : ℝ) * (2 * π) = (2 : ℤ) • (2 * π) by simp, h, two_zsmul, ← two_smul ℝ, smul_smul]
  norm_num

/-! ### Polynomials on the circle -/

/-- A polynomial of degree at most `n` on the circle: `p(e^{it}) = ∑_{j=0}^n a_j e^{ijt}`. -/
theorem eval_circle {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (t : ℝ) :
    p.eval (exp (↑t * I)) = ∑ j ∈ Finset.range (n + 1), p.coeff j * exp (↑j * ↑t * I) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul, mul_assoc]

/-- `t ↦ p(e^{it})` is continuous. -/
theorem continuous_eval_circle (p : ℂ[X]) : Continuous fun t : ℝ => p.eval (exp (↑t * I)) := by
  fun_prop

/-- `t ↦ p(e^{it})` is `2π`-periodic. -/
theorem periodic_eval_circle (p : ℂ[X]) :
    Function.Periodic (fun t : ℝ => p.eval (exp (↑t * I))) (2 * π) := by
  intro t
  exact congrArg p.eval (periodic_exp_ofReal_mul_I t)

/-- A polynomial with real coefficients commutes with conjugation. -/
theorem eval_conj_of_im_coeff {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (z : ℂ) :
    R.eval (conj z) = conj (R.eval z) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, Complex.conj_eq_iff_im.mpr (hR i)]

/-- The coefficients are the Fourier coefficients on the circle:
`a_j = (2π)⁻¹ ∫₀^{2π} p(e^{it}) e^{-ijt} dt`. -/
theorem coeff_eq_integral (p : ℂ[X]) (j : ℕ) :
    p.coeff j =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, p.eval (exp (↑t * I)) * exp (-(↑j * ↑t * I)) := by
  set N := max p.natDegree j
  have hN : p.natDegree ≤ N := le_max_left _ _
  simp_rw [eval_circle hN, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp_rw [mul_assoc (p.coeff _), intervalIntegral.integral_const_mul]
  have key : ∀ i : ℕ, ∫ t in (0 : ℝ)..2 * π, exp (↑i * ↑t * I) * exp (-(↑j * ↑t * I)) =
      if i = j then (2 * π : ℂ) else 0 := by
    intro i
    have := integral_exp_mul_exp_neg (i : ℤ) (j : ℤ)
    push_cast at this
    simpa [Nat.cast_inj] using this
  simp_rw [key, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  have hjN : j < N + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  simp only [hjN, ↓reduceIte]
  field_simp

/-- Each fiber of `t ↦ e^{it}` is countable (a coset of `2πℤ`, or empty). -/
theorem countable_setOf_exp_mul_I_eq (z : ℂ) : {t : ℝ | exp (↑t * I) = z}.Countable := by
  by_cases hne : {t : ℝ | exp (↑t * I) = z}.Nonempty
  · obtain ⟨s, hs⟩ := hne
    refine (Set.countable_range (fun n : ℤ => s + n * (2 * π))).mono ?_
    intro t ht
    have ht' : exp (↑t * I) = exp (↑s * I) := by
      have h1 : exp (↑t * I) = z := ht
      have h2 : exp (↑s * I) = z := hs
      rw [h1, h2]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp ht'
    have h : t = s + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    exact ⟨n, h.symm⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]; exact Set.countable_empty

/-- A nonzero polynomial vanishes at countably many points `e^{it}`, `t ∈ ℝ`. -/
theorem countable_setOf_eval_circle_eq_zero {p : ℂ[X]} (hp : p ≠ 0) :
    {t : ℝ | p.eval (exp (↑t * I)) = 0}.Countable := by
  refine (Set.Countable.biUnion (Finset.countable_toSet p.roots.toFinset)
    fun z _ => countable_setOf_exp_mul_I_eq z).mono ?_
  intro t ht
  have h : p.eval (exp (↑t * I)) = 0 := ht
  simp only [Set.mem_iUnion]
  refine ⟨exp (↑t * I), ?_, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact h

/-- A nonzero polynomial does not vanish at `e^{it}` for almost every `t`. -/
theorem ae_eval_circle_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᵐ t : ℝ, p.eval (exp (↑t * I)) ≠ 0 := by
  have := (countable_setOf_eval_circle_eq_zero hp).ae_notMem volume
  filter_upwards [this] with t ht
  exact ht

/-- The rotated polynomial `p(e^{iτ} z)`. -/
theorem eval_comp_rotate (p : ℂ[X]) (τ : ℝ) (z : ℂ) :
    (p.comp (C (exp (↑τ * I)) * X)).eval z = p.eval (exp (↑τ * I) * z) := by
  simp [Polynomial.eval_comp]

/-! ### The `L¹` norm -/

/-- The `L¹` norm as a complex number. -/
theorem ofReal_l1Norm (p : ℂ[X]) :
    (l1Norm p : ℂ) = (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (‖p.eval (exp (↑t * I))‖ : ℂ) := by
  unfold l1Norm
  rw [Complex.ofReal_mul, Complex.ofReal_inv, intervalIntegral.integral_ofReal]
  push_cast; ring

/-- `t ↦ |p(e^{it})|` is interval integrable (it is continuous). -/
theorem intervalIntegrable_norm_eval_circle (p : ℂ[X]) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖p.eval (exp (↑t * I))‖) volume a b := by
  exact ((continuous_eval_circle p).norm).intervalIntegrable a b

/-- `‖p‖_{L¹} ≥ 0`. -/
theorem l1Norm_nonneg (p : ℂ[X]) : 0 ≤ l1Norm p := by
  exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => norm_nonneg _)

/-- `‖0‖_{L¹} = 0`. -/
@[simp]
theorem l1Norm_zero : l1Norm 0 = 0 := by
  simp [l1Norm]

/-- `|a_j| ≤ ‖p‖_{L¹}`. -/
theorem norm_coeff_le_l1Norm (p : ℂ[X]) (j : ℕ) : ‖p.coeff j‖ ≤ l1Norm p := by
  rw [coeff_eq_integral p j, norm_mul, l1Norm]
  have h2 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
  rw [h2]
  gcongr
  refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans_eq ?_
  congr 1; funext t
  rw [norm_mul, Complex.norm_exp]
  simp

/-- `‖p‖_{L¹} > 0` for `p ≠ 0`. -/
theorem l1Norm_pos {p : ℂ[X]} (hp : p ≠ 0) : 0 < l1Norm p := by
  have h1 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have h2 : 0 < ‖p.coeff p.natDegree‖ := norm_pos_iff.mpr h1
  exact lt_of_lt_of_le h2 (norm_coeff_le_l1Norm p _)

/-- `‖c p‖_{L¹} = |c| ‖p‖_{L¹}`. -/
theorem l1Norm_C_mul (c : ℂ) (p : ℂ[X]) : l1Norm (C c * p) = ‖c‖ * l1Norm p := by
  unfold l1Norm
  simp_rw [eval_mul, eval_C, norm_mul]
  rw [intervalIntegral.integral_const_mul, mul_left_comm]

/-- `‖-p‖_{L¹} = ‖p‖_{L¹}`. -/
@[simp]
theorem l1Norm_neg (p : ℂ[X]) : l1Norm (-p) = l1Norm p := by
  simp [l1Norm]

/-- The triangle inequality `‖p + q‖_{L¹} ≤ ‖p‖_{L¹} + ‖q‖_{L¹}`. -/
theorem l1Norm_add_le (p q : ℂ[X]) : l1Norm (p + q) ≤ l1Norm p + l1Norm q := by
  unfold l1Norm
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [← intervalIntegral.integral_add (intervalIntegrable_norm_eval_circle p _ _)
    (intervalIntegrable_norm_eval_circle q _ _)]
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (intervalIntegrable_norm_eval_circle _ _ _)
    ((intervalIntegrable_norm_eval_circle p _ _).add (intervalIntegrable_norm_eval_circle q _ _))
    fun t _ => ?_
  rw [eval_add]
  exact norm_add_le _ _

/-- The reverse triangle inequality `|‖p‖ - ‖q‖| ≤ ‖p - q‖`. -/
theorem l1Norm_sub_le (p q : ℂ[X]) : |l1Norm p - l1Norm q| ≤ l1Norm (p - q) := by
  rw [abs_sub_le_iff]
  constructor
  · have := l1Norm_add_le (p - q) q
    rw [sub_add_cancel] at this
    linarith
  · have := l1Norm_add_le (q - p) p
    rw [sub_add_cancel, ← neg_sub p q, l1Norm_neg] at this
    linarith

/-- Two polynomials with the same modulus on the circle have the same `L¹` norm. -/
theorem l1Norm_congr {p q : ℂ[X]}
    (h : ∀ t : ℝ, ‖p.eval (exp (↑t * I))‖ = ‖q.eval (exp (↑t * I))‖) : l1Norm p = l1Norm q := by
  unfold l1Norm
  simp_rw [h]

/-- Rotation invariance: `‖p(e^{iτ} ·)‖_{L¹} = ‖p‖_{L¹}`. -/
theorem l1Norm_comp_rotate (p : ℂ[X]) (τ : ℝ) :
    l1Norm (p.comp (C (exp (↑τ * I)) * X)) = l1Norm p := by
  unfold l1Norm; congr 1
  have h : ∀ t : ℝ, ‖(p.comp (C (exp (↑τ * I)) * X)).eval (exp (↑t * I))‖ =
      (fun t : ℝ => ‖p.eval (exp (↑t * I))‖) (t + τ) := by
    intro t; simp only [eval_comp_rotate, ← Complex.exp_add]; congr 3; push_cast; ring
  simp_rw [h]
  exact integral_comp_add_of_periodic ((periodic_eval_circle p).comp _) τ

/-- If `p(z) = c q(e^{iτ} z)` for all `z`, then `‖p‖_{L¹} = |c| ‖q‖_{L¹}`. -/
theorem l1Norm_eq_of_eval_eq {p q : ℂ[X]} {c : ℂ} {τ : ℝ}
    (h : ∀ z, p.eval z = c * q.eval (exp (↑τ * I) * z)) : l1Norm p = ‖c‖ * l1Norm q := by
  have : p = C c * q.comp (C (exp (↑τ * I)) * X) := by
    apply Polynomial.funext
    intro z
    rw [h z, eval_mul, eval_C, eval_comp_rotate]
  rw [this, l1Norm_C_mul, l1Norm_comp_rotate]

/-! ### Conjugate reciprocal polynomials -/

/-- The coefficients of `p*`: `conj a_{n-j}` for `j ≤ n`, `0` for `j > n`. -/
theorem coeff_conjRecip (n : ℕ) (p : ℂ[X]) (j : ℕ) :
    (conjRecip n p).coeff j = if j ≤ n then conj (p.coeff (n - j)) else 0 := by
  unfold conjRecip
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- `deg p* ≤ n`. -/
theorem natDegree_conjRecip_le (n : ℕ) (p : ℂ[X]) : (conjRecip n p).natDegree ≤ n := by
  unfold conjRecip
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ j).trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- `p** = p` for `deg p ≤ n`. -/
theorem conjRecip_conjRecip {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    conjRecip n (conjRecip n p) = p := by
  ext j
  rw [coeff_conjRecip]
  split_ifs with hj
  · simp [coeff_conjRecip, Nat.sub_sub_self hj]
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (not_le.mp hj))).symm

/-- `(p + q)* = p* + q*`. -/
theorem conjRecip_add (n : ℕ) (p q : ℂ[X]) :
    conjRecip n (p + q) = conjRecip n p + conjRecip n q := by
  ext j
  simp only [coeff_add, coeff_conjRecip]
  split_ifs <;> simp

/-- `(c p)* = conj c · p*`. -/
theorem conjRecip_C_mul (n : ℕ) (c : ℂ) (p : ℂ[X]) :
    conjRecip n (C c * p) = C (conj c) * conjRecip n p := by
  ext j
  simp only [coeff_C_mul, coeff_conjRecip]
  split_ifs <;> simp

/-- On the circle, `p*(e^{it}) = e^{int} conj (p(e^{it}))`. -/
theorem conjRecip_eval_circle {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (t : ℝ) :
    (conjRecip n p).eval (exp (↑t * I)) = exp (↑n * ↑t * I) * conj (p.eval (exp (↑t * I))) := by
  rw [eval_circle (natDegree_conjRecip_le n p), eval_circle hp, map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, coeff_conjRecip]
  simp only [Nat.sub_le, ite_true, Nat.sub_sub_self hj', map_mul, conj_exp_nat_mul,
    Nat.cast_sub hj']
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- `‖p*‖_{L¹} = ‖p‖_{L¹}`. -/
theorem l1Norm_conjRecip {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    l1Norm (conjRecip n p) = l1Norm p := by
  refine l1Norm_congr fun t => ?_
  rw [conjRecip_eval_circle hp, norm_mul, Complex.norm_conj, norm_exp_nat_mul, one_mul]

/-- A conjugate reciprocal polynomial relative to `n` has degree at most `n`. -/
theorem natDegree_le_of_conjRecip_eq {n : ℕ} {p : ℂ[X]} (hpc : conjRecip n p = p) :
    p.natDegree ≤ n := by
  exact hpc ▸ natDegree_conjRecip_le n p

/-- The coefficients of a conjugate reciprocal polynomial satisfy `a_{n-j} = conj a_j`. -/
theorem coeff_reflect_of_conjRecip_eq {n : ℕ} {p : ℂ[X]} (hpc : conjRecip n p = p) {j : ℕ}
    (hj : j ≤ n) : p.coeff (n - j) = conj (p.coeff j) := by
  have := congrArg (fun q => q.coeff (n - j)) hpc
  simp only [coeff_conjRecip, Nat.sub_le, ite_true, Nat.sub_sub_self hj] at this
  rw [← this]

/-- A palindromic polynomial with real coefficients is conjugate reciprocal. -/
theorem conjRecip_eq_self {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) :
    conjRecip n R = R := by
  ext j
  rw [coeff_conjRecip]
  split_ifs with hj
  · rw [Complex.conj_eq_iff_im.mpr (hR _), hsymm j hj]
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (not_le.mp hj))).symm

/-- A reference polynomial has real coefficients. -/
theorem IsRefPoly.im_coeff {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) (j : ℕ) :
    (R.coeff j).im = 0 := by
  exact (Complex.nonneg_iff.mp (hR.coeff_nonneg j)).2.symm

/-- A reference polynomial is conjugate reciprocal. -/
theorem IsRefPoly.conjRecip_eq {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) : conjRecip n R = R := by
  exact conjRecip_eq_self hR.natDegree_le hR.im_coeff hR.coeff_symm

/-! ### Fourier coefficients of real functions -/

/-- `σ̂(0)` is the (real) mean of `σ`. -/
theorem fourierCoeffR_zero (σ : ℝ → ℝ) :
    fourierCoeffR σ 0 = (((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, σ t : ℝ) : ℂ) := by
  unfold fourierCoeffR
  simp only [Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
    intervalIntegral.integral_ofReal]
  push_cast; ring

/-- `conj σ̂(k) = (2π)⁻¹ ∫₀^{2π} σ(t) e^{ikt} dt`. -/
theorem conj_fourierCoeffR (σ : ℝ → ℝ) (k : ℤ) :
    conj (fourierCoeffR σ k) =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (σ t : ℂ) * exp (↑k * ↑t * I) := by
  unfold fourierCoeffR
  rw [map_mul, map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat,
    ← intervalIntegral.intervalIntegral_conj]
  congr 2
  funext t
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_mul, map_mul, Complex.conj_I,
    Complex.conj_ofReal, map_intCast, mul_neg, neg_neg]

/-- `σ̂(-k) = conj σ̂(k)` for real `σ`. -/
theorem fourierCoeffR_neg (σ : ℝ → ℝ) (k : ℤ) :
    fourierCoeffR σ (-k) = conj (fourierCoeffR σ k) := by
  rw [conj_fourierCoeffR]
  unfold fourierCoeffR
  congr 2
  funext t
  simp

/-- The Fourier coefficients of `-σ` are `-σ̂`. -/
theorem fourierCoeffR_neg_fun (σ : ℝ → ℝ) (k : ℤ) :
    fourierCoeffR (fun t => -σ t) k = -fourierCoeffR σ k := by
  unfold fourierCoeffR
  simp only [Complex.ofReal_neg, neg_mul, intervalIntegral.integral_neg, mul_neg]

/-- `|σ̂(k)| ≤ 1` when `|σ| ≤ 1`. -/
theorem norm_fourierCoeffR_le {σ : ℝ → ℝ} (hσ : ∀ t, |σ t| ≤ 1) (k : ℤ) :
    ‖fourierCoeffR σ k‖ ≤ 1 := by
  unfold fourierCoeffR
  have h2 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
  rw [norm_mul, h2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := 1)
    (f := fun t : ℝ => (σ t : ℂ) * exp (-(↑k * ↑t * I))) (fun t _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      simpa using hσ t)
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at this
  calc (2 * π)⁻¹ * ‖∫ t in (0 : ℝ)..2 * π, (σ t : ℂ) * exp (-(↑k * ↑t * I))‖
      ≤ (2 * π)⁻¹ * (1 * (2 * π)) := by gcongr
    _ = 1 := by field_simp

/-- The shift formula: for `2π`-periodic `σ`, the Fourier coefficients of `σ(· + θ)` are
`e^{ikθ} σ̂(k)`. -/
theorem fourierCoeffR_shift {σ : ℝ → ℝ} (hσ : Function.Periodic σ (2 * π)) (θ : ℝ) (k : ℤ) :
    fourierCoeffR (fun t => σ (t + θ)) k = exp (↑k * ↑θ * I) * fourierCoeffR σ k := by
  unfold fourierCoeffR
  have hg : Function.Periodic (fun u : ℝ => (σ u : ℂ) * exp (-(↑k * ↑u * I))) (2 * π) := by
    intro u
    simp only [hσ u]
    congr 1
    have := periodic_exp_int_mul (-k) u
    push_cast at this ⊢
    simpa [neg_mul] using this
  have key : ∀ t : ℝ, (σ (t + θ) : ℂ) * exp (-(↑k * ↑t * I)) =
      exp (↑k * ↑θ * I) * ((σ (t + θ) : ℂ) * exp (-(↑k * ↑(t + θ) * I))) := by
    intro t
    push_cast
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  simp_rw [key, intervalIntegral.integral_const_mul, integral_comp_add_of_periodic hg θ]
  ring

/-- The Fourier coefficients of a constant. -/
theorem fourierCoeffR_const (c : ℝ) (k : ℤ) :
    fourierCoeffR (fun _ => c) k = if k = 0 then (c : ℂ) else 0 := by
  unfold fourierCoeffR
  rw [intervalIntegral.integral_const_mul]
  have h : ∀ t : ℝ, exp (-(↑k * ↑t * I)) = exp (↑(-k) * ↑t * I) := fun t => by
    push_cast; ring_nf
  simp_rw [h, integral_exp_int_mul (-k), neg_eq_zero]
  split_ifs with hk
  · field_simp
  · simp

/-- Fourier coefficients only depend on the a.e. class on `(0, 2π]`. -/
theorem fourierCoeffR_congr_ae {σ τ : ℝ → ℝ}
    (h : σ =ᵐ[volume.restrict (Set.Ioc 0 (2 * π))] τ) (k : ℤ) :
    fourierCoeffR σ k = fourierCoeffR τ k := by
  unfold fourierCoeffR
  have h' := (ae_restrict_iff' measurableSet_Ioc).mp h
  have hint : ∫ t in (0 : ℝ)..2 * π, (σ t : ℂ) * exp (-(↑k * ↑t * I)) =
      ∫ t in (0 : ℝ)..2 * π, (τ t : ℂ) * exp (-(↑k * ↑t * I)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h'] with t ht hmem
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hmem
    rw [ht hmem]
  rw [hint]

/-! ### Real trigonometric polynomials -/

/-- A real trigonometric polynomial is continuous. -/
theorem continuous_realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) : Continuous (realTrig d ξ₀ ξ) := by
  unfold realTrig; fun_prop

/-- A real trigonometric polynomial is `2π`-periodic. -/
theorem periodic_realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    Function.Periodic (realTrig d ξ₀ ξ) (2 * π) := by
  intro t; unfold realTrig
  refine congrArg (fun S : ℂ => ξ₀ + 2 * S.re) (Finset.sum_congr rfl fun k _ => ?_)
  have := periodic_exp_int_mul k t
  push_cast at this ⊢
  rw [this]

/-- `T(t) = ξ₀ + ∑_{k=1}^d (ξ_k e^{ikt} + conj ξ_k e^{-ikt})`. -/
theorem ofReal_realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) (t : ℝ) :
    (realTrig d ξ₀ ξ t : ℂ) =
      ξ₀ + ∑ k ∈ Finset.Icc 1 d,
        (ξ k * exp (↑k * ↑t * I) + conj (ξ k) * exp (-(↑k * ↑t * I))) := by
  unfold realTrig
  have h2 : ∀ S : ℂ, ((ξ₀ + 2 * S.re : ℝ) : ℂ) = ξ₀ + (S + conj S) := fun S => by
    rw [Complex.add_conj]; push_cast; ring
  rw [h2, map_sum, ← Finset.sum_add_distrib]
  simp only [map_mul, conj_exp_nat_mul]

/-- Pointwise expansion of `T σ` used in the orthogonality computation. -/
theorem realTrig_mul_eq (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) (σ : ℝ → ℝ) (t : ℝ) :
    realTrig d ξ₀ ξ t * σ t =
      ξ₀ * σ t + 2 * ∑ k ∈ Finset.Icc 1 d, (ξ k * ((σ t : ℂ) * exp (↑k * ↑t * I))).re := by
  unfold realTrig
  rw [add_mul, mul_assoc, ← Complex.re_mul_ofReal,
    Finset.sum_mul (s := Finset.Icc 1 d) (f := fun k => ξ k * exp (↑k * ↑t * I)),
    Complex.re_sum]
  refine congrArg (fun S : ℝ => ξ₀ * σ t + 2 * S) (Finset.sum_congr rfl fun k _ => ?_)
  ring_nf

/-- Fourier orthogonality against an integrable real function:
`(2π)⁻¹ ∫₀^{2π} T σ = ξ₀ Re σ̂(0) + 2 ∑_{k=1}^d Re (ξ_k conj σ̂(k))`. -/
theorem integral_realTrig_mul (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) {σ : ℝ → ℝ}
    (hσ : IntervalIntegrable σ volume 0 (2 * π)) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * σ t =
      ξ₀ * (fourierCoeffR σ 0).re +
        2 * ∑ k ∈ Finset.Icc 1 d, (ξ k * conj (fourierCoeffR σ k)).re := by
  have hk : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ => (σ t : ℂ) * exp (↑k * ↑t * I))
      volume 0 (2 * π) := fun k => intervalIntegrable_ofReal_mul hσ (by fun_prop)
  have hre : ∀ k : ℕ, IntervalIntegrable
      (fun t : ℝ => (ξ k * ((σ t : ℂ) * exp (↑k * ↑t * I))).re) volume 0 (2 * π) :=
    fun k => ⟨((hk k).const_mul (ξ k)).1.re, ((hk k).const_mul (ξ k)).2.re⟩
  have hsum : IntervalIntegrable
      (fun t : ℝ => 2 * ∑ k ∈ Finset.Icc 1 d, (ξ k * ((σ t : ℂ) * exp (↑k * ↑t * I))).re)
      volume 0 (2 * π) := by
    have := IntervalIntegrable.sum (Finset.Icc 1 d) (fun k _ => hre k)
    rw [Finset.sum_fn] at this
    exact this.const_mul 2
  simp_rw [realTrig_mul_eq]
  rw [intervalIntegral.integral_add (hσ.const_mul ξ₀) hsum,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun k _ => hre k]
  simp_rw [integral_re_const_mul (hk _), conj_fourierCoeffR, fourierCoeffR_zero,
    Complex.ofReal_re, Int.cast_natCast]
  have h2 : ((2 * π : ℂ))⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  simp_rw [h2, mul_left_comm (ξ _) (((2 * π)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul,
    ← Finset.mul_sum]
  ring

/-- A real trigonometric polynomial that is not identically zero has positive `L¹` norm. -/
theorem integral_abs_realTrig_pos {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    (h : ∃ t, realTrig d ξ₀ ξ t ≠ 0) : 0 < ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  obtain ⟨t₀, ht₀⟩ := h
  obtain ⟨y, hy, hyt⟩ := (periodic_realTrig d ξ₀ ξ).exists_mem_Ico₀ Real.two_pi_pos t₀
  refine intervalIntegral.integral_pos Real.two_pi_pos
    (continuous_realTrig d ξ₀ ξ).abs.continuousOn (fun x _ => abs_nonneg _)
    ⟨y, Set.Ico_subset_Icc_self hy, abs_pos.mpr ?_⟩
  rw [← hyt]; exact ht₀

/-- A real trigonometric polynomial with the `L¹` norm of a nonzero polynomial is not identically
zero. -/
theorem exists_realTrig_ne_zero_of_l1Norm_eq {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ} {p : ℂ[X]}
    (hp0 : p ≠ 0) (h : l1Norm p = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t|) :
    ∃ t, realTrig d ξ₀ ξ t ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact (l1Norm_pos hp0).ne' (by simp [h, hcon])

end WL1

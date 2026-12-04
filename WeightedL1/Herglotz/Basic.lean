/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Fourier
public import WeightedL1.Jets
public import WeightedL1.Strip
public import WeightedL1.TanSeries

/-!
# M08, part 1. The Herglotz integral `H_*` and Lemma 4.5

The Herglotz integral `herglotz σ` of a bounded measurable real function `σ` (paper (4.6), where it
is written as the power series `σ̂(0) + 2 ∑_{k ≥ 1} σ̂(k) z^k`): its finite expansion with an
explicit remainder, its jet at `0`, its analyticity on `𝔻`, the bound `|Re H_*| < 1`, the Schur
class property of `tan(π/4 · H_*)` and Lemma 4.5 (blueprint `M08_Herglotz.md`, §3).

## Implementation notes

Followed the blueprint. Private helpers: `geom_aux` (geometric identity), `jet_sum_eq` and
`sum_range_succ_eq_add_sum_Icc` (re-indexing of the jet sum), `avg_sigma_mul_sub`, `avg_P_sub`
(shared computation of the two Poisson-average bounds).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-- The Herglotz integral `H_*(z) = (2π)⁻¹ ∫₀^{2π} σ(t) (e^{it} + z) / (e^{it} - z) dt`, equal
on `𝔻` to `σ̂(0) + 2 ∑_{k ≥ 1} σ̂(k) z^k` of (4.6). -/
def herglotz (σ : ℝ → ℝ) (z : ℂ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (σ t : ℂ) * ((exp (↑t * I) + z) / (exp (↑t * I) - z))

/-! ### The kernel `(e^{it} + z) / (e^{it} - z)` -/

/-- `1 - ‖z‖ ≤ ‖e^{it} - z‖`. -/
theorem one_sub_norm_le_norm_exp_sub (t : ℝ) (z : ℂ) : 1 - ‖z‖ ≤ ‖exp (↑t * I) - z‖ := by
  have := norm_sub_norm_le (exp (↑t * I)) z
  rwa [Complex.norm_exp_ofReal_mul_I] at this

/-- For `‖z‖ < 1` the kernel has no pole on the circle: `e^{it} - z ≠ 0`. -/
theorem exp_mul_I_sub_ne_zero (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : exp (↑t * I) - z ≠ 0 := by
  have h := one_sub_norm_le_norm_exp_sub t z
  exact norm_pos_iff.mp (by linarith)

private theorem geom_aux {u : ℂ} (hu : 1 - u ≠ 0) (d : ℕ) :
    u / (1 - u) = ∑ k ∈ Finset.Icc 1 d, u ^ k + u ^ (d + 1) / (1 - u) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1)]
    field_simp
    ring

/-- The finite geometric expansion of the Herglotz kernel, with `u = z e^{-it}`:
`(e^{it} + z)/(e^{it} - z) = 1 + 2 ∑_{k=1}^d z^k e^{-ikt} + 2 u^{d+1}/(1 - u)`. -/
theorem herglotzKernel_expand (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) (d : ℕ) :
    (exp (↑t * I) + z) / (exp (↑t * I) - z) =
      1 + 2 * ∑ k ∈ Finset.Icc 1 d, z ^ k * exp (-(↑k * ↑t * I)) +
        2 * (z * exp (-(↑t * I))) ^ (d + 1) / (1 - z * exp (-(↑t * I))) := by
  set w := exp (↑t * I) with hw
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hnorm : ‖exp (-(↑t * I))‖ = 1 := by
    have : -(↑t * I) = ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hu : ‖z * exp (-(↑t * I))‖ = ‖z‖ := by rw [norm_mul, hnorm, mul_one]
  have h1u : 1 - z * exp (-(↑t * I)) ≠ 0 := by
    intro h
    have : z * exp (-(↑t * I)) = 1 := by linear_combination -h
    have h2 := congrArg norm this
    rw [hu, norm_one] at h2
    linarith
  have hwz : w - z ≠ 0 := exp_mul_I_sub_ne_zero t hz
  have hk : ∀ k : ℕ, z ^ k * exp (-(↑k * ↑t * I)) = (z * exp (-(↑t * I))) ^ k := by
    intro k
    have : exp (-(↑k * ↑t * I)) = exp (-(↑t * I)) ^ k := by
      rw [← Complex.exp_nat_mul]; ring_nf
    rw [this, mul_pow]
  simp only [hk]
  have hg := geom_aux h1u d
  have key : (w + z) / (w - z) = 1 + 2 * (z * exp (-(↑t * I)) / (1 - z * exp (-(↑t * I)))) := by
    rw [Complex.exp_neg, ← hw]
    field_simp
    ring
  rw [key, hg]
  ring

/-- The real part of the Herglotz kernel is bounded below by `(1 - ‖z‖)/(1 + ‖z‖) > 0`. -/
theorem le_re_herglotzKernel (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤ ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re := by
  have := le_re_herglotzRieszKernel (R := 1) (c := 0) (w := z) (z := exp (↑t * I))
    (mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I t)) (mem_ball_zero_iff.2 hz)
  simpa only [sub_zero] using this

/-- The real part of the Herglotz kernel (the Poisson kernel) has mean `1` on the circle. -/
theorem integral_re_herglotzKernel {z : ℂ} (hz : ‖z‖ < 1) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re = 1 := by
  have h := DiffContOnCl.circleAverage_re_herglotzRieszKernel_smul' (c := 0) (R := 1) (w := z)
    (f := fun _ => (1 : ℂ)) (diffContOnCl_const) (mem_ball_zero_iff.2 hz)
  simp only [Real.circleAverage_def, circleMap_zero, Complex.ofReal_one, one_mul, sub_zero,
    Complex.real_smul, mul_one] at h
  rw [intervalIntegral.integral_ofReal] at h
  have h2 : ((((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re : ℝ)) : ℂ) = 1 := by
    push_cast
    simpa using h
  exact_mod_cast h2

/-! ### Expansion, jet and analyticity of `H_*` -/

/-- `H_*(0) = σ̂(0)`. -/
theorem herglotz_zero (σ : ℝ → ℝ) : herglotz σ 0 = fourierCoeffR σ 0 := by
  unfold herglotz fourierCoeffR
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [Complex.exp_ne_zero]

/-- The expansion of `H_*` of order `d` with its remainder integral. -/
theorem herglotz_eq_add_remainder {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) (d : ℕ) :
    herglotz σ z = fourierCoeffR σ 0 + 2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * z ^ k +
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        (σ t : ℂ) * (2 * (z * exp (-(↑t * I))) ^ (d + 1) / (1 - z * exp (-(↑t * I)))) := by
  have hσi := intervalIntegrable_of_abs_le hσm hσ 0 (2 * π)
  have hu : ∀ t : ℝ, ‖z * exp (-(↑t * I))‖ = ‖z‖ := fun t => by
    have : -(↑t * I) = ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1u : ∀ t : ℝ, 1 - z * exp (-(↑t * I)) ≠ 0 := fun t h => by
    have : z * exp (-(↑t * I)) = 1 := by linear_combination -h
    have h2 := congrArg norm this
    rw [hu, norm_one] at h2
    linarith
  have hR : Continuous fun t : ℝ =>
      2 * (z * exp (-(↑t * I))) ^ (d + 1) / (1 - z * exp (-(↑t * I))) :=
    Continuous.div₀ (by fun_prop) (by fun_prop) h1u
  have hint1 : IntervalIntegrable (fun t : ℝ => (σ t : ℂ) * 1) volume 0 (2 * π) :=
    intervalIntegrable_ofReal_mul hσi continuous_const
  have hintk : ∀ k ∈ Finset.Icc 1 d, IntervalIntegrable
      (fun t : ℝ => (2 * z ^ k) * ((σ t : ℂ) * exp (-(↑k * ↑t * I)))) volume 0 (2 * π) :=
    fun k _ => (intervalIntegrable_ofReal_mul hσi (by fun_prop)).const_mul _
  have hintR := intervalIntegrable_ofReal_mul hσi hR
  have hintS : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.Icc 1 d,
      (2 * z ^ k) * ((σ t : ℂ) * exp (-(↑k * ↑t * I)))) volume 0 (2 * π) := by
    simpa [Finset.sum_fn] using IntervalIntegrable.sum (Finset.Icc 1 d) hintk
  have hpt : ∀ t : ℝ, (σ t : ℂ) * ((exp (↑t * I) + z) / (exp (↑t * I) - z)) =
      (σ t : ℂ) * 1 + ∑ k ∈ Finset.Icc 1 d, (2 * z ^ k) * ((σ t : ℂ) * exp (-(↑k * ↑t * I))) +
        (σ t : ℂ) * (2 * (z * exp (-(↑t * I))) ^ (d + 1) / (1 - z * exp (-(↑t * I)))) := by
    intro t
    rw [herglotzKernel_expand t hz d, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold herglotz
  simp only [hpt]
  rw [intervalIntegral.integral_add (hint1.add hintS) hintR,
    intervalIntegral.integral_add hint1 hintS,
    intervalIntegral.integral_finsetSum hintk]
  simp only [intervalIntegral.integral_const_mul]
  have hk : ∀ k ∈ Finset.Icc 1 d, (2 * π : ℂ)⁻¹ * (2 * z ^ k * ∫ t in (0 : ℝ)..2 * π,
      (σ t : ℂ) * exp (-(↑k * ↑t * I))) = 2 * (fourierCoeffR σ k * z ^ k) := by
    intro k _
    unfold fourierCoeffR
    push_cast
    ring
  have h0 : (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (σ t : ℂ) * 1 = fourierCoeffR σ 0 := by
    unfold fourierCoeffR
    simp
  rw [mul_add, mul_add, h0, Finset.mul_sum, Finset.sum_congr rfl hk, ← Finset.mul_sum]

/-- The remainder estimate: `‖H_*(z) - (σ̂(0) + 2 ∑_{k=1}^d σ̂(k) z^k)‖ ≤ 2‖z‖^{d+1}/(1 - ‖z‖)`. -/
theorem norm_herglotz_sub_le {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) (d : ℕ) :
    ‖herglotz σ z - (fourierCoeffR σ 0 + 2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * z ^ k)‖ ≤
      2 * ‖z‖ ^ (d + 1) / (1 - ‖z‖) := by
  rw [herglotz_eq_add_remainder hσm hσ hz d]
  have hu : ∀ t : ℝ, ‖z * exp (-(↑t * I))‖ = ‖z‖ := fun t => by
    have : -(↑t * I) = ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hb : ∀ t : ℝ, ‖(σ t : ℂ) * (2 * (z * exp (-(↑t * I))) ^ (d + 1) /
      (1 - z * exp (-(↑t * I))))‖ ≤ 2 * ‖z‖ ^ (d + 1) / (1 - ‖z‖) := by
    intro t
    have h1 : 1 - ‖z‖ ≤ ‖1 - z * exp (-(↑t * I))‖ := by
      have := norm_sub_norm_le (1 : ℂ) (z * exp (-(↑t * I)))
      rwa [norm_one, hu] at this
    rw [norm_mul, norm_div, norm_mul, norm_pow, hu, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat]
    calc |σ t| * (2 * ‖z‖ ^ (d + 1) / ‖1 - z * exp (-(↑t * I))‖)
        ≤ 1 * (2 * ‖z‖ ^ (d + 1) / (1 - ‖z‖)) := by
          gcongr
          · exact hσ t
      _ = _ := one_mul _
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (f := fun t : ℝ => (σ t : ℂ) * (2 * (z * exp (-(↑t * I))) ^ (d + 1) /
      (1 - z * exp (-(↑t * I))))) (fun t _ => hb t)
  have h2 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
  rw [add_sub_cancel_left, norm_mul, h2]
  calc (2 * π)⁻¹ * ‖∫ t in (0 : ℝ)..2 * π, _‖
      ≤ (2 * π)⁻¹ * (2 * ‖z‖ ^ (d + 1) / (1 - ‖z‖) * |2 * π - 0|) := by gcongr
    _ = _ := by
      rw [sub_zero, abs_of_pos Real.two_pi_pos]
      field_simp

private theorem sum_range_succ_eq_add_sum_Icc (f : ℕ → ℂ) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 d, f k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d + 1) f, zero_add,
    Finset.Ico_add_one_right_eq_Icc]

private theorem jet_sum_eq (a : ℂ) (q : ℕ → ℂ) (d : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (d + 1), (if k = 0 then a else 2 * q k) * z ^ k =
      a + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k := by
  rw [sum_range_succ_eq_add_sum_Icc]
  simp only [ite_true, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have : k ≠ 0 := by simp at hk; omega
  simp [this, mul_assoc]

/-- The jet of `H_*` at `0`: `σ̂(0), 2σ̂(1), …, 2σ̂(d)`. -/
theorem hasJet_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) (d : ℕ) :
    HasJet (herglotz σ) d
      (fun k => if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k) := by
  have hjs : ∀ z : ℂ, ∑ k ∈ Finset.range (d + 1),
      (if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k) * z ^ k =
      fourierCoeffR σ 0 + 2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * z ^ k :=
    fun z => jet_sum_eq _ (fun k => fourierCoeffR σ k) d z
  unfold HasJet
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  have hz' : ‖z‖ < 1 / 2 := mem_ball_zero_iff.1 hz
  rw [hjs z]
  have h := norm_herglotz_sub_le hσm hσ (by linarith : ‖z‖ < 1) d
  rw [norm_pow]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ ‖z‖ ^ (d + 1) := by positivity
  nlinarith

/-- The jet of the polynomial `a + 2 ∑_{k=1}^d q_k z^k` is `a, 2q_1, …, 2q_d`. -/
theorem hasJet_jetPoly (a : ℂ) (q : ℕ → ℂ) (d : ℕ) :
    HasJet (fun z => a + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k) d
      (fun k => if k = 0 then a else 2 * q k) := by
  unfold HasJet
  have : (fun z : ℂ => (a + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k) -
      ∑ k ∈ Finset.range (d + 1), (if k = 0 then a else 2 * q k) * z ^ k) = fun _ => 0 := by
    funext z
    rw [jet_sum_eq, sub_self]
  rw [this]
  exact Asymptotics.isBigO_zero _ _

/-- Taylor coefficients of the polynomial `a + 2 ∑_{j=1}^d q_j z^j`. -/
theorem taylorCoeff_jetPoly (a : ℂ) (q : ℕ → ℂ) (d : ℕ) {k : ℕ} (hk : k ≤ d) :
    taylorCoeff (fun z => a + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j) k =
      if k = 0 then a else 2 * q k := by
  have hA : AnalyticAt ℂ (fun z => a + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j) 0 :=
    (by fun_prop : Differentiable ℂ
      (fun z : ℂ => a + 2 * ∑ j ∈ Finset.Icc 1 d, q j * z ^ j)).analyticAt 0
  exact (hasJet_iff_taylorCoeff hA).1 (hasJet_jetPoly a q d) k hk

/-- **Lemma 4.5 (1)**: `H_*` is analytic on `𝔻`. -/
theorem differentiableOn_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) :
    DifferentiableOn ℂ (herglotz σ) (ball 0 1) := by
  intro z₀ hz₀
  have hz₀' : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀
  set ε : ℝ := (1 - ‖z₀‖) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hσi := intervalIntegrable_of_abs_le hσm hσ 0 (2 * π)
  have hbd : ∀ z ∈ ball z₀ ε, ‖z‖ < 1 ∧ ∀ t : ℝ, ε ≤ ‖exp (↑t * I) - z‖ := by
    intro z hz
    have h1 : ‖z‖ < ‖z₀‖ + ε := by
      have := norm_le_norm_add_norm_sub' z z₀
      have h2 : ‖z - z₀‖ < ε := mem_ball_iff_norm.1 hz
      linarith
    have h3 : ‖z‖ < 1 - ε := by rw [hεdef] at h1 ⊢; linarith
    exact ⟨lt_trans h3 (by linarith),
      fun t => by have := one_sub_norm_le_norm_exp_sub t z; linarith⟩
  have hne : ∀ z ∈ ball z₀ ε, ∀ t : ℝ, exp (↑t * I) - z ≠ 0 := fun z hz t =>
    exp_mul_I_sub_ne_zero t (hbd z hz).1
  have hne0 : ∀ t : ℝ, exp (↑t * I) - z₀ ≠ 0 := fun t => hne z₀ (mem_ball_self hε) t
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π)
    (F := fun (z : ℂ) (t : ℝ) => (σ t : ℂ) * ((exp (↑t * I) + z) / (exp (↑t * I) - z)))
    (F' := fun (z : ℂ) (t : ℝ) => (σ t : ℂ) * (2 * exp (↑t * I) / (exp (↑t * I) - z) ^ 2))
    (x₀ := z₀) (bound := fun _ => 2 / ε ^ 2) (Metric.ball_mem_nhds z₀ hε)
    (Filter.Eventually.of_forall fun z => (by fun_prop : Measurable fun t : ℝ =>
      (σ t : ℂ) * ((exp (↑t * I) + z) / (exp (↑t * I) - z))).aestronglyMeasurable)
    (intervalIntegrable_ofReal_mul hσi
      (Continuous.div₀ (by fun_prop) (by fun_prop) hne0))
    (by fun_prop : Measurable fun t : ℝ =>
      (σ t : ℂ) * (2 * exp (↑t * I) / (exp (↑t * I) - z₀) ^ 2)).aestronglyMeasurable
    (ae_of_all _ fun t _ z hz => ?_) intervalIntegrable_const (ae_of_all _ fun t _ z hz => ?_)
  · have := hderiv.2.const_mul ((2 * π : ℂ)⁻¹)
    exact this.differentiableAt.differentiableWithinAt
  · have hεz := (hbd z hz).2 t
    have hn : ‖(σ t : ℂ) * (2 * exp (↑t * I) / (exp (↑t * I) - z) ^ 2)‖ =
        |σ t| * (2 / ‖exp (↑t * I) - z‖ ^ 2) := by
      rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, mul_one]
    rw [hn]
    calc |σ t| * (2 / ‖exp (↑t * I) - z‖ ^ 2) ≤ 1 * (2 / ε ^ 2) := by gcongr; exact hσ t
      _ = 2 / ε ^ 2 := one_mul _
  · have hz0 := hne z hz t
    have h1 : HasDerivAt (fun x : ℂ => exp (↑t * I) + x) 1 z := (hasDerivAt_id' z).const_add _
    have h2 : HasDerivAt (fun x : ℂ => exp (↑t * I) - x) (-1) z := (hasDerivAt_id' z).const_sub _
    have h3 := (h1.div h2 hz0).const_mul (σ t : ℂ)
    refine h3.congr_deriv ?_
    field_simp
    ring

/-- The Taylor coefficients of `H_*`: `σ̂(0)` and `2σ̂(k)` for `k ≥ 1` (the expansion (4.6)). -/
theorem taylorCoeff_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) (k : ℕ) :
    taylorCoeff (herglotz σ) k = if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k := by
  have hA := (differentiableOn_herglotz hσm hσ).analyticAt (Metric.ball_mem_nhds 0 one_pos)
  exact (hasJet_iff_taylorCoeff hA).1 (hasJet_herglotz hσm hσ k) k le_rfl

/-! ### The real part of `H_*` -/

/-- `Re H_*(z) = (2π)⁻¹ ∫ σ(t) Re((e^{it} + z)/(e^{it} - z)) dt` (the Poisson integral of `σ`). -/
theorem re_herglotz_eq_integral {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (herglotz σ z).re =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, σ t * ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re := by
  have hσi := intervalIntegrable_of_abs_le hσm hσ 0 (2 * π)
  have hK : Continuous fun t : ℝ => (exp (↑t * I) + z) / (exp (↑t * I) - z) :=
    Continuous.div₀ (by fun_prop) (by fun_prop) (fun t => exp_mul_I_sub_ne_zero t hz)
  have hint := intervalIntegrable_ofReal_mul hσi hK
  unfold herglotz
  have h2 : (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, Complex.re_ofReal_mul]
  congr 1
  have := intervalIntegral.intervalIntegral_re hint
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp

/-- The Poisson average of `σ (P - p)` equals `Re H_*(z) - p σ̂(0).re`. -/
private theorem avg_sigma_mul_sub {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) (p : ℝ) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        σ t * (((exp (↑t * I) + z) / (exp (↑t * I) - z)).re - p) =
      (herglotz σ z).re - p * (fourierCoeffR σ 0).re := by
  have hσi := intervalIntegrable_of_abs_le hσm hσ 0 (2 * π)
  have hP : Continuous fun t : ℝ => ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re :=
    Complex.continuous_re.comp
      (Continuous.div₀ (by fun_prop) (by fun_prop) (fun t => exp_mul_I_sub_ne_zero t hz))
  have h1 : IntervalIntegrable (fun t : ℝ => σ t * ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re)
      volume 0 (2 * π) := hσi.mul_continuousOn hP.continuousOn
  have h2 : IntervalIntegrable (fun t : ℝ => σ t * p) volume 0 (2 * π) :=
    hσi.mul_continuousOn continuousOn_const
  have h0 : (fourierCoeffR σ 0).re = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, σ t := by
    rw [fourierCoeffR_zero, Complex.ofReal_re]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const, mul_sub,
    ← re_herglotz_eq_integral hσm hσ hz, h0]
  have : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp

private theorem avg_P_sub {z : ℂ} (hz : ‖z‖ < 1) (p : ℝ) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (((exp (↑t * I) + z) / (exp (↑t * I) - z)).re - p) =
      1 - p := by
  have hP : Continuous fun t : ℝ => ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re :=
    Complex.continuous_re.comp
      (Continuous.div₀ (by fun_prop) (by fun_prop) (fun t => exp_mul_I_sub_ne_zero t hz))
  rw [intervalIntegral.integral_sub (hP.intervalIntegrable _ _) intervalIntegrable_const,
    mul_sub, integral_re_herglotzKernel hz]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp

/-- Quantitative upper bound: `(1-‖z‖)/(1+‖z‖) · (1 - Re σ̂(0)) ≤ 1 - Re H_*(z)`. -/
theorem le_one_sub_re_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ‖z‖) / (1 + ‖z‖) * (1 - (fourierCoeffR σ 0).re) ≤ 1 - (herglotz σ z).re := by
  have hσi := intervalIntegrable_of_abs_le hσm hσ 0 (2 * π)
  have hP : Continuous fun t : ℝ => ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re :=
    Complex.continuous_re.comp
      (Continuous.div₀ (by fun_prop) (by fun_prop) (fun t => exp_mul_I_sub_ne_zero t hz))
  set p : ℝ := (1 - ‖z‖) / (1 + ‖z‖)
  have hPc : Continuous fun t : ℝ => ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re - p :=
    hP.sub continuous_const
  have hmono : ∫ t in (0 : ℝ)..2 * π, σ t * (((exp (↑t * I) + z) / (exp (↑t * I) - z)).re - p) ≤
      ∫ t in (0 : ℝ)..2 * π, (((exp (↑t * I) + z) / (exp (↑t * I) - z)).re - p) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (hσi.mul_continuousOn hPc.continuousOn) (hPc.intervalIntegrable _ _) (fun t _ => ?_)
    have h1 := sub_nonneg.2 (le_re_herglotzKernel t hz)
    have h2 : σ t ≤ 1 := (abs_le.1 (hσ t)).2
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
  rw [avg_sigma_mul_sub hσm hσ hz p, avg_P_sub hz p] at hm
  linarith

/-- Quantitative lower bound: `(1-‖z‖)/(1+‖z‖) · (1 + Re σ̂(0)) ≤ 1 + Re H_*(z)`. -/
theorem le_one_add_re_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ‖z‖) / (1 + ‖z‖) * (1 + (fourierCoeffR σ 0).re) ≤ 1 + (herglotz σ z).re := by
  have hσi := intervalIntegrable_of_abs_le hσm hσ 0 (2 * π)
  have hP : Continuous fun t : ℝ => ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re :=
    Complex.continuous_re.comp
      (Continuous.div₀ (by fun_prop) (by fun_prop) (fun t => exp_mul_I_sub_ne_zero t hz))
  set p : ℝ := (1 - ‖z‖) / (1 + ‖z‖)
  have hPc : Continuous fun t : ℝ => ((exp (↑t * I) + z) / (exp (↑t * I) - z)).re - p :=
    hP.sub continuous_const
  have hmono : ∫ t in (0 : ℝ)..2 * π, -(σ t * (((exp (↑t * I) + z) / (exp (↑t * I) - z)).re - p))
      ≤ ∫ t in (0 : ℝ)..2 * π, (((exp (↑t * I) + z) / (exp (↑t * I) - z)).re - p) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (hσi.mul_continuousOn hPc.continuousOn).neg (hPc.intervalIntegrable _ _) (fun t _ => ?_)
    have h1 := sub_nonneg.2 (le_re_herglotzKernel t hz)
    have h2 : -1 ≤ σ t := (abs_le.1 (hσ t)).1
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
  rw [intervalIntegral.integral_neg, mul_neg, avg_sigma_mul_sub hσm hσ hz p,
    avg_P_sub hz p] at hm
  linarith

/-- **Lemma 4.5 (2)**: `|Re H_*| < 1` on `𝔻` when `0 ≤ σ̂(0) < 1`. -/
theorem abs_re_herglotz_lt_one {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1) :
    ∀ z ∈ ball (0 : ℂ) 1, |(herglotz σ z).re| < 1 := by
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hp : 0 < (1 - ‖z‖) / (1 + ‖z‖) := div_pos (by linarith) (by positivity)
  have ha0 : 0 ≤ (fourierCoeffR σ 0).re := (Complex.nonneg_iff.1 h0).1
  have ha1 : (fourierCoeffR σ 0).re < 1 := by simpa using (Complex.lt_def.1 h1).1
  have h2 := le_one_sub_re_herglotz hσm hσ hz'
  have h3 := le_one_add_re_herglotz hσm hσ hz'
  have h4 := mul_pos hp (by linarith : 0 < 1 - (fourierCoeffR σ 0).re)
  have h5 := mul_pos hp (by linarith : 0 < 1 + (fourierCoeffR σ 0).re)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-! ### Composition with `tan` -/

/-- `tan ∘ f` is analytic at `z₀` if `f` is and `cos (f z₀) ≠ 0`. -/
theorem analyticAt_tan_comp_of_cos_ne_zero {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hc : Complex.cos (f z₀) ≠ 0) : AnalyticAt ℂ (fun z => Complex.tan (f z)) z₀ := by
  exact (analyticAt_tan hc).comp hf

/-- **Lemma 4.5 (4)**: `G = tan(π/4 · H_*)` belongs to the Schur class. -/
theorem schurClass_tan_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1) :
    SchurClass (fun z => Complex.tan (↑π / 4 * herglotz σ z)) := by
  have h := tan_comp_of_abs_re_lt (differentiableOn_herglotz hσm hσ)
    (abs_re_herglotz_lt_one hσm hσ h0 h1)
  exact ⟨h.1, fun z hz => (h.2 z hz).le⟩

/-- **Lemma 4.5 (3)**: `b = tan(π/4 · h)`, `h = μ + 2 ∑_{k=1}^d q_k z^k`, is analytic at `0` (it
suffices that `|μ| < 2`). -/
theorem analyticAt_tan_jetPoly {μ : ℝ} (hμ : |μ| < 2) (q : ℕ → ℂ) (d : ℕ) :
    AnalyticAt ℂ
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))) 0 := by
  have hf : AnalyticAt ℂ (fun z : ℂ => ↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k)) 0 :=
    (by fun_prop : Differentiable ℂ
      (fun z : ℂ => ↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))).analyticAt 0
  have hsum : ∑ k ∈ Finset.Icc 1 d, q k * (0 : ℂ) ^ k = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have : k ≠ 0 := by simp at hk; omega
      simp [zero_pow this]
  have hc : Complex.cos (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * (0 : ℂ) ^ k)) ≠ 0 := by
    apply cos_ne_zero_of_abs_re_lt
    rw [hsum]
    have : (↑π / 4 * ((μ : ℂ) + 2 * 0)).re = π / 4 * μ := by simp
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < π / 4)]
    nlinarith [Real.pi_pos]
  exact analyticAt_tan_comp_of_cos_ne_zero hf hc

/-- **Lemma 4.5** (p. 6): under the hypotheses of Proposition 4.4, (1) `H_*` is analytic on
`𝔻`, (2) `|Re H_*| < 1` on `𝔻`, (3) `b = tan(π/4 · (μ + 2 ∑ q_k z^k))` is analytic near `0`,
(4) `G = tan(π/4 · H_*)` is in the Schur class.  (The hypotheses `σ̂(k) ≥ 0`, `|q_k| ≤ σ̂(k)` of
the paper are not needed here.) -/
theorem lemma4_5 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    (h1 : fourierCoeffR σ 0 < 1) {μ : ℝ} (hμ : ((|μ| : ℝ) : ℂ) ≤ fourierCoeffR σ 0)
    (q : ℕ → ℂ) (d : ℕ) :
    DifferentiableOn ℂ (herglotz σ) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, |(herglotz σ z).re| < 1) ∧
      AnalyticAt ℂ
        (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))) 0 ∧
      SchurClass (fun z => Complex.tan (↑π / 4 * herglotz σ z)) := by
  have h0 : 0 ≤ fourierCoeffR σ 0 :=
    le_trans (Complex.zero_le_real.2 (abs_nonneg μ)) hμ
  have hμ' : |μ| ≤ (fourierCoeffR σ 0).re := (Complex.le_def.1 hμ).1
  have h1' : (fourierCoeffR σ 0).re < 1 := by simpa using (Complex.lt_def.1 h1).1
  exact ⟨differentiableOn_herglotz hσm hσ, abs_re_herglotz_lt_one hσm hσ h0 h1,
    analyticAt_tan_jetPoly (by linarith) q d, schurClass_tan_herglotz hσm hσ h0 h1⟩

end WL1

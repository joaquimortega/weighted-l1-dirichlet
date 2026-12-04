/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Fourier

/-!
# M08, part 3. Analytic functions on circles and the computation (4.17)

Fourier coefficients of `t ↦ H(r e^{it})` for `H` analytic on `𝔻` and `0 < r < 1`, the pairing
of a real trigonometric polynomial `T` with `Re H(r e^{it})` (the computation (4.17) of the
paper), and the passage `r → 1` with the phase choice `μ = σ̂(0) ph(ξ₀)`, `q_k = σ̂(k) ph(ξ_k)`
(blueprint `M08_Herglotz.md`, §5).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### Fourier coefficients of analytic functions on circles -/

/-- For `H` analytic on `𝔻`, `t ↦ H(r e^{it})` is continuous (`0 ≤ r < 1`). -/
theorem continuous_comp_circle_of_differentiableOn {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun t : ℝ => H (↑r * exp (↑t * I)) := by
  refine hH.continuousOn.comp_continuous (by fun_prop) (fun t => ?_)
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr1

/-- Nonnegative frequencies: `(2π)⁻¹ ∫₀^{2π} H(r e^{it}) e^{-ikt} dt = H^{(k)}(0)/k! · r^k`. -/
theorem circleCoeff_eq_taylorCoeff {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, H (↑r * exp (↑t * I)) * exp (-(↑k * ↑t * I)) =
      taylorCoeff H k * ↑r ^ k := by
  have hcl : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have h := circleIntegral_one_div_sub_pow_smul_of_differentiable_on_off_countable (s := ∅)
    (c := 0) (w := 0) (R := r) (f := H) k Set.countable_empty (mem_ball_self hr0)
    (hH.continuousOn.mono hcl) (fun z hz => (hH.differentiableAt
      (isOpen_ball.mem_nhds (hcl (ball_subset_closedBall hz.1)))))
  simp only [circleIntegral, deriv_circleMap, circleMap_zero, sub_zero, smul_eq_mul] at h
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have key : ∀ t : ℝ, ↑r * exp (↑t * I) * I * (1 / (↑r * exp (↑t * I)) ^ (k + 1) *
      H (↑r * exp (↑t * I))) = (I / ↑r ^ k) * (H (↑r * exp (↑t * I)) * exp (-(↑k * ↑t * I))) := by
    intro t
    have he : exp (↑t * I) ≠ 0 := Complex.exp_ne_zero _
    have : exp (-(↑k * ↑t * I)) = (exp (↑t * I) ^ k)⁻¹ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; ring_nf
    rw [this]
    field_simp
    ring
  simp_rw [key] at h
  rw [intervalIntegral.integral_const_mul] at h
  unfold taylorCoeff
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hrk : (r : ℂ) ^ k ≠ 0 := pow_ne_zero _ hr'
  set J := ∫ t in (0 : ℝ)..2 * π, H (↑r * exp (↑t * I)) * exp (-(↑k * ↑t * I))
  have : J = 2 * π * (↑r ^ k) * (iteratedDeriv k H 0 / ↑k.factorial) := by
    have e : I / ↑r ^ k * J = 2 * ↑π * I / ↑k.factorial * iteratedDeriv k H 0 := h
    field_simp at e ⊢
    linear_combination e
  rw [this]
  field_simp

/-- Negative frequencies vanish (Cauchy's theorem): `∫₀^{2π} H(r e^{it}) e^{ikt} dt = 0` for
`k ≥ 1`. -/
theorem circleCoeff_neg_eq_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..2 * π, H (↑r * exp (↑t * I)) * exp (↑k * ↑t * I) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hcl : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hg : DiffContOnCl ℂ (fun z : ℂ => z ^ n * H z) (ball 0 r) := by
    have : DifferentiableOn ℂ (fun z : ℂ => z ^ n * H z) (closedBall 0 r) :=
      (differentiableOn_id.pow n).mul (hH.mono hcl)
    refine ⟨this.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball 0 hr0.ne']
    exact this.continuousOn
  have h := hg.circleIntegral_eq_zero hr0.le
  simp only [circleIntegral, deriv_circleMap, circleMap_zero, smul_eq_mul] at h
  have key : ∀ t : ℝ, ↑r * exp (↑t * I) * I * ((↑r * exp (↑t * I)) ^ n * H (↑r * exp (↑t * I)))
      = (I * ↑r ^ (n + 1)) * (H (↑r * exp (↑t * I)) * exp (↑(n + 1) * ↑t * I)) := by
    intro t
    have : exp (↑(n + 1) * ↑t * I) = exp (↑t * I) ^ (n + 1) := by
      rw [← Complex.exp_nat_mul]; ring_nf
    rw [this]; ring
  simp_rw [key] at h
  rw [intervalIntegral.integral_const_mul] at h
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ hr'))
  · exact_mod_cast h

/-! ### Pairing with a real trigonometric polynomial -/

/-- `(2π)⁻¹ ∫ T(t) H(r e^{it}) dt = ξ₀ a₀ + ∑_{k=1}^d conj(ξ_k) a_k r^k`, `a_k` the Taylor
coefficients of `H`. -/
theorem integral_realTrig_mul_circle {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (realTrig d ξ₀ ξ t : ℂ) * H (↑r * exp (↑t * I)) =
      ξ₀ * taylorCoeff H 0 + ∑ k ∈ Finset.Icc 1 d, conj (ξ k) * taylorCoeff H k * ↑r ^ k := by
  have hc := continuous_comp_circle_of_differentiableOn hH hr0.le hr1
  have hpt : ∀ t : ℝ, (realTrig d ξ₀ ξ t : ℂ) * H (↑r * exp (↑t * I)) =
      ξ₀ * H (↑r * exp (↑t * I)) + ∑ k ∈ Finset.Icc 1 d,
        (ξ k * (H (↑r * exp (↑t * I)) * exp (↑k * ↑t * I)) +
          conj (ξ k) * (H (↑r * exp (↑t * I)) * exp (-(↑k * ↑t * I)))) := by
    intro t
    rw [ofReal_realTrig, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have h1 : ∀ k : ℕ, Continuous fun t : ℝ => H (↑r * exp (↑t * I)) * exp (↑k * ↑t * I) :=
    fun k => hc.mul (by fun_prop)
  have h2 : ∀ k : ℕ, Continuous fun t : ℝ => H (↑r * exp (↑t * I)) * exp (-(↑k * ↑t * I)) :=
    fun k => hc.mul (by fun_prop)
  have hI1 : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ => ξ k * (H (↑r * exp (↑t * I)) *
      exp (↑k * ↑t * I))) volume 0 (2 * π) := fun k =>
    ((h1 k).const_mul (ξ k)).intervalIntegrable _ _
  have hI2 : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ => conj (ξ k) * (H (↑r * exp (↑t * I)) *
      exp (-(↑k * ↑t * I)))) volume 0 (2 * π) := fun k =>
    ((h2 k).const_mul (conj (ξ k))).intervalIntegrable _ _
  simp_rw [hpt]
  have hsum : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.Icc 1 d,
      (ξ k * (H (↑r * exp (↑t * I)) * exp (↑k * ↑t * I)) +
        conj (ξ k) * (H (↑r * exp (↑t * I)) * exp (-(↑k * ↑t * I))))) volume 0 (2 * π) := by
    have := IntervalIntegrable.sum (Finset.Icc 1 d) (fun k _ => (hI1 k).add (hI2 k))
    rwa [Finset.sum_fn] at this
  rw [intervalIntegral.integral_add ((hc.const_mul (ξ₀ : ℂ)).intervalIntegrable _ _) hsum,
    intervalIntegral.integral_finsetSum (fun k _ => (hI1 k).add (hI2 k)),
    intervalIntegral.integral_const_mul]
  have hk0 := circleCoeff_eq_taylorCoeff hH hr0 hr1 0
  simp only [Nat.cast_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, pow_zero] at hk0
  have hterm : ∀ k ∈ Finset.Icc 1 d,
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (ξ k * (H (↑r * exp (↑t * I)) *
        exp (↑k * ↑t * I)) + conj (ξ k) * (H (↑r * exp (↑t * I)) * exp (-(↑k * ↑t * I)))) =
      conj (ξ k) * taylorCoeff H k * ↑r ^ k := by
    intro k hk
    rw [intervalIntegral.integral_add (hI1 k) (hI2 k), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      circleCoeff_neg_eq_zero hH hr0 hr1 (Finset.mem_Icc.1 hk).1, mul_zero, zero_add]
    have := circleCoeff_eq_taylorCoeff hH hr0 hr1 k
    rw [← mul_assoc, mul_comm _ (conj (ξ k)), mul_assoc, this]
    ring
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl hterm, ← hk0]
  ring

/-- The computation (4.17): if `H` is analytic on `𝔻` with `H(z) = μ + 2 ∑_{k=1}^d q_k z^k +
O(z^{d+1})`, then `(2π)⁻¹ ∫ T(t) Re H(r e^{it}) dt = ξ₀ μ + 2 ∑_{k=1}^d Re(ξ_k conj q_k) r^k`. -/
theorem integral_realTrig_mul_re_of_jet {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    {d : ℕ} {μ : ℝ} {q : ℕ → ℂ} (hH0 : taylorCoeff H 0 = μ)
    (hHk : ∀ k ∈ Finset.Icc 1 d, taylorCoeff H k = 2 * q k) (ξ₀ : ℝ) (ξ : ℕ → ℂ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * (H (↑r * exp (↑t * I))).re =
      ξ₀ * μ + 2 * ∑ k ∈ Finset.Icc 1 d, (ξ k * conj (q k)).re * r ^ k := by
  have hc := continuous_comp_circle_of_differentiableOn hH hr0.le hr1
  have h := integral_realTrig_mul_circle hH hr0 hr1 d ξ₀ ξ
  have hint : IntervalIntegrable (fun t : ℝ => (realTrig d ξ₀ ξ t : ℂ) * H (↑r * exp (↑t * I)))
      volume 0 (2 * π) :=
    ((Complex.continuous_ofReal.comp (continuous_realTrig d ξ₀ ξ)).mul hc).intervalIntegrable _ _
  have hre := congrArg Complex.re h
  have h2 : ((2 * π : ℂ))⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have hi := intervalIntegral.intervalIntegral_re hint
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hi
  rw [h2, Complex.re_ofReal_mul, ← hi] at hre
  rw [hre, Complex.add_re, Complex.re_sum, hH0, Complex.re_ofReal_mul, Complex.ofReal_re,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hHk k hk, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have : (conj (ξ k) * (2 * q k)).re = 2 * (ξ k * conj (q k)).re := by
    rw [← Complex.conj_re, map_mul, map_mul, Complex.conj_conj, map_ofNat, mul_comm]
    simp [Complex.mul_re]
    ring
  rw [this]; ring

/-- If `|Re H| ≤ M` on `𝔻`, then `(2π)⁻¹ ∫ T(t) Re H(r e^{it}) dt ≤ M ‖T‖_{L¹}`. -/
theorem integral_realTrig_mul_re_le {H : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, |(H z).re| ≤ M) (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * (H (↑r * exp (↑t * I))).re ≤
      M * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t|) := by
  have hU : ∀ t : ℝ, |(H (↑r * exp (↑t * I))).re| ≤ M := fun t => hM _ (by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1)
  have h := abs_integral_mul_le (by positivity : (0 : ℝ) ≤ 2 * π)
    ((continuous_realTrig d ξ₀ ξ).intervalIntegrable 0 (2 * π)) hU
  have hpi : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  calc (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * (H (↑r * exp (↑t * I))).re
      ≤ (2 * π)⁻¹ * (M * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hpi
    _ = M * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t|) := by ring

/-- `|ξ₀| = |T̂(0)| ≤ ‖T‖_{L¹}`. -/
theorem abs_le_integral_abs_realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    |ξ₀| ≤ (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  have h := integral_realTrig_mul d ξ₀ ξ (σ := fun _ => 1) intervalIntegrable_const
  have hc : ∀ k ∈ Finset.Icc 1 d, (ξ k * conj (fourierCoeffR (fun _ => (1 : ℝ)) k)).re = 0 := by
    intro k hk
    have : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
    simp [fourierCoeffR_const, this]
  rw [Finset.sum_eq_zero hc] at h
  simp only [fourierCoeffR_const, ↓reduceIte] at h
  simp only [mul_zero, add_zero, Complex.ofReal_re, mul_one] at h
  have h2 := abs_integral_mul_le (by positivity : (0 : ℝ) ≤ 2 * π)
    ((continuous_realTrig d ξ₀ ξ).intervalIntegrable 0 (2 * π)) (σ := fun _ => (1 : ℝ))
    (M := 1) (fun _ => by simp)
  simp only [mul_one, one_mul] at h2
  have hpi : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  calc |ξ₀| = |(2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t| := by rw [h]
    _ = (2 * π)⁻¹ * |∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t| := by
        rw [abs_mul, abs_of_pos hpi]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hpi.le

/-- The limit `r → 1⁻` of a polynomial inequality. -/
theorem le_of_forall_Ioo_sum_pow_le {A C : ℝ} {b : ℕ → ℝ} {d : ℕ}
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, A + 2 * ∑ k ∈ Finset.Icc 1 d, b k * r ^ k ≤ C) :
    A + 2 * ∑ k ∈ Finset.Icc 1 d, b k ≤ C := by
  have hcont : Continuous fun r : ℝ => A + 2 * ∑ k ∈ Finset.Icc 1 d, b k * r ^ k := by fun_prop
  have htend := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  simp only [one_pow, mul_one] at htend
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr using h r hr

/-! ### The phase choice `μ = a₀ ph(ξ₀)`, `q_k = a_k ph(ξ_k)` (4.13) -/

/-- For `a ≥ 0`, `a ph(x) = Re(a) · x/|x|` is real (`x` real; both sides vanish at `x = 0`). -/
theorem phaseChoice_mu_eq {a : ℂ} (ha : 0 ≤ a) (x : ℝ) :
    a * ph x = ((a.re * (x / |x|) : ℝ) : ℂ) := by
  have hre : a = ↑a.re := by
    refine Complex.ext (by simp) ?_
    simpa using (Complex.nonneg_iff.1 ha).2.symm
  rw [hre, ph, Complex.norm_real, Real.norm_eq_abs]
  simp only [Complex.ofReal_re]
  push_cast; ring

/-- `|Re(a) · x/|x|| ≤ a` for `a ≥ 0`. -/
theorem phaseChoice_abs_mu_le {a : ℂ} (ha : 0 ≤ a) (x : ℝ) :
    ((|a.re * (x / |x|)| : ℝ) : ℂ) ≤ a := by
  have hre : a.im = 0 := (Complex.nonneg_iff.1 ha).2.symm
  rw [Complex.le_def]
  refine ⟨?_, by simp [hre]⟩
  simp only [Complex.ofReal_re]
  rw [abs_mul, abs_of_nonneg (Complex.nonneg_iff.1 ha).1, abs_div, abs_abs]
  have : |x| / |x| ≤ 1 := div_self_le_one _
  calc a.re * (|x| / |x|) ≤ a.re * 1 := mul_le_mul_of_nonneg_left this (Complex.nonneg_iff.1 ha).1
    _ = a.re := mul_one _

/-- `|a ph(w)| ≤ a` for `a ≥ 0`. -/
theorem phaseChoice_norm_q_le {a : ℂ} (ha : 0 ≤ a) (w : ℂ) : (‖a * ph w‖ : ℂ) ≤ a := by
  have hre : a.im = 0 := (Complex.nonneg_iff.1 ha).2.symm
  rw [Complex.le_def]
  refine ⟨?_, by simp [hre]⟩
  simp only [Complex.ofReal_re]
  have h1 : ‖a‖ = a.re := by
    rw [show a = ↑a.re from Complex.ext (by simp) (by simp [hre]), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Complex.nonneg_iff.1 ha).1]
    simp
  rw [norm_mul, ← h1]
  calc ‖a‖ * ‖ph w‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left (norm_ph_le_one w) (norm_nonneg _)
    _ = ‖a‖ := mul_one _

/-- `x · (a · x/|x|) = a |x|`. -/
theorem phaseChoice_mul_mu (a x : ℝ) : x * (a * (x / |x|)) = a * |x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have : |x| ≠ 0 := abs_ne_zero.2 hx
    field_simp
    rw [sq_abs]; ring

/-- `Re(w conj(a ph(w))) = Re(a) |w|` (for every `a : ℂ`). -/
theorem phaseChoice_re_mul_conj (a w : ℂ) :
    (w * conj (a * ph w)).re = a.re * ‖w‖ := by
  rw [map_mul, mul_left_comm, mul_conj_ph]; simp [Complex.mul_re]

/-- The common core of Corollary 4.7 and Lemma 7.3: if `H` is analytic on `𝔻` with
`|Re H| ≤ M` and Taylor coefficients `μ = σ̂(0) ph(ξ₀)`, `2 q_k = 2 σ̂(k) ph(ξ_k)` (`k ≤ d`), then
`σ̂(0)|ξ₀| + 2 ∑_{k=1}^d σ̂(k)|ξ_k| ≤ M ‖T‖_{L¹}` (pairing with `Re H(r e^{it})`, then `r → 1`). -/
theorem weighted_sum_le_of_abs_re_le {σ : ℝ → ℝ} {d : ℕ} (ξ₀ : ℝ) (ξ : ℕ → ℂ) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, |(H z).re| ≤ M)
    (hH0 : taylorCoeff H 0 = (((fourierCoeffR σ 0).re * (ξ₀ / |ξ₀|) : ℝ) : ℂ))
    (hHk : ∀ k ∈ Finset.Icc 1 d, taylorCoeff H k = 2 * (fourierCoeffR σ k * ph (ξ k))) :
    (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖ ≤
      M * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t|) := by
  apply le_of_forall_Ioo_sum_pow_le
  intro r hr
  have h2 := integral_realTrig_mul_re_le hM d ξ₀ ξ hr.1.le hr.2
  rw [integral_realTrig_mul_re_of_jet hH hH0 hHk ξ₀ ξ hr.1 hr.2, phaseChoice_mul_mu] at h2
  have hs : ∀ k ∈ Finset.Icc 1 d, (ξ k * conj (fourierCoeffR σ k * ph (ξ k))).re * r ^ k =
      (fourierCoeffR σ k).re * ‖ξ k‖ * r ^ k := fun k _ => by rw [phaseChoice_re_mul_conj]
  rwa [Finset.sum_congr rfl hs] at h2

end WL1

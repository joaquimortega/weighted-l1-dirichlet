/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Weights
public import WeightedL1.Herglotz

/-!
# M09. Conjugate reciprocal polynomials

The sign functions `σ_*`, `σ_n`, centred trigonometric polynomials and Proposition 5.1
(blueprint M09, paper §§3–5, TeX lines 187–290 and 587–719).

## Main declarations

* `sigmaEven m R` (`σ_*` of (4.2)) and `sigmaOdd n R` (`σ_n` of (5.4)): measurable, bounded by
  `1`, `2π`-periodic; `σ_n` is `π`-antiperiodic for odd `n`.
* `beta_eq_fourierCoeffR_sigmaEven`, `fourierCoeffR_sigmaEven`: `σ̂_*(k) = β_{m+k}(R)`, and
  `beta_eq_fourierCoeffR_sigmaOdd`, `fourierCoeffR_sigmaOdd`: `σ̂_n(k) = β_{(n+k)/2}(R)` for odd
  `k ≤ n`, `0` for even `k` ((4.3) and (5.7)).
* `realTrig_centeredEven`, `realTrig_centeredOdd`: the centred trigonometric polynomials `T`
  of (3.1) and `V` of (5.2) as `realTrig`, with the `L¹` identities
  `l1Norm_eq_integral_abs_realTrig_even`, `l1Norm_eq_integral_abs_realTrig_odd`.
* `sum_beta_mul_norm_eq_even`, `sum_beta_mul_norm_eq_odd`: the weighted coefficient sum in the
  form of Corollary 4.7.
* `proposition5_1`: the weighted inequality for conjugate reciprocal polynomials.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-- `σ_*(t) = sgn(e^{-imt} R(e^{it}))` of (4.2) (for `n = 2m`). -/
def sigmaEven (m : ℕ) (R : ℂ[X]) (t : ℝ) : ℝ :=
  Real.sign (exp (-(↑m * ↑t * I)) * R.eval (exp (↑t * I))).re

/-- `σ_n(t) = sgn(e^{-int} R(e^{2it}))` of (5.4). -/
def sigmaOdd (n : ℕ) (R : ℂ[X]) (t : ℝ) : ℝ :=
  Real.sign (exp (-(↑n * ↑t * I)) * R.eval (exp (2 * ↑t * I))).re

/-- The coefficients `ξ_k` of the centred odd trigonometric polynomial `V` of (5.2):
`ξ_k = a_{(n+k)/2}` for odd `k` and `ξ_k = 0` for even `k`. -/
def oddCoeff (n : ℕ) (p : ℂ[X]) (k : ℕ) : ℂ :=
  if Odd k then p.coeff ((n + k) / 2) else 0

/-! ### Finite sums over symmetric index ranges -/

/-- Pairing the indices `m + k` and `m - k` in `∑_{j=0}^{2m} f j`. -/
private theorem sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), f j =
      f m + ∑ k ∈ Finset.Icc 1 m, (f (m + k) + f (m - k)) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', ih (fun j => f (j + 1)), Finset.sum_Icc_succ_top (by omega)]
    have h : ∀ k ∈ Finset.Icc 1 m, f (m + k + 1) + f (m - k + 1) =
        f (m + 1 + k) + f (m + 1 - k) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [show m + k + 1 = m + 1 + k by omega, show m - k + 1 = m + 1 - k by omega]
    rw [Finset.sum_congr rfl h, show 2 * m + 1 + 1 = m + 1 + (m + 1) by omega,
      show m + 1 - (m + 1) = 0 by omega]
    abel

/-- Pairing the indices `m + 1 + l` and `m - l` in `∑_{j=0}^{2m+1} f j`. -/
private theorem sum_range_two_mul_add_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 2), f j =
      ∑ l ∈ Finset.range (m + 1), (f (m + 1 + l) + f (m - l)) := by
  induction m generalizing f with
  | zero => simp [Finset.sum_range_succ, add_comm]
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', ih (fun j => f (j + 1)), Finset.sum_range_succ (n := m + 1)]
    have h : ∀ l ∈ Finset.range (m + 1), f (m + 1 + l + 1) + f (m - l + 1) =
        f (m + 1 + 1 + l) + f (m + 1 - l) := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [show m + 1 + l + 1 = m + 1 + 1 + l by omega, show m - l + 1 = m + 1 - l by omega]
    rw [Finset.sum_congr rfl h, show 2 * m + 2 + 1 = m + 1 + 1 + (m + 1) by omega,
      show m + 1 - (m + 1) = 0 by omega]
    abel

/-- A sum over `1 ≤ k ≤ 2m + 1` of a function vanishing at even `k` is a sum over odd `k`. -/
private theorem sum_Icc_of_even_eq_zero {M : Type*} [AddCommMonoid M] {g : ℕ → M}
    (hg : ∀ k, Even k → g k = 0) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * m + 1), g k = ∑ l ∈ Finset.range (m + 1), g (2 * l + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by ring, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ (n := m + 1),
      hg _ ⟨m + 1, by ring⟩, add_zero]
    congr 2

/-! ### Elementary facts on `Real.sign` -/

/-- `Real.sign` is measurable. -/
private theorem measurable_realSign : Measurable Real.sign := by
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- `|sgn x| ≤ 1`. -/
private theorem abs_realSign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-! ### Basic properties of `σ_*` and `σ_n` -/

/-- `σ_*` is measurable. -/
theorem measurable_sigmaEven (m : ℕ) (R : ℂ[X]) : Measurable (sigmaEven m R) := by
  exact measurable_realSign.comp (Continuous.measurable (by fun_prop))

/-- `|σ_*| ≤ 1` everywhere. -/
theorem abs_sigmaEven_le (m : ℕ) (R : ℂ[X]) (t : ℝ) : |sigmaEven m R t| ≤ 1 := by
  exact abs_realSign_le_one _

/-- `σ_*` is `2π`-periodic. -/
theorem sigmaEven_periodic (m : ℕ) (R : ℂ[X]) : Function.Periodic (sigmaEven m R) (2 * π) := by
  intro t
  simp only [sigmaEven]
  have h1 : R.eval (exp (↑(t + 2 * π) * I)) = R.eval (exp (↑t * I)) :=
    periodic_eval_circle R t
  have h2 : exp (-(↑m * ↑(t + 2 * π) * I)) = exp (-(↑m * ↑t * I)) := by
    rw [show -(↑m * ↑(t + 2 * π) * I) =
      -(↑m * ↑t * I) + ((-(m : ℤ) : ℤ) : ℂ) * (2 * ↑π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2]

/-- `σ_n` is measurable. -/
theorem measurable_sigmaOdd (n : ℕ) (R : ℂ[X]) : Measurable (sigmaOdd n R) := by
  exact measurable_realSign.comp (Continuous.measurable (by fun_prop))

/-- `|σ_n| ≤ 1` everywhere. -/
theorem abs_sigmaOdd_le (n : ℕ) (R : ℂ[X]) (t : ℝ) : |sigmaOdd n R t| ≤ 1 := by
  exact abs_realSign_le_one _

/-- `σ_n` is `2π`-periodic (for every `n`). -/
theorem sigmaOdd_periodic (n : ℕ) (R : ℂ[X]) : Function.Periodic (sigmaOdd n R) (2 * π) := by
  intro t
  simp only [sigmaOdd]
  have h1 : exp (2 * ↑(t + 2 * π) * I) = exp (2 * ↑t * I) := by
    rw [show 2 * ↑(t + 2 * π) * I = 2 * ↑t * I + ((2 : ℤ) : ℂ) * (2 * ↑π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2 : exp (-(↑n * ↑(t + 2 * π) * I)) = exp (-(↑n * ↑t * I)) := by
    rw [show -(↑n * ↑(t + 2 * π) * I) =
      -(↑n * ↑t * I) + ((-(n : ℤ) : ℤ) : ℂ) * (2 * ↑π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2]

/-- (5.6): `σ_n(t + π) = -σ_n(t)` for odd `n`. -/
theorem sigmaOdd_antiperiodic {n : ℕ} (hn : Odd n) (R : ℂ[X]) :
    Function.Antiperiodic (sigmaOdd n R) π := by
  obtain ⟨k, rfl⟩ := hn
  intro t
  simp only [sigmaOdd]
  have h1 : exp (2 * ↑(t + π) * I) = exp (2 * ↑t * I) := by
    rw [show 2 * ↑(t + π) * I = 2 * ↑t * I + ((1 : ℤ) : ℂ) * (2 * ↑π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2 : exp (-(↑(2 * k + 1) * ↑(t + π) * I)) = -exp (-(↑(2 * k + 1) * ↑t * I)) := by
    rw [show -(↑(2 * k + 1) * ↑(t + π) * I) = -(↑(2 * k + 1) * ↑t * I) +
      ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * ↑π * I) + ↑π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  rw [h1, h2, neg_mul, Complex.neg_re, Real.sign_neg]

/-! ### Centred trigonometric polynomials -/

/-- `e^{-imt} p(e^{it}) = a_m + ∑_{k=1}^m (a_{m+k} e^{ikt} + a_{m-k} e^{-ikt})` for
`deg p ≤ 2m`. -/
theorem centeredEven_eq_sum {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m) (t : ℝ) :
    exp (-(↑m * ↑t * I)) * p.eval (exp (↑t * I)) =
      p.coeff m + ∑ k ∈ Finset.Icc 1 m,
        (p.coeff (m + k) * exp (↑k * ↑t * I) + p.coeff (m - k) * exp (-(↑k * ↑t * I))) := by
  rw [eval_circle hp, Finset.mul_sum,
    sum_range_two_mul_add_one (fun j => cexp (-(↑m * ↑t * I)) * (p.coeff j * cexp (↑j * ↑t * I)))]
  have hm : cexp (-(↑m * ↑t * I)) * (p.coeff m * cexp (↑m * ↑t * I)) = p.coeff m := by
    rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [hm]
  refine congrArg (p.coeff m + ·) (Finset.sum_congr rfl fun k hk => ?_)
  have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
  have e1 : cexp (-(↑m * ↑t * I)) * cexp (↑(m + k) * ↑t * I) = cexp (↑k * ↑t * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have e2 : cexp (-(↑m * ↑t * I)) * cexp (↑(m - k) * ↑t * I) = cexp (-(↑k * ↑t * I)) := by
    rw [← Complex.exp_add]; push_cast [Nat.cast_sub hkm]; ring_nf
  rw [mul_left_comm, e1, mul_left_comm, e2]

/-- (3.1): for a conjugate reciprocal `p` of degree at most `2m`, `T(t) = e^{-imt} p(e^{it})` is
the real trigonometric polynomial `a_m + 2 Re ∑_{k=1}^m a_{m+k} e^{ikt}`. -/
theorem realTrig_centeredEven {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) (t : ℝ) :
    (realTrig m (p.coeff m).re (fun k => p.coeff (m + k)) t : ℂ) =
      exp (-(↑m * ↑t * I)) * p.eval (exp (↑t * I)) := by
  rw [ofReal_realTrig, centeredEven_eq_sum hp t]
  have hm : ((p.coeff m).re : ℂ) = p.coeff m := by
    have h := coeff_reflect_of_conjRecip_eq hpc (j := m) (by omega)
    rw [show 2 * m - m = m by omega] at h
    exact Complex.conj_eq_iff_re.1 h.symm
  rw [hm]
  refine congrArg (p.coeff m + ·) (Finset.sum_congr rfl fun k hk => ?_)
  have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
  have h := coeff_reflect_of_conjRecip_eq hpc (j := m + k) (by omega)
  rw [show 2 * m - (m + k) = m - k by omega] at h
  rw [h]

/-- `e^{-int} p(e^{2it}) = ∑_{l=0}^m (a_{m+1+l} e^{i(2l+1)t} + a_{m-l} e^{-i(2l+1)t})` for
`n = 2m + 1` and `deg p ≤ n`. -/
theorem centeredOdd_eq_sum {n m : ℕ} (hnm : n = 2 * m + 1) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (t : ℝ) :
    exp (-(↑n * ↑t * I)) * p.eval (exp (2 * ↑t * I)) =
      ∑ l ∈ Finset.range (m + 1),
        (p.coeff (m + 1 + l) * exp ((2 * ↑l + 1) * ↑t * I) +
          p.coeff (m - l) * exp (-((2 * ↑l + 1) * ↑t * I))) := by
  subst hnm
  have h := eval_circle hp (2 * t)
  push_cast at h
  rw [h, Finset.mul_sum, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
    sum_range_two_mul_add_two
      (fun j => cexp (-(↑(2 * m + 1) * ↑t * I)) * (p.coeff j * cexp (↑j * (2 * ↑t) * I)))]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlm : l ≤ m := by have := Finset.mem_range.1 hl; omega
  have e1 : cexp (-(↑(2 * m + 1) * ↑t * I)) * cexp (↑(m + 1 + l) * (2 * ↑t) * I) =
      cexp ((2 * ↑l + 1) * ↑t * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have e2 : cexp (-(↑(2 * m + 1) * ↑t * I)) * cexp (↑(m - l) * (2 * ↑t) * I) =
      cexp (-((2 * ↑l + 1) * ↑t * I)) := by
    rw [← Complex.exp_add]; push_cast [Nat.cast_sub hlm]; ring_nf
  rw [mul_left_comm, e1, mul_left_comm, e2]

/-- (5.2): for odd `n` and a conjugate reciprocal `p` of degree at most `n`,
`V(t) = e^{-int} p(e^{2it})` is the real trigonometric polynomial
`2 Re ∑_{k ≤ n odd} a_{(n+k)/2} e^{ikt}`. -/
theorem realTrig_centeredOdd {n : ℕ} (hn : Odd n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (hpc : conjRecip n p = p) (t : ℝ) :
    (realTrig n 0 (oddCoeff n p) t : ℂ) = exp (-(↑n * ↑t * I)) * p.eval (exp (2 * ↑t * I)) := by
  obtain ⟨m, rfl⟩ := hn
  rw [ofReal_realTrig, centeredOdd_eq_sum rfl hp t, Complex.ofReal_zero, zero_add,
    sum_Icc_of_even_eq_zero (g := fun k => oddCoeff (2 * m + 1) p k * exp (↑k * ↑t * I) +
      conj (oddCoeff (2 * m + 1) p k) * exp (-(↑k * ↑t * I)))]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hlm : l ≤ m := by have := Finset.mem_range.1 hl; omega
    have ho : oddCoeff (2 * m + 1) p (2 * l + 1) = p.coeff (m + 1 + l) := by
      rw [oddCoeff, ite_eq_left_iff.2 (fun h => absurd (odd_two_mul_add_one l) h)]
      congr 1; omega
    have hc := coeff_reflect_of_conjRecip_eq hpc (j := m + 1 + l) (by omega)
    rw [show 2 * m + 1 - (m + 1 + l) = m - l by omega] at hc
    simp only [ho, ← hc]
    push_cast
    rfl
  · intro k hk
    simp [oddCoeff, Nat.not_odd_iff_even.2 hk]

/-- (3.2): `‖p‖_{L¹} = ‖T‖_{L¹}` for a conjugate reciprocal `p` of degree at most `2m`. -/
theorem l1Norm_eq_integral_abs_realTrig_even {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) :
    l1Norm p = (2 * π)⁻¹ *
      ∫ t in (0 : ℝ)..2 * π, |realTrig m (p.coeff m).re (fun k => p.coeff (m + k)) t| := by
  unfold l1Norm
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : ‖cexp (-(↑m * ↑t * I))‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, realTrig_centeredEven hp hpc t, norm_mul, h1,
    one_mul]

/-- (5.3): `‖p‖_{L¹} = ‖V‖_{L¹}` for odd `n` and a conjugate reciprocal `p` of degree at most
`n`. -/
theorem l1Norm_eq_integral_abs_realTrig_odd {n : ℕ} (hn : Odd n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p) :
    l1Norm p = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig n 0 (oddCoeff n p) t| := by
  have hper : Function.Periodic (fun s : ℝ => ‖p.eval (exp (↑s * I))‖) (2 * π) := by
    intro s
    have := periodic_eval_circle p s
    simp only at this ⊢
    rw [this]
  have hint := intervalIntegrable_norm_eval_circle p 0 (2 * π)
  have key := integral_comp_two_mul_of_periodic hper hint
  unfold l1Norm
  rw [← key]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : ‖cexp (-(↑n * ↑t * I))‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, realTrig_centeredOdd hn hp hpc t, norm_mul, h1,
    one_mul]
  push_cast
  rfl

/-! ### The phase of `R` on the circle -/

/-- `R(e^{it}) / |R(e^{it})| = e^{imt} σ_*(t)` **everywhere** (with `ph 0 = 0 = sgn 0`), for `R`
palindromic of degree at most `2m` with real coefficients. -/
theorem ph_eval_circle_eq_sigmaEven {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    (t : ℝ) :
    ph (R.eval (exp (↑t * I))) = exp (↑m * ↑t * I) * sigmaEven m R t := by
  have hc := conjRecip_eq_self hdeg hR hsymm
  have hx := (realTrig_centeredEven hdeg hc t).symm
  set x := realTrig m (R.coeff m).re (fun k => R.coeff (m + k)) t
  have h1 : R.eval (exp (↑t * I)) = exp (↑m * ↑t * I) * ↑x := by
    rw [← hx, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have h2 : sigmaEven m R t = Real.sign x := by
    simp only [sigmaEven, hx, Complex.ofReal_re]
  have h3 : ‖exp (↑m * ↑t * I)‖ = 1 := by
    rw [show (↑m * ↑t * I : ℂ) = ↑((m : ℝ) * t) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, ph_mul_of_norm_eq_one h3, ph_ofReal, h2]

/-- (5.4): `R(e^{2it}) / |R(e^{2it})| = e^{int} σ_n(t)` everywhere, for odd `n` and `R`
palindromic of degree at most `n` with real coefficients. -/
theorem ph_eval_circle_eq_sigmaOdd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) (t : ℝ) :
    ph (R.eval (exp (2 * ↑t * I))) = exp (↑n * ↑t * I) * sigmaOdd n R t := by
  have hc := conjRecip_eq_self hdeg hR hsymm
  have hx := (realTrig_centeredOdd hn hdeg hc t).symm
  set x := realTrig n 0 (oddCoeff n R) t
  have h1 : R.eval (exp (2 * ↑t * I)) = exp (↑n * ↑t * I) * ↑x := by
    rw [← hx, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have h2 : sigmaOdd n R t = Real.sign x := by
    simp only [sigmaOdd, hx, Complex.ofReal_re]
  have h3 : ‖exp (↑n * ↑t * I)‖ = 1 := by
    rw [show (↑n * ↑t * I : ℂ) = ↑((n : ℝ) * t) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, ph_mul_of_norm_eq_one h3, ph_ofReal, h2]

/-! ### Fourier coefficients of `σ_*` and `σ_n` -/

/-- `β_j(R) = σ̂_*(m - j)` for every `j` (the identity before (4.3)). -/
theorem beta_eq_fourierCoeffR_sigmaEven {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    (j : ℕ) :
    beta R j = fourierCoeffR (sigmaEven m R) ((m : ℤ) - j) := by
  unfold beta fourierCoeffR
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hconj : conj (exp (↑m * ↑t * I)) = exp (-(↑m * ↑t * I)) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_mul]
  have e : exp (↑j * ↑t * I) * exp (-(↑m * ↑t * I)) =
      exp (-(↑((m : ℤ) - j : ℤ) * ↑t * I)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [ph_eval_circle_eq_sigmaEven hdeg hR hsymm t, map_mul, Complex.conj_ofReal, hconj, ← e]
  ring

/-- (4.3): `σ̂_*(k) = β_{m+k}(R)` for `0 ≤ k ≤ m`. -/
theorem fourierCoeffR_sigmaEven {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    {k : ℕ} (hk : k ≤ m) :
    fourierCoeffR (sigmaEven m R) k = beta R (m + k) := by
  have h1 := beta_eq_fourierCoeffR_sigmaEven hdeg hR hsymm (m - k)
  have h2 := lemma2_1_symm hdeg hR hsymm (j := m - k) (by omega)
  rw [show 2 * m - (m - k) = m + k by omega] at h2
  rw [show ((m : ℤ) - ((m - k : ℕ) : ℤ)) = (k : ℤ) by omega] at h1
  rw [← h1, h2]

/-- `σ̂_*(0) = β_m(R)`. -/
theorem fourierCoeffR_sigmaEven_zero {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j) :
    fourierCoeffR (sigmaEven m R) 0 = beta R m := by
  simpa using fourierCoeffR_sigmaEven hdeg hR hsymm (Nat.zero_le m)

/-- `β_j(R) = σ̂_n(n - 2j)` for every `j` (the identity before (5.5)). -/
theorem beta_eq_fourierCoeffR_sigmaOdd {n : ℕ} (hn : Odd n) {R : ℂ[X]}
    (hdeg : R.natDegree ≤ n) (hR : ∀ j, (R.coeff j).im = 0)
    (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) (j : ℕ) :
    beta R j = fourierCoeffR (sigmaOdd n R) ((n : ℤ) - 2 * j) := by
  have hper : Function.Periodic (fun s : ℝ => exp (↑j * ↑s * I) *
      conj (ph (R.eval (exp (↑s * I))))) (2 * π) := by
    intro s
    have h1 : exp (↑j * ↑(s + 2 * π) * I) = exp (↑j * ↑s * I) := by
      rw [show ↑j * ↑(s + 2 * π) * I = ↑j * ↑s * I + ((j : ℤ) : ℂ) * (2 * ↑π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h2 := periodic_eval_circle R s
    simp only at h2 ⊢
    rw [h1, h2]
  have hint := intervalIntegrable_beta_integrand R j 0 (2 * π)
  have key := integral_comp_two_mul_of_periodic hper hint
  change (2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..2 * π, exp (↑j * ↑s * I) *
      conj (ph (R.eval (exp (↑s * I)))) = _
  rw [← key]
  unfold fourierCoeffR
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hconj : conj (exp (↑n * ↑t * I)) = exp (-(↑n * ↑t * I)) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_mul]
  have e : exp (↑j * (2 * ↑t) * I) * exp (-(↑n * ↑t * I)) =
      exp (-((↑n - 2 * ↑j) * ↑t * I)) := by
    rw [← Complex.exp_add]; ring_nf
  push_cast
  rw [ph_eval_circle_eq_sigmaOdd hn hdeg hR hsymm t, map_mul, Complex.conj_ofReal, hconj, ← e]
  ring

/-- The Fourier coefficients of `-σ` are `-σ̂`. -/
private theorem fourierCoeffR_fun_neg (σ : ℝ → ℝ) (k : ℤ) :
    fourierCoeffR (fun t => -σ t) k = -fourierCoeffR σ k := by
  unfold fourierCoeffR
  simp only [Complex.ofReal_neg, neg_mul, intervalIntegral.integral_neg, mul_neg]

/-- `σ̂_n(k) = 0` for even `k` and odd `n` (consequence of (5.6)). -/
theorem fourierCoeffR_sigmaOdd_of_even {n : ℕ} (hn : Odd n) (R : ℂ[X]) {k : ℤ} (hk : Even k) :
    fourierCoeffR (sigmaOdd n R) k = 0 := by
  obtain ⟨l, rfl⟩ := hk
  have h := fourierCoeffR_shift (sigmaOdd_periodic n R) π (l + l)
  have hf : (fun t => sigmaOdd n R (t + π)) = fun t => -sigmaOdd n R t :=
    funext (sigmaOdd_antiperiodic hn R)
  rw [hf, fourierCoeffR_fun_neg] at h
  have he : exp (↑(l + l : ℤ) * ↑π * I) = 1 := by
    rw [show (↑(l + l : ℤ) * ↑π * I : ℂ) = (l : ℤ) * (2 * ↑π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [he, one_mul] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- (5.7), odd `k`: `σ̂_n(k) = β_{(n+k)/2}(R)` for odd `k ≤ n`. -/
theorem fourierCoeffR_sigmaOdd_of_odd {n : ℕ} (hn : Odd n) {R : ℂ[X]}
    (hdeg : R.natDegree ≤ n) (hR : ∀ j, (R.coeff j).im = 0)
    (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {k : ℕ} (hk : Odd k) (hkn : k ≤ n) :
    fourierCoeffR (sigmaOdd n R) k = beta R ((n + k) / 2) := by
  have hev : Even (n - k) := Nat.Odd.sub_odd hn hk
  have h2 : 2 * ((n - k) / 2) = n - k := Nat.two_mul_div_two_of_even hev
  have h1 := beta_eq_fourierCoeffR_sigmaOdd hn hdeg hR hsymm ((n - k) / 2)
  rw [show ((n : ℤ) - 2 * (((n - k) / 2 : ℕ) : ℤ)) = (k : ℤ) by omega] at h1
  have h3 := lemma2_1_symm hdeg hR hsymm (j := (n - k) / 2) (by omega)
  rw [show n - (n - k) / 2 = (n + k) / 2 by omega] at h3
  rw [← h1, h3]

/-- (5.7): `σ̂_n(k) = β_{(n+k)/2}(R)` for odd `k` and `0` for even `k`, `0 ≤ k ≤ n`. -/
theorem fourierCoeffR_sigmaOdd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {k : ℕ}
    (hkn : k ≤ n) :
    fourierCoeffR (sigmaOdd n R) k = if Odd k then beta R ((n + k) / 2) else 0 := by
  split_ifs with hk
  · exact fourierCoeffR_sigmaOdd_of_odd hn hdeg hR hsymm hk hkn
  · exact fourierCoeffR_sigmaOdd_of_even hn R (Even.natCast (Nat.not_odd_iff_even.1 hk))

/-! ### The weighted coefficient sums -/

/-- The weighted sum of a conjugate reciprocal `p` of degree at most `2m` in the form of
Corollary 4.7 for `T` and `σ_*` (the last equality of (5.1)). -/
theorem sum_beta_mul_norm_eq_even {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    {p : ℂ[X]} (hpc : conjRecip (2 * m) p = p) :
    ∑ j ∈ Finset.range (2 * m + 1), (beta R j).re * ‖p.coeff j‖ =
      (fourierCoeffR (sigmaEven m R) 0).re * |(p.coeff m).re| +
        2 * ∑ k ∈ Finset.Icc 1 m, (fourierCoeffR (sigmaEven m R) k).re * ‖p.coeff (m + k)‖ := by
  have him : (p.coeff m).im = 0 := by
    have h := coeff_reflect_of_conjRecip_eq hpc (j := m) (by omega)
    rw [show 2 * m - m = m by omega] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  rw [fourierCoeffR_sigmaEven_zero hdeg hR hsymm, Complex.abs_re_eq_norm.2 him,
    sum_range_two_mul_add_one (fun j => (beta R j).re * ‖p.coeff j‖), Finset.mul_sum]
  have hz : (beta R m).re * ‖p.coeff m‖ = (beta R m).re * ‖p.coeff m‖ := rfl
  rw [← hz]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_)
  have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
  rw [fourierCoeffR_sigmaEven hdeg hR hsymm hkm]
  have hb := lemma2_1_symm hdeg hR hsymm (j := m + k) (by omega)
  rw [show 2 * m - (m + k) = m - k by omega] at hb
  have hc := coeff_reflect_of_conjRecip_eq hpc (j := m + k) (by omega)
  rw [show 2 * m - (m + k) = m - k by omega] at hc
  rw [hb, hc, Complex.norm_conj]
  ring

/-- The weighted sum of a conjugate reciprocal `p` of odd degree bound `n` in the form of
Corollary 4.7 for `V` and `σ_n` (the last equalities of (5.8)). -/
theorem sum_beta_mul_norm_eq_odd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {p : ℂ[X]}
    (hpc : conjRecip n p = p) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ =
      (fourierCoeffR (sigmaOdd n R) 0).re * |(0 : ℝ)| +
        2 * ∑ k ∈ Finset.Icc 1 n, (fourierCoeffR (sigmaOdd n R) k).re * ‖oddCoeff n p k‖ := by
  obtain ⟨m, rfl⟩ := hn
  have hn' : Odd (2 * m + 1) := odd_two_mul_add_one m
  rw [abs_zero, mul_zero, zero_add,
    sum_Icc_of_even_eq_zero (g := fun k => (fourierCoeffR (sigmaOdd (2 * m + 1) R) k).re *
      ‖oddCoeff (2 * m + 1) p k‖),
    show 2 * m + 1 + 1 = 2 * m + 2 by ring,
    sum_range_two_mul_add_two (fun j => (beta R j).re * ‖p.coeff j‖), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hlm : l ≤ m := by have := Finset.mem_range.1 hl; omega
    have ho : oddCoeff (2 * m + 1) p (2 * l + 1) = p.coeff (m + 1 + l) := by
      rw [oddCoeff, ite_eq_left_iff.2 (fun h => absurd (odd_two_mul_add_one l) h)]
      congr 1; omega
    rw [fourierCoeffR_sigmaOdd_of_odd hn' hdeg hR hsymm (odd_two_mul_add_one l) (by omega), ho,
      show (2 * m + 1 + (2 * l + 1)) / 2 = m + 1 + l by omega]
    have hb := lemma2_1_symm hdeg hR hsymm (j := m + 1 + l) (by omega)
    rw [show 2 * m + 1 - (m + 1 + l) = m - l by omega] at hb
    have hc := coeff_reflect_of_conjRecip_eq hpc (j := m + 1 + l) (by omega)
    rw [show 2 * m + 1 - (m + 1 + l) = m - l by omega] at hc
    rw [hb, hc, Complex.norm_conj]
    ring
  · intro k hk
    simp [oddCoeff, Nat.not_odd_iff_even.2 hk]

/-! ### Proposition 5.1 -/

/-- Proposition 5.1, even case `n = 2m` (including `m = 0`), (5.1). -/
theorem proposition5_1_even {m : ℕ} {R : ℂ[X]} (hR : IsRefPoly (2 * m) R)
    (hβ : ∀ j ≤ 2 * m, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) :
    ∑ j ∈ Finset.range (2 * m + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := by
  have hRim := hR.im_coeff
  have h0 : 0 ≤ fourierCoeffR (sigmaEven m R) 0 := by
    rw [fourierCoeffR_sigmaEven_zero hR.natDegree_le hRim hR.coeff_symm]
    exact hβ m (by omega)
  have hk : ∀ k ∈ Finset.Icc 1 m, 0 ≤ fourierCoeffR (sigmaEven m R) k := by
    intro k hk
    have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
    rw [fourierCoeffR_sigmaEven hR.natDegree_le hRim hR.coeff_symm hkm]
    exact hβ (m + k) (by omega)
  have := corollary4_7 (measurable_sigmaEven m R) (abs_sigmaEven_le m R) h0 hk
    (p.coeff m).re (fun k => p.coeff (m + k))
  rw [sum_beta_mul_norm_eq_even hR.natDegree_le hRim hR.coeff_symm hpc,
    l1Norm_eq_integral_abs_realTrig_even hp hpc]
  exact this

/-- Proposition 5.1, odd case, (5.8). -/
theorem proposition5_1_odd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := by
  have hRim := hR.im_coeff
  have h0 : 0 ≤ fourierCoeffR (sigmaOdd n R) 0 := by
    rw [fourierCoeffR_sigmaOdd_of_even hn R (by simp)]
  have hk : ∀ k ∈ Finset.Icc 1 n, 0 ≤ fourierCoeffR (sigmaOdd n R) k := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.1 hk).2
    rw [fourierCoeffR_sigmaOdd hn hR.natDegree_le hRim hR.coeff_symm hkn]
    split_ifs
    · exact hβ _ (by omega)
    · exact le_refl 0
  have := corollary4_7 (measurable_sigmaOdd n R) (abs_sigmaOdd_le n R) h0 hk 0 (oddCoeff n p)
  rw [sum_beta_mul_norm_eq_odd hn hR.natDegree_le hRim hR.coeff_symm hpc,
    l1Norm_eq_integral_abs_realTrig_odd hn hp hpc]
  exact this

/-- **Proposition 5.1** (p. 9): if `β_j(R) ≥ 0` for `j ≤ n`, every conjugate reciprocal `p` of
degree at most `n` satisfies `‖p‖_{L¹} ≥ ∑_{j=0}^n β_j(R)|a_j|`. -/
theorem proposition5_1 {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) (hβ : ∀ j ≤ n, 0 ≤ beta R j)
    {p : ℂ[X]} (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact proposition5_1_even hR hβ hp hpc
  · exact proposition5_1_odd (odd_two_mul_add_one m) hR hβ hp hpc

end WL1

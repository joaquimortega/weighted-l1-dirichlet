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
  sorry

/-- Pairing the indices `m + 1 + l` and `m - l` in `∑_{j=0}^{2m+1} f j`. -/
private theorem sum_range_two_mul_add_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 2), f j =
      ∑ l ∈ Finset.range (m + 1), (f (m + 1 + l) + f (m - l)) := by
  sorry

/-- A sum over `1 ≤ k ≤ 2m + 1` of a function vanishing at even `k` is a sum over odd `k`. -/
private theorem sum_Icc_of_even_eq_zero {M : Type*} [AddCommMonoid M] {g : ℕ → M}
    (hg : ∀ k, Even k → g k = 0) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * m + 1), g k = ∑ l ∈ Finset.range (m + 1), g (2 * l + 1) := by
  sorry

/-! ### Elementary facts on `Real.sign` -/

/-- `Real.sign` is measurable. -/
private theorem measurable_realSign : Measurable Real.sign := by
  sorry

/-- `|sgn x| ≤ 1`. -/
private theorem abs_realSign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  sorry

/-! ### Basic properties of `σ_*` and `σ_n` -/

/-- `σ_*` is measurable. -/
theorem measurable_sigmaEven (m : ℕ) (R : ℂ[X]) : Measurable (sigmaEven m R) := by
  sorry

/-- `|σ_*| ≤ 1` everywhere. -/
theorem abs_sigmaEven_le (m : ℕ) (R : ℂ[X]) (t : ℝ) : |sigmaEven m R t| ≤ 1 := by
  sorry

/-- `σ_*` is `2π`-periodic. -/
theorem sigmaEven_periodic (m : ℕ) (R : ℂ[X]) : Function.Periodic (sigmaEven m R) (2 * π) := by
  sorry

/-- `σ_n` is measurable. -/
theorem measurable_sigmaOdd (n : ℕ) (R : ℂ[X]) : Measurable (sigmaOdd n R) := by
  sorry

/-- `|σ_n| ≤ 1` everywhere. -/
theorem abs_sigmaOdd_le (n : ℕ) (R : ℂ[X]) (t : ℝ) : |sigmaOdd n R t| ≤ 1 := by
  sorry

/-- `σ_n` is `2π`-periodic (for every `n`). -/
theorem sigmaOdd_periodic (n : ℕ) (R : ℂ[X]) : Function.Periodic (sigmaOdd n R) (2 * π) := by
  sorry

/-- (5.6): `σ_n(t + π) = -σ_n(t)` for odd `n`. -/
theorem sigmaOdd_antiperiodic {n : ℕ} (hn : Odd n) (R : ℂ[X]) :
    Function.Antiperiodic (sigmaOdd n R) π := by
  sorry

/-! ### Centred trigonometric polynomials -/

/-- `e^{-imt} p(e^{it}) = a_m + ∑_{k=1}^m (a_{m+k} e^{ikt} + a_{m-k} e^{-ikt})` for
`deg p ≤ 2m`. -/
theorem centeredEven_eq_sum {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m) (t : ℝ) :
    exp (-(↑m * ↑t * I)) * p.eval (exp (↑t * I)) =
      p.coeff m + ∑ k ∈ Finset.Icc 1 m,
        (p.coeff (m + k) * exp (↑k * ↑t * I) + p.coeff (m - k) * exp (-(↑k * ↑t * I))) := by
  sorry

/-- (3.1): for a conjugate reciprocal `p` of degree at most `2m`, `T(t) = e^{-imt} p(e^{it})` is
the real trigonometric polynomial `a_m + 2 Re ∑_{k=1}^m a_{m+k} e^{ikt}`. -/
theorem realTrig_centeredEven {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) (t : ℝ) :
    (realTrig m (p.coeff m).re (fun k => p.coeff (m + k)) t : ℂ) =
      exp (-(↑m * ↑t * I)) * p.eval (exp (↑t * I)) := by
  sorry

/-- `e^{-int} p(e^{2it}) = ∑_{l=0}^m (a_{m+1+l} e^{i(2l+1)t} + a_{m-l} e^{-i(2l+1)t})` for
`n = 2m + 1` and `deg p ≤ n`. -/
theorem centeredOdd_eq_sum {n m : ℕ} (hnm : n = 2 * m + 1) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (t : ℝ) :
    exp (-(↑n * ↑t * I)) * p.eval (exp (2 * ↑t * I)) =
      ∑ l ∈ Finset.range (m + 1),
        (p.coeff (m + 1 + l) * exp ((2 * ↑l + 1) * ↑t * I) +
          p.coeff (m - l) * exp (-((2 * ↑l + 1) * ↑t * I))) := by
  sorry

/-- (5.2): for odd `n` and a conjugate reciprocal `p` of degree at most `n`,
`V(t) = e^{-int} p(e^{2it})` is the real trigonometric polynomial
`2 Re ∑_{k ≤ n odd} a_{(n+k)/2} e^{ikt}`. -/
theorem realTrig_centeredOdd {n : ℕ} (hn : Odd n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (hpc : conjRecip n p = p) (t : ℝ) :
    (realTrig n 0 (oddCoeff n p) t : ℂ) = exp (-(↑n * ↑t * I)) * p.eval (exp (2 * ↑t * I)) := by
  sorry

/-- (3.2): `‖p‖_{L¹} = ‖T‖_{L¹}` for a conjugate reciprocal `p` of degree at most `2m`. -/
theorem l1Norm_eq_integral_abs_realTrig_even {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) :
    l1Norm p = (2 * π)⁻¹ *
      ∫ t in (0 : ℝ)..2 * π, |realTrig m (p.coeff m).re (fun k => p.coeff (m + k)) t| := by
  sorry

/-- (5.3): `‖p‖_{L¹} = ‖V‖_{L¹}` for odd `n` and a conjugate reciprocal `p` of degree at most
`n`. -/
theorem l1Norm_eq_integral_abs_realTrig_odd {n : ℕ} (hn : Odd n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p) :
    l1Norm p = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig n 0 (oddCoeff n p) t| := by
  sorry

/-! ### The phase of `R` on the circle -/

/-- `R(e^{it}) / |R(e^{it})| = e^{imt} σ_*(t)` **everywhere** (with `ph 0 = 0 = sgn 0`), for `R`
palindromic of degree at most `2m` with real coefficients. -/
theorem ph_eval_circle_eq_sigmaEven {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    (t : ℝ) :
    ph (R.eval (exp (↑t * I))) = exp (↑m * ↑t * I) * sigmaEven m R t := by
  sorry

/-- (5.4): `R(e^{2it}) / |R(e^{2it})| = e^{int} σ_n(t)` everywhere, for odd `n` and `R`
palindromic of degree at most `n` with real coefficients. -/
theorem ph_eval_circle_eq_sigmaOdd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) (t : ℝ) :
    ph (R.eval (exp (2 * ↑t * I))) = exp (↑n * ↑t * I) * sigmaOdd n R t := by
  sorry

/-! ### Fourier coefficients of `σ_*` and `σ_n` -/

/-- `β_j(R) = σ̂_*(m - j)` for every `j` (the identity before (4.3)). -/
theorem beta_eq_fourierCoeffR_sigmaEven {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    (j : ℕ) :
    beta R j = fourierCoeffR (sigmaEven m R) ((m : ℤ) - j) := by
  sorry

/-- (4.3): `σ̂_*(k) = β_{m+k}(R)` for `0 ≤ k ≤ m`. -/
theorem fourierCoeffR_sigmaEven {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    {k : ℕ} (hk : k ≤ m) :
    fourierCoeffR (sigmaEven m R) k = beta R (m + k) := by
  sorry

/-- `σ̂_*(0) = β_m(R)`. -/
theorem fourierCoeffR_sigmaEven_zero {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j) :
    fourierCoeffR (sigmaEven m R) 0 = beta R m := by
  sorry

/-- `β_j(R) = σ̂_n(n - 2j)` for every `j` (the identity before (5.5)). -/
theorem beta_eq_fourierCoeffR_sigmaOdd {n : ℕ} (hn : Odd n) {R : ℂ[X]}
    (hdeg : R.natDegree ≤ n) (hR : ∀ j, (R.coeff j).im = 0)
    (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) (j : ℕ) :
    beta R j = fourierCoeffR (sigmaOdd n R) ((n : ℤ) - 2 * j) := by
  sorry

/-- The Fourier coefficients of `-σ` are `-σ̂`. -/
private theorem fourierCoeffR_fun_neg (σ : ℝ → ℝ) (k : ℤ) :
    fourierCoeffR (fun t => -σ t) k = -fourierCoeffR σ k := by
  sorry

/-- `σ̂_n(k) = 0` for even `k` and odd `n` (consequence of (5.6)). -/
theorem fourierCoeffR_sigmaOdd_of_even {n : ℕ} (hn : Odd n) (R : ℂ[X]) {k : ℤ} (hk : Even k) :
    fourierCoeffR (sigmaOdd n R) k = 0 := by
  sorry

/-- (5.7), odd `k`: `σ̂_n(k) = β_{(n+k)/2}(R)` for odd `k ≤ n`. -/
theorem fourierCoeffR_sigmaOdd_of_odd {n : ℕ} (hn : Odd n) {R : ℂ[X]}
    (hdeg : R.natDegree ≤ n) (hR : ∀ j, (R.coeff j).im = 0)
    (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {k : ℕ} (hk : Odd k) (hkn : k ≤ n) :
    fourierCoeffR (sigmaOdd n R) k = beta R ((n + k) / 2) := by
  sorry

/-- (5.7): `σ̂_n(k) = β_{(n+k)/2}(R)` for odd `k` and `0` for even `k`, `0 ≤ k ≤ n`. -/
theorem fourierCoeffR_sigmaOdd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {k : ℕ}
    (hkn : k ≤ n) :
    fourierCoeffR (sigmaOdd n R) k = if Odd k then beta R ((n + k) / 2) else 0 := by
  sorry

/-! ### The weighted coefficient sums -/

/-- The weighted sum of a conjugate reciprocal `p` of degree at most `2m` in the form of
Corollary 4.7 for `T` and `σ_*` (the last equality of (5.1)). -/
theorem sum_beta_mul_norm_eq_even {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    {p : ℂ[X]} (hpc : conjRecip (2 * m) p = p) :
    ∑ j ∈ Finset.range (2 * m + 1), (beta R j).re * ‖p.coeff j‖ =
      (fourierCoeffR (sigmaEven m R) 0).re * |(p.coeff m).re| +
        2 * ∑ k ∈ Finset.Icc 1 m, (fourierCoeffR (sigmaEven m R) k).re * ‖p.coeff (m + k)‖ := by
  sorry

/-- The weighted sum of a conjugate reciprocal `p` of odd degree bound `n` in the form of
Corollary 4.7 for `V` and `σ_n` (the last equalities of (5.8)). -/
theorem sum_beta_mul_norm_eq_odd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {p : ℂ[X]}
    (hpc : conjRecip n p = p) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ =
      (fourierCoeffR (sigmaOdd n R) 0).re * |(0 : ℝ)| +
        2 * ∑ k ∈ Finset.Icc 1 n, (fourierCoeffR (sigmaOdd n R) k).re * ‖oddCoeff n p k‖ := by
  sorry

/-! ### Proposition 5.1 -/

/-- Proposition 5.1, even case `n = 2m` (including `m = 0`), (5.1). -/
theorem proposition5_1_even {m : ℕ} {R : ℂ[X]} (hR : IsRefPoly (2 * m) R)
    (hβ : ∀ j ≤ 2 * m, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) :
    ∑ j ∈ Finset.range (2 * m + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := by
  sorry

/-- Proposition 5.1, odd case, (5.8). -/
theorem proposition5_1_odd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := by
  sorry

/-- **Proposition 5.1** (p. 9): if `β_j(R) ≥ 0` for `j ≤ n`, every conjugate reciprocal `p` of
degree at most `n` satisfies `‖p‖_{L¹} ≥ ∑_{j=0}^n β_j(R)|a_j|`. -/
theorem proposition5_1 {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) (hβ : ∀ j ≤ n, 0 ≤ beta R j)
    {p : ℂ[X]} (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := by sorry

end WL1

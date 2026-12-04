/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Equality.Common

/-!
# M13, part 2. The even case: Lemma 7.5

Equality in Proposition 5.1 for `R = D_{2m}`, `m ≥ 1`, and a conjugate reciprocal `p` forces
`p = c D_{2m}(e^{iθ} z)` (blueprint M13, §8).  Throughout, `σ = sigmaEven m (dirichlet (2 * m))`
is the sign `σ_*` of (4.2), `ξ₀ = Re a_m`, `ξ_k = a_{m+k}` and `T = realTrig m ξ₀ ξ` is the
centred trigonometric polynomial (2.1) `e^{-imt} p(e^{it})`.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The sign `σ_*` of `D_{2m}` -/

/-- `σ̂_*(k) = β_{m+k}(D_{2m})` for `0 ≤ k ≤ m` ((4.3) with `R = D_{2m}`). -/
theorem fourierCoeffR_sigmaEven_dirichlet {m k : ℕ} (hk : k ≤ m) :
    fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k = beta (dirichlet (2 * m)) (m + k) := by
  sorry

/-- `σ̂_*(k) > 0` for `0 ≤ k ≤ m` (Lemma 7.1; TeX line 1192). -/
theorem fourierCoeffR_sigmaEven_dirichlet_pos {m k : ℕ} (hk : k ≤ m) :
    0 < fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k := by
  sorry

/-- `σ̂_*(0) = 1/(2m+1) < 1` for `m ≥ 1` (TeX line 1192). -/
theorem fourierCoeffR_sigmaEven_dirichlet_lt_one {m : ℕ} (hm : 1 ≤ m) :
    fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0 < 1 := by
  sorry

/-! ### The centred polynomial `T` -/

/-- A sum over `0 ≤ j ≤ 2m` of a function symmetric about `m`:
`∑_{j=0}^{2m} f_j = f_m + 2 ∑_{k=1}^m f_{m+k}`. -/
private theorem sum_range_two_mul_add_one_of_symm {m : ℕ} (f : ℕ → ℝ)
    (hf : ∀ j ≤ 2 * m, f (2 * m - j) = f j) :
    ∑ j ∈ Finset.range (2 * m + 1), f j = f m + 2 * ∑ k ∈ Finset.Icc 1 m, f (m + k) := by
  sorry

/-- The weighted sum of Proposition 5.1 in centred form (TeX lines 1182–1185):
`∑_j β_j |a_j| = σ̂_*(0)|a_m| + 2 ∑_{k=1}^m σ̂_*(k)|a_{m+k}|`. -/
theorem sum_beta_dirichlet_even {m : ℕ} {p : ℂ[X]} (hpc : conjRecip (2 * m) p = p) :
    ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖ =
      (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re * |(p.coeff m).re| +
        2 * ∑ k ∈ Finset.Icc 1 m,
          (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).re * ‖p.coeff (m + k)‖ := by
  sorry

/-- `T(t) = e^{-imt} p(e^{it})` (2.1). -/
theorem even_realTrig_eq {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) (t : ℝ) :
    ((realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t : ℝ) : ℂ) =
      exp (-((m : ℂ) * t * I)) * p.eval (exp ((t : ℂ) * I)) := by
  sorry

/-- `‖T‖_{L¹} = ‖p‖_{L¹}` (2.2). -/
theorem even_integral_abs_realTrig {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t| =
      l1Norm p := by
  sorry

/-- `T` is not identically zero when `p ≠ 0` (needed for Lemma 7.3; implicit in the paper). -/
theorem even_exists_realTrig_ne_zero {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p) :
    ∃ t, realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t ≠ 0 := by
  sorry

/-! ### The proof of Lemma 7.5 -/

/-- The claim `|η_k| = α_k`, `0 ≤ k ≤ m` (7.10) (TeX lines 1206–1213). -/
theorem even_norm_eta_eq_alpha {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    {k : ℕ} (hk : k ≤ m) :
    (‖taylorCoeff (tanTrigPhase (sigmaEven m (dirichlet (2 * m))) m (p.coeff m).re
        (fun i => p.coeff (m + i))) k‖ : ℂ) =
      taylorCoeff (tanHerglotz (sigmaEven m (dirichlet (2 * m)))) k := by
  sorry

/-- `a_m ≠ 0` (TeX line 1215). -/
theorem even_coeff_ne_zero {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖) :
    p.coeff m ≠ 0 := by
  sorry

/-- The phases (7.11) (TeX lines 1217–1232): if moreover `a_m > 0`, then
`σ̂_*(k) ph(a_{m+k}) = σ̂_*(k) e^{ikθ}`, `1 ≤ k ≤ m`, for some `θ` (Lemma 7.4). -/
theorem even_phase {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    (hpos : 0 < (p.coeff m).re) :
    ∃ θ : ℝ, ∀ k ∈ Finset.Icc 1 m,
      fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * ph (p.coeff (m + k)) =
        fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * exp ((k : ℂ) * θ * I) := by
  sorry

/-- The zeros (TeX lines 1234–1260): with the phases of `even_phase`, `p` vanishes at
`e^{i(2πj/(2m+1) - θ)}`, `1 ≤ j ≤ 2m`. -/
theorem even_roots {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    (hpos : 0 ≤ (p.coeff m).re) {θ : ℝ}
    (hθ : ∀ k ∈ Finset.Icc 1 m,
      fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * ph (p.coeff (m + k)) =
        fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * exp ((k : ℂ) * θ * I))
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (2 * m)) :
    p.eval (exp (((2 * π * j / ((2 * m : ℕ) + 1) - θ : ℝ) : ℂ) * I)) = 0 := by
  sorry

/-- Lemma 7.5 when `a_m > 0` (the paper's normalization, TeX line 1215). -/
theorem lemma7_5_of_pos {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    (hpos : 0 < (p.coeff m).re) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m)).eval (exp (↑θ * I) * z) := by
  sorry

/-- **Lemma 7.5** (p. 17): a nonzero conjugate reciprocal `p` of degree at most `2m`, `m ≥ 1`,
attaining equality in Proposition 5.1 for `R = D_{2m}` is `c D_{2m}(e^{iθ} z)`, `c ≠ 0`. -/
theorem lemma7_5 {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m)).eval (exp (↑θ * I) * z) := by sorry

end WL1

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Equality.Common

/-!
# M13, part 3. The odd case: Lemma 7.7

Equality in Proposition 5.1 for `R = D_n`, `n = 2m + 1`, and a conjugate reciprocal `p` forces
`p = c D_n(e^{iθ} z)` (blueprint M13, §9).  Throughout, `σ = sigmaOdd (2 * m + 1)
(dirichlet (2 * m + 1))` is the sign `σ_n` of (5.4), `ξ_k = a_{m+1+⌊k/2⌋}` for odd `k` and
`ξ_k = 0` for even `k` (so that `ξ_{2ℓ+1} = a_{m+1+ℓ}`), and `T = realTrig (2 * m + 1) 0 ξ` is
`V(t) = e^{-int} p(e^{2it})` of (5.2).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The sign `σ_n` of `D_n` -/

/-- `σ̂_n(k) = β_{(n+k)/2}(D_n)` for odd `k ≤ n` and `0` for even `k ≤ n` ((5.6) with
`R = D_n`, `(n + k)/2 = m + 1 + ⌊k/2⌋`). -/
theorem fourierCoeffR_sigmaOdd_dirichlet {m k : ℕ} (hk : k ≤ 2 * m + 1) :
    fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k =
      if Even k then 0 else beta (dirichlet (2 * m + 1)) (m + 1 + k / 2) := by
  sorry

/-- `σ̂_n(k) ≥ 0` for `0 ≤ k ≤ n`. -/
theorem fourierCoeffR_sigmaOdd_dirichlet_nonneg {m k : ℕ} (hk : k ≤ 2 * m + 1) :
    0 ≤ fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k := by
  sorry

/-- `σ̂_n(2ℓ+1) = β_{m+1+ℓ}(D_n) > 0` for `ℓ ≤ m`. -/
theorem fourierCoeffR_sigmaOdd_dirichlet_odd_pos {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    0 < fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) ((2 * ℓ + 1 : ℕ) : ℤ) := by
  sorry

/-! ### The polynomial `T = V` -/

/-- A sum over `0 ≤ j ≤ 2m+1` of a function symmetric about `m + 1/2`:
`∑_{j=0}^{2m+1} f_j = 2 ∑_{ℓ=0}^m f_{m+1+ℓ}`. -/
private theorem sum_range_two_mul_add_two_of_symm {m : ℕ} (f : ℕ → ℝ)
    (hf : ∀ j ≤ 2 * m + 1, f (2 * m + 1 - j) = f j) :
    ∑ j ∈ Finset.range (2 * m + 2), f j = 2 * ∑ ℓ ∈ Finset.range (m + 1), f (m + 1 + ℓ) := by
  sorry

/-- A sum over `1 ≤ k ≤ 2m+1` of a function vanishing at even `k` is the sum over `k = 2ℓ+1`. -/
private theorem sum_Icc_eq_sum_odd {m : ℕ} (g : ℕ → ℝ) (hg : ∀ k, Even k → g k = 0) :
    ∑ k ∈ Finset.Icc 1 (2 * m + 1), g k = ∑ ℓ ∈ Finset.range (m + 1), g (2 * ℓ + 1) := by
  sorry

/-- The weighted sum of Proposition 5.1 in the odd centred form (TeX lines 1418–1421):
`∑_j β_j |a_j| = 2 ∑_{k=1}^n σ̂_n(k) |ξ_k|`. -/
theorem sum_beta_dirichlet_odd {m : ℕ} {p : ℂ[X]} (hpc : conjRecip (2 * m + 1) p = p) :
    ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖ =
      2 * ∑ k ∈ Finset.Icc 1 (2 * m + 1),
        (fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k).re *
          ‖if Even k then 0 else p.coeff (m + 1 + k / 2)‖ := by
  sorry

/-- `T(t) = e^{-int} p(e^{2it})` (5.2). -/
theorem odd_realTrig_eq {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p) (t : ℝ) :
    ((realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t : ℝ) :
        ℂ) =
      exp (-(((2 * m + 1 : ℕ) : ℂ) * t * I)) * p.eval (exp (2 * (t : ℂ) * I)) := by
  sorry

/-- `‖T‖_{L¹} = ‖p‖_{L¹}` (5.3). -/
theorem odd_integral_abs_realTrig {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        |realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t| =
      l1Norm p := by
  sorry

/-- `T` is not identically zero when `p ≠ 0` (needed for Lemma 7.3; implicit in the paper). -/
theorem odd_exists_realTrig_ne_zero {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m + 1) (hpc : conjRecip (2 * m + 1) p = p) :
    ∃ t, realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t ≠ 0 := by
  sorry

/-! ### The proof of Lemma 7.7 -/

/-- The claim `|η_k| = α_k`, `1 ≤ k ≤ n` (7.15) (TeX lines 1418–1434), and also for even `k`
(both sides vanish), as needed by Lemma 7.4. -/
theorem odd_norm_eta_eq_alpha {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m + 1) (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖)
    {k : ℕ} (hk : k ≤ 2 * m + 1) :
    (‖taylorCoeff (tanTrigPhase (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) (2 * m + 1) 0
        (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2))) k‖ : ℂ) =
      taylorCoeff (tanHerglotz (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1)))) k := by
  sorry

/-- The phases (7.16) (TeX lines 1436–1453): `σ̂_n(k) ph(ξ_k) = σ̂_n(k) e^{ikτ}`, `1 ≤ k ≤ n`,
for some `τ` (Lemma 7.4 with `x = 0`). -/
theorem odd_phase {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖) :
    ∃ τ : ℝ, ∀ k ∈ Finset.Icc 1 (2 * m + 1),
      fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          ph (if Even k then 0 else p.coeff (m + 1 + k / 2)) =
        fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          exp ((k : ℂ) * τ * I) := by
  sorry

/-- The zeros (TeX lines 1455–1482): with the phases of `odd_phase`, `p` vanishes at
`e^{i(2πj/(n+1) - 2τ)}`, `1 ≤ j ≤ n` (only the sign changes of `σ_n` in `(0, π)` are used). -/
theorem odd_roots {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖)
    {τ : ℝ}
    (hτ : ∀ k ∈ Finset.Icc 1 (2 * m + 1),
      fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          ph (if Even k then 0 else p.coeff (m + 1 + k / 2)) =
        fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          exp ((k : ℂ) * τ * I))
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (2 * m + 1)) :
    p.eval (exp (((2 * π * j / ((2 * m + 1 : ℕ) + 1) - 2 * τ : ℝ) : ℂ) * I)) = 0 := by
  sorry

/-- **Lemma 7.7** (p. 20): a nonzero conjugate reciprocal `p` of odd degree bound `n = 2m + 1`
attaining equality in Proposition 5.1 for `R = D_n` is `c D_n(e^{iθ} z)`, `c ≠ 0`. -/
theorem lemma7_7 {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m + 1)).eval (exp (↑θ * I) * z) := by sorry

end WL1

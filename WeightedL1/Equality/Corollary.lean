/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Equality.Even
public import WeightedL1.Equality.Odd

/-!
# M13, part 4. Corollary 1.2

The equality case and the uniqueness statement of Corollary 1.2 (blueprint M13, §10; TeX lines
1495–1616).  The inequality (1.4) is `corollary7_2` (M11).  With `|a_j| ≥ 1`, equality
`‖p‖_{L¹} = ‖D_n‖_{L¹}` forces `|a_j| = 1` and equality in (1.3); then every `Q_θ` attains
equality in Proposition 5.1 (`l1Norm_Qθ_eq_weightedCoeff_of_eq`, M10: the defect `E(θ)` vanishes);
at the `θ₀` killing the constant coefficient of `Q_{θ₀}`, Lemmas 7.5/7.7 force `Q_{θ₀} = 0`, i.e.
`p^* = -e^{-iθ₀} p` (`conjRecip_eq_of_Qθ_eq_zero`, M10), and Lemmas 7.5/7.7 applied to `λ p`,
`λ² = -e^{-iθ₀}`, conclude.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### Preliminaries -/

/-- The converse direction: `p(z) = e^{iγ} D_n(e^{iτ} z)` has the `L¹` norm of `D_n`
(TeX lines 1602–1606). -/
theorem l1Norm_eq_of_eval_eq_rotate {n : ℕ} {p : ℂ[X]} {γ τ : ℝ}
    (h : ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet n).eval (exp ((τ : ℂ) * I) * z)) :
    l1Norm p = l1Norm (dirichlet n) := by
  sorry

/-- Equality in (1.4) forces `|a_j| = 1` (7.17) and equality in (1.3) (7.18)
(TeX lines 1502–1511). -/
theorem norm_coeff_eq_one_of_l1Norm_eq {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) (h : l1Norm p = l1Norm (dirichlet n)) :
    (∀ j ≤ n, ‖p.coeff j‖ = 1) ∧
      l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖ := by
  sorry

/-- Lemmas 7.5 and 7.7 together: for `n ≥ 1`, a nonzero conjugate reciprocal `p` attaining
equality in Proposition 5.1 for `R = D_n` is `c D_n(e^{iθ} z)`, `c ≠ 0`. -/
theorem eq_const_mul_dirichlet_of_conjRecip {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet n).eval (exp ((θ : ℂ) * I) * z) := by
  sorry

/-! ### The vanishing `Q_{θ₀} = 0` -/

/-- `Q_{θ₀} = 0` for `e^{iθ₀} = -a_0 / conj(a_n)` (TeX lines 1557–1572, with `j = 0`). -/
theorem exists_Qθ_eq_zero {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (h1 : ∀ j ≤ n, ‖p.coeff j‖ = 1)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∃ θ₀ : ℝ, Qθ n p θ₀ = 0 := by
  sorry

/-- With `λ = e^{i(π - θ₀)/2}` (so `λ² = -e^{-iθ₀}`), `λ p` is conjugate reciprocal
(TeX lines 1579–1584). -/
theorem conjRecip_rotate_of_Qθ_eq_zero {n : ℕ} {p : ℂ[X]} {θ₀ : ℝ} (h : Qθ n p θ₀ = 0) :
    conjRecip n (C (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) * p) =
      C (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) * p := by
  sorry

/-! ### Corollary 1.2 -/

/-- If `p(z) = c D_n(e^{iτ} z)` and `|a_0| = 1`, then `|c| = 1` (TeX line 1597). -/
theorem exists_unimodular_of_eval_eq {n : ℕ} {p : ℂ[X]} {c : ℂ} {τ : ℝ}
    (h0 : ‖p.coeff 0‖ = 1)
    (h : ∀ z, p.eval z = c * (dirichlet n).eval (exp ((τ : ℂ) * I) * z)) :
    ∃ γ : ℝ, ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet n).eval (exp ((τ : ℂ) * I) * z) := by
  sorry

/-- The forward direction of the equality case for `n = 0`. -/
theorem corollary1_2_forward_zero {p : ℂ[X]} (hp : p.natDegree ≤ 0) (h1 : ‖p.coeff 0‖ = 1) :
    ∃ γ τ : ℝ, ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet 0).eval (exp ((τ : ℂ) * I) * z) := by
  sorry

/-- The forward direction of the equality case for `n ≥ 1` (TeX lines 1502–1600). -/
theorem corollary1_2_forward_of_pos {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (h1 : ∀ j ≤ n, ‖p.coeff j‖ = 1)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∃ γ τ : ℝ, ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet n).eval (exp ((τ : ℂ) * I) * z) := by
  sorry

/-- **Corollary 1.2** (p. 2), equality case: if `|a_j| ≥ 1` for `0 ≤ j ≤ n`, then
`‖p‖_{L¹} = ‖D_n‖_{L¹}` if and only if `p(z) = e^{iγ} D_n(e^{iτ} z)` for some `γ, τ ∈ ℝ`. -/
theorem corollary1_2_eq_iff {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) :
    l1Norm p = l1Norm (dirichlet n) ↔
      ∃ γ τ : ℝ, ∀ z, p.eval z = exp (↑γ * I) * (dirichlet n).eval (exp (↑τ * I) * z) := by
  sorry

/-- If `p(z) = e^{iγ} D_n(e^{iτ} z)`, `n ≥ 1` and `a_0 = a_1 = 1`, then `p = D_n`
(TeX lines 1608–1615). -/
theorem eq_dirichlet_of_eval_eq {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} {γ τ : ℝ}
    (h : ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet n).eval (exp ((τ : ℂ) * I) * z))
    (h0 : p.coeff 0 = 1) (h1 : p.coeff 1 = 1) : p = dirichlet n := by
  sorry

/-- **Corollary 1.2** (p. 2), uniqueness: for `n ≥ 1`, if `|a_j| ≥ 1` and `a_0 = a_1 = 1`, the
Dirichlet kernel is the only minimizer. -/
theorem corollary1_2_unique {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) (h0 : p.coeff 0 = 1) (h1 : p.coeff 1 = 1) :
    l1Norm p = l1Norm (dirichlet n) ↔ p = dirichlet n := by sorry

end WL1

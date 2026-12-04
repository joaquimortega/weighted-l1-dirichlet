/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.ConjRecip

/-!
# M10. Arbitrary complex polynomials

The conjugate reciprocal family `Q_θ`, Lemma 6.1, Lemma B.4, Proposition 6.2 and Theorem 1.1
(blueprint M10, paper §6, TeX lines 720–874, and Appendix B, lines 1887–1914).

## Main declarations

* `Qθ n p θ = (e^{-iθ/2} p + e^{iθ/2} p*) / 2` (6.1), with `conjRecip_Qθ`, `coeff_Qθ`,
  `norm_coeff_Qθ`, `continuous_l1Norm_Qθ`.
* `lemmaB_4`: `(2π)⁻¹ ∫₀^{2π} |a + e^{iθ} conj b| dθ ≥ (2/π)(|a| + |b|)`, with equality iff
  `|a| = |b|`.
* `lemma6_1`: `(2π)⁻¹ ∫₀^{2π} ‖Q_θ‖_{L¹} dθ = (2/π) ‖p‖_{L¹}`.
* `theorem1_1_weighted` (= Proposition 6.2), `theorem1_1`, `theorem1_1_eq`: Theorem 1.1.
* For Corollary 1.2 (module M13): `integral_weightedCoeff_Qθ_ge` (the chain (6.3)),
  `l1Norm_Qθ_eq_weightedCoeff_of_eq` (equality in (1.3) propagates to every `Q_θ`),
  `conjRecip_eq_of_Qθ_eq_zero`.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-- `Q_θ = (e^{-iθ/2} p + e^{iθ/2} p*) / 2` of (6.1). -/
def Qθ (n : ℕ) (p : ℂ[X]) (θ : ℝ) : ℂ[X] :=
  C (exp (-(↑θ / 2 * I)) / 2) * p + C (exp (↑θ / 2 * I) / 2) * conjRecip n p

/-! ### The family `Q_θ` -/

/-- `Q_θ(z) = (e^{-iθ/2} p(z) + e^{iθ/2} p*(z)) / 2`. -/
theorem eval_Qθ (n : ℕ) (p : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (Qθ n p θ).eval z =
      exp (-(↑θ / 2 * I)) / 2 * p.eval z + exp (↑θ / 2 * I) / 2 * (conjRecip n p).eval z := by
  sorry

/-- The coefficients of `Q_θ` in terms of those of `p` and `p*` (every `j`). -/
theorem coeff_Qθ_apply (n : ℕ) (p : ℂ[X]) (θ : ℝ) (j : ℕ) :
    (Qθ n p θ).coeff j =
      exp (-(↑θ / 2 * I)) / 2 * p.coeff j + exp (↑θ / 2 * I) / 2 * (conjRecip n p).coeff j := by
  sorry

/-- The coefficient of `z^j` in `Q_θ`, `(e^{-iθ/2} a_j + e^{iθ/2} conj a_{n-j}) / 2`, for
`j ≤ n` (proof of Proposition 6.2). -/
theorem coeff_Qθ (n : ℕ) (p : ℂ[X]) (θ : ℝ) {j : ℕ} (hj : j ≤ n) :
    (Qθ n p θ).coeff j =
      exp (-(↑θ / 2 * I)) / 2 * p.coeff j + exp (↑θ / 2 * I) / 2 * conj (p.coeff (n - j)) := by
  sorry

/-- The coefficient of `z^j` in `Q_θ` is `e^{-iθ/2} (a_j + e^{iθ} conj a_{n-j}) / 2`, `j ≤ n`. -/
theorem coeff_Qθ_eq_mul (n : ℕ) (p : ℂ[X]) (θ : ℝ) {j : ℕ} (hj : j ≤ n) :
    (Qθ n p θ).coeff j =
      exp (-(↑θ / 2 * I)) / 2 * (p.coeff j + exp (↑θ * I) * conj (p.coeff (n - j))) := by
  sorry

/-- `|coeff_j Q_θ| = |a_j + e^{iθ} conj a_{n-j}| / 2` for `j ≤ n`. -/
theorem norm_coeff_Qθ {n : ℕ} (p : ℂ[X]) {j : ℕ} (hj : j ≤ n) (θ : ℝ) :
    ‖(Qθ n p θ).coeff j‖ = ‖p.coeff j + exp (↑θ * I) * conj (p.coeff (n - j))‖ / 2 := by
  sorry

/-- Each coefficient of `Q_θ` depends continuously on `θ`. -/
theorem continuous_coeff_Qθ (n : ℕ) (p : ℂ[X]) (j : ℕ) :
    Continuous fun θ : ℝ => (Qθ n p θ).coeff j := by
  sorry

/-- `Q_θ` has degree at most `n`. -/
theorem natDegree_Qθ_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ : ℝ) :
    (Qθ n p θ).natDegree ≤ n := by
  sorry

/-- `Q_θ* = Q_θ` (line 727). -/
theorem conjRecip_Qθ {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ : ℝ) :
    conjRecip n (Qθ n p θ) = Qθ n p θ := by
  sorry

/-- `Q_{θ + 2π} = -Q_θ`. -/
theorem Qθ_add_two_pi (n : ℕ) (p : ℂ[X]) (θ : ℝ) : Qθ n p (θ + 2 * π) = -Qθ n p θ := by
  sorry

/-- (7.30) in the proof of Corollary 1.2: if `Q_{θ₀} = 0` then `p* = -e^{-iθ₀} p`. -/
theorem conjRecip_eq_of_Qθ_eq_zero {n : ℕ} {p : ℂ[X]} {θ₀ : ℝ} (h : Qθ n p θ₀ = 0) :
    conjRecip n p = C (-exp (-(↑θ₀ * I))) * p := by
  sorry

/-! ### Lemma B.4 -/

/-- `Re (a conj (e^{iθ} c)) = |a| |c| cos (θ + ψ)` with `ψ = arg (conj a · c)`. -/
theorem re_mul_conj_exp_mul (a c : ℂ) (θ : ℝ) :
    (a * conj (exp (↑θ * I) * c)).re = ‖a‖ * ‖c‖ * Real.cos (θ + arg (conj a * c)) := by
  sorry

/-- (B.8) squared: `|a + e^{iθ} c|² = (|a| + |c|)² cos² φ + (|a| - |c|)² sin² φ`,
`φ = (θ + arg (conj a · c)) / 2`. -/
theorem norm_add_exp_mul_sq (a c : ℂ) (θ : ℝ) :
    ‖a + exp (↑θ * I) * c‖ ^ 2 =
      (‖a‖ + ‖c‖) ^ 2 * Real.cos ((θ + arg (conj a * c)) / 2) ^ 2 +
        (‖a‖ - ‖c‖) ^ 2 * Real.sin ((θ + arg (conj a * c)) / 2) ^ 2 := by
  sorry

/-- `∫₀^{2π} |cos((θ + ψ)/2)| dθ = 4`. -/
theorem integral_abs_cos_half (ψ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, |Real.cos ((θ + ψ) / 2)| = 4 := by
  sorry

/-- (B.8): `|a + e^{iθ} c| ≥ (|a| + |c|) |cos φ|`. -/
theorem norm_add_exp_mul_ge (a c : ℂ) (θ : ℝ) :
    (‖a‖ + ‖c‖) * |Real.cos ((θ + arg (conj a * c)) / 2)| ≤ ‖a + exp (↑θ * I) * c‖ := by
  sorry

/-- Equality in (B.8) when `|a| = |c|`. -/
theorem norm_add_exp_mul_eq_of_norm_eq {a c : ℂ} (h : ‖a‖ = ‖c‖) (θ : ℝ) :
    ‖a + exp (↑θ * I) * c‖ = (‖a‖ + ‖c‖) * |Real.cos ((θ + arg (conj a * c)) / 2)| := by
  sorry

/-- `θ ↦ |a + e^{iθ} c|` is continuous. -/
theorem continuous_norm_add_exp_mul (a c : ℂ) :
    Continuous fun θ : ℝ => ‖a + exp (↑θ * I) * c‖ := by
  sorry

/-- (B.9): `∫₀^{2π} |a + e^{iθ} c| dθ ≥ 4 (|a| + |c|)`. -/
theorem integral_norm_add_exp_mul_ge (a c : ℂ) :
    4 * (‖a‖ + ‖c‖) ≤ ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * c‖ := by
  sorry

/-- Equality in (B.9) when `|a| = |c|`. -/
theorem integral_norm_add_exp_mul_of_norm_eq {a c : ℂ} (h : ‖a‖ = ‖c‖) :
    ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * c‖ = 4 * (‖a‖ + ‖c‖) := by
  sorry

/-- Strict inequality in (B.9) when `|a| ≠ |c|`. -/
theorem integral_norm_add_exp_mul_gt {a c : ℂ} (h : ‖a‖ ≠ ‖c‖) :
    4 * (‖a‖ + ‖c‖) < ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * c‖ := by
  sorry

/-- **Lemma B.4** (p. 28): `(2π)⁻¹ ∫₀^{2π} |a + e^{iθ} conj b| dθ ≥ (2/π)(|a| + |b|)`, with
equality if and only if `|a| = |b|`. -/
theorem lemmaB_4 (a b : ℂ) :
    2 / π * (‖a‖ + ‖b‖) ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * conj b‖ ∧
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * conj b‖ =
          2 / π * (‖a‖ + ‖b‖) ↔ ‖a‖ = ‖b‖) := by sorry

/-! ### Lemma 6.1 -/

/-- `|Q_θ(e^{it})| = |p(e^{it}) + e^{iθ} conj (e^{-int} p(e^{it}))| / 2`. -/
theorem norm_eval_Qθ_circle {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ t : ℝ) :
    ‖(Qθ n p θ).eval (exp (↑t * I))‖ =
      ‖p.eval (exp (↑t * I)) +
          exp (↑θ * I) * conj (exp (-(↑n * ↑t * I)) * p.eval (exp (↑t * I)))‖ / 2 := by
  sorry

/-- The inner integral of Lemma 6.1: `∫₀^{2π} |Q_θ(e^{it})| dθ = 4 |p(e^{it})|`. -/
theorem integral_norm_eval_Qθ_circle {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (t : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).eval (exp (↑t * I))‖ = 4 * ‖p.eval (exp (↑t * I))‖ := by
  sorry

/-- `(θ, t) ↦ |Q_θ(e^{it})|` is jointly continuous. -/
theorem continuous_norm_eval_Qθ (n : ℕ) (p : ℂ[X]) :
    Continuous fun x : ℝ × ℝ => ‖(Qθ n p x.1).eval (exp (↑x.2 * I))‖ := by
  sorry

/-- `θ ↦ ‖Q_θ‖_{L¹}` is continuous (lines 1538–1550). -/
theorem continuous_l1Norm_Qθ (n : ℕ) (p : ℂ[X]) : Continuous fun θ : ℝ => l1Norm (Qθ n p θ) := by
  sorry

/-- Fubini for `(θ, t) ↦ |Q_θ(e^{it})|` on `[0, 2π]²`. -/
theorem integral_integral_norm_eval_Qθ_swap (n : ℕ) (p : ℂ[X]) :
    ∫ θ in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π, ‖(Qθ n p θ).eval (exp (↑t * I))‖ =
      ∫ t in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).eval (exp (↑t * I))‖ := by
  sorry

/-- **Lemma 6.1** (p. 11): with `Q_θ = (e^{-iθ/2} p + e^{iθ/2} p*) / 2`,
`(2π)⁻¹ ∫₀^{2π} ‖Q_θ‖_{L¹} dθ = (2/π) ‖p‖_{L¹}`. -/
theorem lemma6_1 {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        l1Norm (C (exp (-(↑θ / 2 * I)) / 2) * p + C (exp (↑θ / 2 * I) / 2) * conjRecip n p) =
      2 / π * l1Norm p := by sorry

/-- Lemma 6.1 written with `Qθ`. -/
theorem integral_l1Norm_Qθ {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, l1Norm (Qθ n p θ) = 2 / π * l1Norm p := by
  sorry

/-! ### Proposition 6.2 -/

/-- Proposition 5.1 applied to `Q_θ`: `‖Q_θ‖_{L¹} ≥ ∑_j β_j(R) |coeff_j Q_θ|` (line 818). -/
theorem weightedCoeff_Qθ_le {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖(Qθ n p θ).coeff j‖ ≤ l1Norm (Qθ n p θ) := by
  sorry

/-- `θ ↦ ∑_j w_j |coeff_j Q_θ|` is continuous. -/
theorem continuous_weightedCoeff_Qθ (n : ℕ) (p : ℂ[X]) (w : ℕ → ℝ) :
    Continuous fun θ : ℝ => ∑ j ∈ Finset.range (n + 1), w j * ‖(Qθ n p θ).coeff j‖ := by
  sorry

/-- Lemma B.4 for one coefficient of `Q_θ`: `∫₀^{2π} |coeff_j Q_θ| dθ ≥ 2 (|a_j| + |a_{n-j}|)`. -/
theorem integral_norm_coeff_Qθ_ge {n : ℕ} (p : ℂ[X]) {j : ℕ} (hj : j ≤ n) :
    2 * (‖p.coeff j‖ + ‖p.coeff (n - j)‖) ≤ ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).coeff j‖ := by
  sorry

/-- Reflection of a symmetric weighted sum: `∑_j w_j |a_{n-j}| = ∑_j w_j |a_j|`. -/
theorem sum_mul_norm_coeff_reflect {n : ℕ} {w : ℕ → ℝ} (hws : ∀ j ≤ n, w (n - j) = w j)
    (p : ℂ[X]) :
    ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff (n - j)‖ =
      ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff j‖ := by
  sorry

/-- The chain (6.2)–(6.3) for nonnegative symmetric weights `w`:
`(2π)⁻¹ ∫₀^{2π} ∑_j w_j |coeff_j Q_θ| dθ ≥ (2/π) ∑_j w_j |a_j|`. -/
theorem integral_weightedCoeff_Qθ_ge {n : ℕ} {w : ℕ → ℝ} (hw : ∀ j ≤ n, 0 ≤ w j)
    (hws : ∀ j ≤ n, w (n - j) = w j) (p : ℂ[X]) :
    2 / π * ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff j‖ ≤
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        ∑ j ∈ Finset.range (n + 1), w j * ‖(Qθ n p θ).coeff j‖ := by
  sorry

/-- The integrated form of `weightedCoeff_Qθ_le` (first inequality of (6.3)). -/
theorem integral_weightedCoeff_Qθ_le {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∫ θ in (0 : ℝ)..2 * π, ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖(Qθ n p θ).coeff j‖ ≤
      ∫ θ in (0 : ℝ)..2 * π, l1Norm (Qθ n p θ) := by
  sorry

/-- **Theorem 1.1** (p. 1), the weighted inequality (1.3), which is also **Proposition 6.2**
(p. 12): if `β_j(R) ≥ 0` for `0 ≤ j ≤ n`, then `‖p‖_{L¹} ≥ ∑_{j=0}^n β_j(R)|a_j|` for every
polynomial `p` of degree at most `n`. -/
theorem theorem1_1_weighted {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := by sorry

/-! ### Equality in (1.3) (used for Corollary 1.2) -/

/-- A continuous, nonnegative, `2π`-periodic function with nonpositive integral over `[0, 2π]`
vanishes identically. -/
private theorem eq_zero_of_periodic_of_integral_nonpos {E : ℝ → ℝ} (hc : Continuous E)
    (hper : Function.Periodic E (2 * π)) (hnn : ∀ θ, 0 ≤ E θ)
    (hint : ∫ θ in (0 : ℝ)..2 * π, E θ ≤ 0) (θ : ℝ) : E θ = 0 := by
  sorry

/-- If `p` attains equality in (1.3), then every `Q_θ` attains equality in Proposition 5.1
(`E(θ) = 0` in the proof of Corollary 1.2, lines 1531–1552). -/
theorem l1Norm_Qθ_eq_weightedCoeff_of_eq {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖) (θ : ℝ) :
    l1Norm (Qθ n p θ) = ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖(Qθ n p θ).coeff j‖ := by
  sorry

/-! ### Theorem 1.1 -/

/-- A complex number `z ≥ 0` equals its norm. -/
private theorem ofReal_norm_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ((‖z‖ : ℝ) : ℂ) = z := by
  sorry

/-- **Theorem 1.1** (p. 2): equality holds in (1.3) when `p = R`. -/
theorem theorem1_1_eq {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n) (hb : ∀ j, 0 ≤ R.coeff j) :
    l1Norm R = ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖R.coeff j‖ := by sorry

/-- `R + ε z^j` has degree at most `n` for `j ≤ n`. -/
theorem natDegree_add_C_mul_X_pow_le {n j : ℕ} {R : ℂ[X]} (hR : R.natDegree ≤ n) (hj : j ≤ n)
    (ε : ℂ) : (R + C ε * X ^ j).natDegree ≤ n := by
  sorry

/-- `|b_i| ≤ |coeff_i (R + ε z^j)|` for `b_i ≥ 0` and `ε ≥ 0` (proof of Theorem 1.1, line 849). -/
theorem norm_coeff_le_norm_coeff_add_C_mul_X_pow {R : ℂ[X]} (hb : ∀ i, 0 ≤ R.coeff i) {ε : ℝ}
    (hε : 0 ≤ ε) (j i : ℕ) : ‖R.coeff i‖ ≤ ‖(R + C (ε : ℂ) * X ^ j).coeff i‖ := by
  sorry

/-- A function with a minimum at `0` from the right has nonnegative derivative at `0`. -/
private theorem nonneg_of_hasDerivAt_of_forall_le {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (h : ∀ ε > 0, f 0 ≤ f ε) : 0 ≤ f' := by
  sorry

/-- Condition (2) of Theorem 1.1 implies `Re β_j(R) ≥ 0` (lines 847–855). -/
theorem re_beta_nonneg_of_forall_le {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (h : ∀ p : ℂ[X], p.natDegree ≤ n → (∀ j ≤ n, ‖R.coeff j‖ ≤ ‖p.coeff j‖) →
      l1Norm R ≤ l1Norm p) {j : ℕ} (hj : j ≤ n) : 0 ≤ (beta R j).re := by
  sorry

/-- **Theorem 1.1** (p. 1), the equivalence: `β_j(R) ≥ 0` for all `0 ≤ j ≤ n` if and only if
every polynomial `p = ∑_{j=0}^n a_j z^j` with `|a_j| ≥ b_j` satisfies `‖p‖_{L¹} ≥ ‖R‖_{L¹}`. -/
theorem theorem1_1 {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) :
    (∀ j ≤ n, 0 ≤ beta R j) ↔
      ∀ p : ℂ[X], p.natDegree ≤ n → (∀ j ≤ n, ‖R.coeff j‖ ≤ ‖p.coeff j‖) →
        l1Norm R ≤ l1Norm p := by sorry

end WL1

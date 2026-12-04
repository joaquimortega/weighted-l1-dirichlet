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
  rw [Qθ, eval_add, eval_C_mul, eval_C_mul]

/-- The coefficients of `Q_θ` in terms of those of `p` and `p*` (every `j`). -/
theorem coeff_Qθ_apply (n : ℕ) (p : ℂ[X]) (θ : ℝ) (j : ℕ) :
    (Qθ n p θ).coeff j =
      exp (-(↑θ / 2 * I)) / 2 * p.coeff j + exp (↑θ / 2 * I) / 2 * (conjRecip n p).coeff j := by
  rw [Qθ, coeff_add, coeff_C_mul, coeff_C_mul]

/-- The coefficient of `z^j` in `Q_θ`, `(e^{-iθ/2} a_j + e^{iθ/2} conj a_{n-j}) / 2`, for
`j ≤ n` (proof of Proposition 6.2). -/
theorem coeff_Qθ (n : ℕ) (p : ℂ[X]) (θ : ℝ) {j : ℕ} (hj : j ≤ n) :
    (Qθ n p θ).coeff j =
      exp (-(↑θ / 2 * I)) / 2 * p.coeff j + exp (↑θ / 2 * I) / 2 * conj (p.coeff (n - j)) := by
  rw [coeff_Qθ_apply, coeff_conjRecip, ite_eq_left hj]

/-- The coefficient of `z^j` in `Q_θ` is `e^{-iθ/2} (a_j + e^{iθ} conj a_{n-j}) / 2`, `j ≤ n`. -/
theorem coeff_Qθ_eq_mul (n : ℕ) (p : ℂ[X]) (θ : ℝ) {j : ℕ} (hj : j ≤ n) :
    (Qθ n p θ).coeff j =
      exp (-(↑θ / 2 * I)) / 2 * (p.coeff j + exp (↑θ * I) * conj (p.coeff (n - j))) := by
  have h : exp (-(↑θ / 2 * I)) * exp (↑θ * I) = exp (↑θ / 2 * I) := by
    rw [← Complex.exp_add]; ring_nf
  rw [coeff_Qθ _ _ _ hj, ← h]; ring

/-- `|coeff_j Q_θ| = |a_j + e^{iθ} conj a_{n-j}| / 2` for `j ≤ n`. -/
theorem norm_coeff_Qθ {n : ℕ} (p : ℂ[X]) {j : ℕ} (hj : j ≤ n) (θ : ℝ) :
    ‖(Qθ n p θ).coeff j‖ = ‖p.coeff j + exp (↑θ * I) * conj (p.coeff (n - j))‖ / 2 := by
  have h : ‖exp (-(↑θ / 2 * I))‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [coeff_Qθ_eq_mul _ _ _ hj, norm_mul, norm_div, h, Complex.norm_two]
  ring

/-- Each coefficient of `Q_θ` depends continuously on `θ`. -/
theorem continuous_coeff_Qθ (n : ℕ) (p : ℂ[X]) (j : ℕ) :
    Continuous fun θ : ℝ => (Qθ n p θ).coeff j := by
  simp only [coeff_Qθ_apply]; fun_prop

/-- `Q_θ` has degree at most `n`. -/
theorem natDegree_Qθ_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ : ℝ) :
    (Qθ n p θ).natDegree ≤ n := by
  exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hp)
    ((natDegree_C_mul_le _ _).trans (natDegree_conjRecip_le n p))

/-- `Q_θ* = Q_θ` (line 727). -/
theorem conjRecip_Qθ {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ : ℝ) :
    conjRecip n (Qθ n p θ) = Qθ n p θ := by
  have h1 : conj (exp (-(↑θ / 2 * I)) / 2) = exp (↑θ / 2 * I) / 2 := by
    rw [map_div₀, ← Complex.exp_conj]; simp [map_mul, map_ofNat]
  have h2 : conj (exp (↑θ / 2 * I) / 2) = exp (-(↑θ / 2 * I)) / 2 := by
    rw [map_div₀, ← Complex.exp_conj]; simp [map_mul, map_ofNat]
  rw [Qθ, conjRecip_add, conjRecip_C_mul, conjRecip_C_mul, conjRecip_conjRecip hp, h1, h2,
    add_comm]

/-- `Q_{θ + 2π} = -Q_θ`. -/
theorem Qθ_add_two_pi (n : ℕ) (p : ℂ[X]) (θ : ℝ) : Qθ n p (θ + 2 * π) = -Qθ n p θ := by
  have h1 : cexp (-(↑(θ + 2 * π) / 2 * I)) = -cexp (-(↑θ / 2 * I)) := by
    rw [show -(↑(θ + 2 * π) / 2 * I) = -(↑θ / 2 * I) + -(↑π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg_pi_mul_I]; ring
  have h2 : cexp (↑(θ + 2 * π) / 2 * I) = -cexp (↑θ / 2 * I) := by
    rw [show (↑(θ + 2 * π) / 2 * I : ℂ) = ↑θ / 2 * I + ↑π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  simp only [Qθ, h1, h2, neg_div, C_neg, neg_mul, neg_add]

/-- (7.30) in the proof of Corollary 1.2: if `Q_{θ₀} = 0` then `p* = -e^{-iθ₀} p`. -/
theorem conjRecip_eq_of_Qθ_eq_zero {n : ℕ} {p : ℂ[X]} {θ₀ : ℝ} (h : Qθ n p θ₀ = 0) :
    conjRecip n p = C (-exp (-(↑θ₀ * I))) * p := by
  ext j
  have hj := congrArg (fun q => q.coeff j) h
  simp only [coeff_Qθ_apply, coeff_zero] at hj
  rw [coeff_C_mul]
  have hee' : cexp (-(↑θ₀ / 2 * I)) * cexp (↑θ₀ / 2 * I) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hE : cexp (-(↑θ₀ * I)) = cexp (-(↑θ₀ / 2 * I)) * cexp (-(↑θ₀ / 2 * I)) := by
    rw [← Complex.exp_add]; ring_nf
  linear_combination (2 * cexp (-(↑θ₀ / 2 * I))) * hj - (conjRecip n p).coeff j * hee' +
    p.coeff j * hE

/-! ### Lemma B.4 -/

/-- `Re (a conj (e^{iθ} c)) = |a| |c| cos (θ + ψ)` with `ψ = arg (conj a · c)`. -/
theorem re_mul_conj_exp_mul (a c : ℂ) (θ : ℝ) :
    (a * conj (exp (↑θ * I) * c)).re = ‖a‖ * ‖c‖ * Real.cos (θ + arg (conj a * c)) := by
  set u := conj a * c with hu
  have key : cexp (↑θ * I) * u = ↑‖u‖ * cexp (↑(θ + arg u) * I) := by
    calc cexp (↑θ * I) * u = cexp (↑θ * I) * (↑‖u‖ * cexp (↑(arg u) * I)) := by
          rw [norm_mul_exp_arg_mul_I]
      _ = ↑‖u‖ * cexp (↑(θ + arg u) * I) := by
          push_cast; rw [add_mul, Complex.exp_add]; ring
  have h1 : a * conj (cexp (↑θ * I) * c) = conj (cexp (↑θ * I) * u) := by
    simp only [hu, map_mul, Complex.conj_conj]; ring
  rw [h1, Complex.conj_re, key, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hu,
    norm_mul, Complex.norm_conj]

/-- (B.8) squared: `|a + e^{iθ} c|² = (|a| + |c|)² cos² φ + (|a| - |c|)² sin² φ`,
`φ = (θ + arg (conj a · c)) / 2`. -/
theorem norm_add_exp_mul_sq (a c : ℂ) (θ : ℝ) :
    ‖a + exp (↑θ * I) * c‖ ^ 2 =
      (‖a‖ + ‖c‖) ^ 2 * Real.cos ((θ + arg (conj a * c)) / 2) ^ 2 +
        (‖a‖ - ‖c‖) ^ 2 * Real.sin ((θ + arg (conj a * c)) / 2) ^ 2 := by
  set φ := (θ + arg (conj a * c)) / 2 with hφ
  have hc : Real.cos (θ + arg (conj a * c)) = 2 * Real.cos φ ^ 2 - 1 := by
    rw [← Real.cos_two_mul, hφ]; ring_nf
  rw [Complex.sq_norm, Complex.normSq_add, re_mul_conj_exp_mul, hc, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Real.sin_sq]
  ring

/-- `∫₀^{2π} |cos((θ + ψ)/2)| dθ = 4`. -/
theorem integral_abs_cos_half (ψ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, |Real.cos ((θ + ψ) / 2)| = 4 := by
  have hper : Function.Periodic (fun u => |Real.cos u|) π := fun u => by
    simp [Real.cos_add_pi]
  have h1 : ∫ θ in (0 : ℝ)..2 * π, |Real.cos ((θ + ψ) / 2)| =
      ∫ x in ψ..2 * π + ψ, |Real.cos (x / 2)| := by
    have := intervalIntegral.integral_comp_add_right (fun x => |Real.cos (x / 2)|) ψ
      (a := 0) (b := 2 * π)
    simpa only [zero_add] using this
  have h2 : ∫ x in ψ..2 * π + ψ, |Real.cos (x / 2)| =
      2 * ∫ u in ψ / 2..ψ / 2 + π, |Real.cos u| := by
    rw [intervalIntegral.integral_comp_div (fun u => |Real.cos u|) two_ne_zero, smul_eq_mul]
    congr 2; ring
  have h3 : ∫ u in ψ / 2..ψ / 2 + π, |Real.cos u| =
      ∫ u in -(π / 2)..-(π / 2) + π, |Real.cos u| :=
    hper.intervalIntegral_add_eq _ _
  have h4 : ∫ u in -(π / 2)..-(π / 2) + π, |Real.cos u| = 2 := by
    rw [show -(π / 2) + π = π / 2 by ring]
    rw [intervalIntegral.integral_congr (g := Real.cos)]
    · simp [integral_cos]; norm_num
    · intro u hu
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hu)
  rw [h1, h2, h3, h4]; norm_num

/-- (B.8): `|a + e^{iθ} c| ≥ (|a| + |c|) |cos φ|`. -/
theorem norm_add_exp_mul_ge (a c : ℂ) (θ : ℝ) :
    (‖a‖ + ‖c‖) * |Real.cos ((θ + arg (conj a * c)) / 2)| ≤ ‖a + exp (↑θ * I) * c‖ := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow, sq_abs,
    norm_add_exp_mul_sq]
  nlinarith [sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (Real.sin ((θ + arg (conj a * c)) / 2))]

/-- Equality in (B.8) when `|a| = |c|`. -/
theorem norm_add_exp_mul_eq_of_norm_eq {a c : ℂ} (h : ‖a‖ = ‖c‖) (θ : ℝ) :
    ‖a + exp (↑θ * I) * c‖ = (‖a‖ + ‖c‖) * |Real.cos ((θ + arg (conj a * c)) / 2)| := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_add_exp_mul_sq, mul_pow, sq_abs, h, sub_self]
  nlinarith [Real.sin_sq_add_cos_sq ((θ + arg (conj a * c)) / 2)]

/-- `θ ↦ |a + e^{iθ} c|` is continuous. -/
theorem continuous_norm_add_exp_mul (a c : ℂ) :
    Continuous fun θ : ℝ => ‖a + exp (↑θ * I) * c‖ := by
  fun_prop

/-- (B.9): `∫₀^{2π} |a + e^{iθ} c| dθ ≥ 4 (|a| + |c|)`. -/
theorem integral_norm_add_exp_mul_ge (a c : ℂ) :
    4 * (‖a‖ + ‖c‖) ≤ ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * c‖ := by
  have h1 : ∫ θ in (0 : ℝ)..2 * π, (‖a‖ + ‖c‖) * |Real.cos ((θ + arg (conj a * c)) / 2)| =
      4 * (‖a‖ + ‖c‖) := by
    rw [intervalIntegral.integral_const_mul, integral_abs_cos_half]; ring
  rw [← h1]
  refine intervalIntegral.integral_mono_on two_pi_pos.le ?_ ?_ fun θ _ => norm_add_exp_mul_ge a c θ
  · exact (by fun_prop : Continuous fun θ : ℝ =>
      (‖a‖ + ‖c‖) * |Real.cos ((θ + arg (conj a * c)) / 2)|).intervalIntegrable _ _
  · exact (continuous_norm_add_exp_mul a c).intervalIntegrable _ _

/-- Equality in (B.9) when `|a| = |c|`. -/
theorem integral_norm_add_exp_mul_of_norm_eq {a c : ℂ} (h : ‖a‖ = ‖c‖) :
    ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * c‖ = 4 * (‖a‖ + ‖c‖) := by
  rw [intervalIntegral.integral_congr (g := fun θ =>
    (‖a‖ + ‖c‖) * |Real.cos ((θ + arg (conj a * c)) / 2)|)
    fun θ _ => norm_add_exp_mul_eq_of_norm_eq h θ,
    intervalIntegral.integral_const_mul, integral_abs_cos_half]
  ring

/-- Strict inequality in (B.9) when `|a| ≠ |c|`. -/
theorem integral_norm_add_exp_mul_gt {a c : ℂ} (h : ‖a‖ ≠ ‖c‖) :
    4 * (‖a‖ + ‖c‖) < ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * c‖ := by
  have h1 : ∫ θ in (0 : ℝ)..2 * π, (‖a‖ + ‖c‖) * |Real.cos ((θ + arg (conj a * c)) / 2)| =
      4 * (‖a‖ + ‖c‖) := by
    rw [intervalIntegral.integral_const_mul, integral_abs_cos_half]; ring
  rw [← h1]
  have hcont : Continuous fun θ : ℝ =>
      (‖a‖ + ‖c‖) * |Real.cos ((θ + arg (conj a * c)) / 2)| := by fun_prop
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pi_pos
    hcont.continuousOn (continuous_norm_add_exp_mul a c).continuousOn
    (fun θ _ => norm_add_exp_mul_ge a c θ) ?_
  set ψ := arg (conj a * c) with hψ
  refine ⟨π - ψ, ⟨?_, ?_⟩, ?_⟩
  · linarith [Complex.arg_le_pi (conj a * c)]
  · linarith [Complex.neg_pi_lt_arg (conj a * c), Real.pi_pos]
  · have hq : (π - ψ + ψ) / 2 = π / 2 := by ring
    have hsq := norm_add_exp_mul_sq a c (π - ψ)
    rw [← hψ, hq, Real.sin_pi_div_two, Real.cos_pi_div_two] at hsq
    have hpos : 0 < ‖a + exp (↑(π - ψ) * I) * c‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
      rw [← h0] at hsq
      have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
      nlinarith
    simp only [hq, Real.cos_pi_div_two, abs_zero, mul_zero]
    exact hpos

/-- **Lemma B.4** (p. 28): `(2π)⁻¹ ∫₀^{2π} |a + e^{iθ} conj b| dθ ≥ (2/π)(|a| + |b|)`, with
equality if and only if `|a| = |b|`. -/
theorem lemmaB_4 (a b : ℂ) :
    2 / π * (‖a‖ + ‖b‖) ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * conj b‖ ∧
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * conj b‖ =
          2 / π * (‖a‖ + ‖b‖) ↔ ‖a‖ = ‖b‖) := by
  have hc : ‖conj b‖ = ‖b‖ := Complex.norm_conj b
  have hI := integral_norm_add_exp_mul_ge a (conj b)
  have hid : (2 * π)⁻¹ * (4 * (‖a‖ + ‖b‖)) = 2 / π * (‖a‖ + ‖b‖) := by
    field_simp; ring
  rw [hc] at hI
  refine ⟨?_, ?_⟩
  · rw [← hid]
    exact mul_le_mul_of_nonneg_left hI (inv_nonneg.2 two_pi_pos.le)
  · constructor
    · intro heq
      by_contra hne
      have hlt := integral_norm_add_exp_mul_gt (a := a) (c := conj b) (by rwa [hc])
      rw [hc] at hlt
      have := mul_lt_mul_of_pos_left hlt (inv_pos.2 two_pi_pos)
      rw [hid] at this
      linarith
    · intro h
      rw [integral_norm_add_exp_mul_of_norm_eq (c := conj b) (by rwa [hc]), hc, ← hid, h]

/-! ### Lemma 6.1 -/

/-- `|Q_θ(e^{it})| = |p(e^{it}) + e^{iθ} conj (e^{-int} p(e^{it}))| / 2`. -/
theorem norm_eval_Qθ_circle {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ t : ℝ) :
    ‖(Qθ n p θ).eval (exp (↑t * I))‖ =
      ‖p.eval (exp (↑t * I)) +
          exp (↑θ * I) * conj (exp (-(↑n * ↑t * I)) * p.eval (exp (↑t * I)))‖ / 2 := by
  have hconj : conj (exp (-(↑n * ↑t * I)) * p.eval (exp (↑t * I))) =
      exp (↑n * ↑t * I) * conj (p.eval (exp (↑t * I))) := by
    rw [map_mul, ← Complex.exp_conj]; congr 2; simp [map_mul]
  have h : exp (-(↑θ / 2 * I)) * exp (↑θ * I) = exp (↑θ / 2 * I) := by
    rw [← Complex.exp_add]; ring_nf
  have hn : ‖exp (-(↑θ / 2 * I))‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [eval_Qθ, conjRecip_eval_circle hp t]
  have key : exp (-(↑θ / 2 * I)) / 2 * p.eval (exp (↑t * I)) +
      exp (↑θ / 2 * I) / 2 * (exp (↑n * ↑t * I) * conj (p.eval (exp (↑t * I)))) =
      exp (-(↑θ / 2 * I)) / 2 * (p.eval (exp (↑t * I)) +
        exp (↑θ * I) * conj (exp (-(↑n * ↑t * I)) * p.eval (exp (↑t * I)))) := by
    rw [hconj, ← h]; ring
  rw [key, norm_mul, norm_div, hn, Complex.norm_two]
  ring

/-- The inner integral of Lemma 6.1: `∫₀^{2π} |Q_θ(e^{it})| dθ = 4 |p(e^{it})|`. -/
theorem integral_norm_eval_Qθ_circle {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (t : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).eval (exp (↑t * I))‖ = 4 * ‖p.eval (exp (↑t * I))‖ := by
  have hc : ‖p.eval (exp (↑t * I))‖ =
      ‖conj (exp (-(↑n * ↑t * I)) * p.eval (exp (↑t * I)))‖ := by
    rw [Complex.norm_conj, norm_mul, Complex.norm_exp]; simp
  rw [intervalIntegral.integral_congr (g := fun θ => ‖p.eval (exp (↑t * I)) +
      exp (↑θ * I) * conj (exp (-(↑n * ↑t * I)) * p.eval (exp (↑t * I)))‖ / 2)
    fun θ _ => norm_eval_Qθ_circle hp θ t,
    intervalIntegral.integral_div, integral_norm_add_exp_mul_of_norm_eq hc, ← hc]
  ring

/-- `(θ, t) ↦ |Q_θ(e^{it})|` is jointly continuous. -/
theorem continuous_norm_eval_Qθ (n : ℕ) (p : ℂ[X]) :
    Continuous fun x : ℝ × ℝ => ‖(Qθ n p x.1).eval (exp (↑x.2 * I))‖ := by
  simp only [eval_Qθ]; fun_prop

/-- `θ ↦ ‖Q_θ‖_{L¹}` is continuous (lines 1538–1550). -/
theorem continuous_l1Norm_Qθ (n : ℕ) (p : ℂ[X]) : Continuous fun θ : ℝ => l1Norm (Qθ n p θ) := by
  unfold l1Norm
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π))
  exact continuous_norm_eval_Qθ n p

/-- Fubini for `(θ, t) ↦ |Q_θ(e^{it})|` on `[0, 2π]²`. -/
theorem integral_integral_norm_eval_Qθ_swap (n : ℕ) (p : ℂ[X]) :
    ∫ θ in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π, ‖(Qθ n p θ).eval (exp (↑t * I))‖ =
      ∫ t in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).eval (exp (↑t * I))‖ := by
  apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun θ t => ‖(Qθ n p θ).eval (exp (↑t * I))‖)
  exact ((continuous_norm_eval_Qθ n p).continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- **Lemma 6.1** (p. 11): with `Q_θ = (e^{-iθ/2} p + e^{iθ/2} p*) / 2`,
`(2π)⁻¹ ∫₀^{2π} ‖Q_θ‖_{L¹} dθ = (2/π) ‖p‖_{L¹}`. -/
theorem lemma6_1 {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        l1Norm (C (exp (-(↑θ / 2 * I)) / 2) * p + C (exp (↑θ / 2 * I) / 2) * conjRecip n p) =
      2 / π * l1Norm p := by
  change (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, l1Norm (Qθ n p θ) = _
  unfold l1Norm
  rw [intervalIntegral.integral_const_mul, integral_integral_norm_eval_Qθ_swap,
    intervalIntegral.integral_congr (g := fun t => 4 * ‖p.eval (exp (↑t * I))‖)
      (fun t _ => integral_norm_eval_Qθ_circle hp t), intervalIntegral.integral_const_mul]
  generalize ∫ t in (0 : ℝ)..2 * π, ‖p.eval (exp (↑t * I))‖ = A
  field_simp
  ring

/-- Lemma 6.1 written with `Qθ`. -/
theorem integral_l1Norm_Qθ {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, l1Norm (Qθ n p θ) = 2 / π * l1Norm p := by
  exact lemma6_1 hp

/-! ### Proposition 6.2 -/

/-- Proposition 5.1 applied to `Q_θ`: `‖Q_θ‖_{L¹} ≥ ∑_j β_j(R) |coeff_j Q_θ|` (line 818). -/
theorem weightedCoeff_Qθ_le {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖(Qθ n p θ).coeff j‖ ≤ l1Norm (Qθ n p θ) := by
  exact proposition5_1 hR hβ (natDegree_Qθ_le hp θ) (conjRecip_Qθ hp θ)

/-- `θ ↦ ∑_j w_j |coeff_j Q_θ|` is continuous. -/
theorem continuous_weightedCoeff_Qθ (n : ℕ) (p : ℂ[X]) (w : ℕ → ℝ) :
    Continuous fun θ : ℝ => ∑ j ∈ Finset.range (n + 1), w j * ‖(Qθ n p θ).coeff j‖ := by
  simp only [coeff_Qθ_apply]; fun_prop

/-- Lemma B.4 for one coefficient of `Q_θ`: `∫₀^{2π} |coeff_j Q_θ| dθ ≥ 2 (|a_j| + |a_{n-j}|)`. -/
theorem integral_norm_coeff_Qθ_ge {n : ℕ} (p : ℂ[X]) {j : ℕ} (hj : j ≤ n) :
    2 * (‖p.coeff j‖ + ‖p.coeff (n - j)‖) ≤ ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).coeff j‖ := by
  have hI := integral_norm_add_exp_mul_ge (p.coeff j) (conj (p.coeff (n - j)))
  rw [Complex.norm_conj] at hI
  have : ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).coeff j‖ =
      (∫ θ in (0 : ℝ)..2 * π, ‖p.coeff j + exp (↑θ * I) * conj (p.coeff (n - j))‖) / 2 := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun θ _ => norm_coeff_Qθ p hj θ
  rw [this]
  linarith

/-- Reflection of a symmetric weighted sum: `∑_j w_j |a_{n-j}| = ∑_j w_j |a_j|`. -/
theorem sum_mul_norm_coeff_reflect {n : ℕ} {w : ℕ → ℝ} (hws : ∀ j ≤ n, w (n - j) = w j)
    (p : ℂ[X]) :
    ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff (n - j)‖ =
      ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff j‖ := by
  have h1 : ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff (n - j)‖ =
      ∑ j ∈ Finset.range (n + 1), w (n - j) * ‖p.coeff (n - j)‖ :=
    Finset.sum_congr rfl fun j hj => by
      rw [hws j (by simp at hj; omega)]
  rw [h1]
  have := Finset.sum_range_reflect (fun j => w j * ‖p.coeff j‖) (n + 1)
  simpa only [add_tsub_cancel_right] using this

/-- The chain (6.2)–(6.3) for nonnegative symmetric weights `w`:
`(2π)⁻¹ ∫₀^{2π} ∑_j w_j |coeff_j Q_θ| dθ ≥ (2/π) ∑_j w_j |a_j|`. -/
theorem integral_weightedCoeff_Qθ_ge {n : ℕ} {w : ℕ → ℝ} (hw : ∀ j ≤ n, 0 ≤ w j)
    (hws : ∀ j ≤ n, w (n - j) = w j) (p : ℂ[X]) :
    2 / π * ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff j‖ ≤
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        ∑ j ∈ Finset.range (n + 1), w j * ‖(Qθ n p θ).coeff j‖ := by
  rw [intervalIntegral.integral_finsetSum (f := fun j θ => w j * ‖(Qθ n p θ).coeff j‖)
    fun j _ => (continuous_const.mul (continuous_coeff_Qθ n p j).norm).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul]
  have h2 : ∑ j ∈ Finset.range (n + 1), w j * (2 * (‖p.coeff j‖ + ‖p.coeff (n - j)‖)) =
      2 * (∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff j‖ +
        ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff (n - j)‖) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc 2 / π * ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff j‖
      = (2 * π)⁻¹ * ∑ j ∈ Finset.range (n + 1),
          w j * (2 * (‖p.coeff j‖ + ‖p.coeff (n - j)‖)) := by
        rw [h2, sum_mul_norm_coeff_reflect hws p]; field_simp; ring
    _ ≤ _ := by
        gcongr with j hj
        · exact hw j (by simp at hj; omega)
        · exact integral_norm_coeff_Qθ_ge p (by simp at hj; omega)

/-- The integrated form of `weightedCoeff_Qθ_le` (first inequality of (6.3)). -/
theorem integral_weightedCoeff_Qθ_le {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∫ θ in (0 : ℝ)..2 * π, ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖(Qθ n p θ).coeff j‖ ≤
      ∫ θ in (0 : ℝ)..2 * π, l1Norm (Qθ n p θ) := by
  refine intervalIntegral.integral_mono_on two_pi_pos.le ?_ ?_
    fun θ _ => weightedCoeff_Qθ_le hR hβ hp θ
  · exact (continuous_weightedCoeff_Qθ n p _).intervalIntegrable _ _
  · exact (continuous_l1Norm_Qθ n p).intervalIntegrable _ _

/-- **Theorem 1.1** (p. 1), the weighted inequality (1.3), which is also **Proposition 6.2**
(p. 12): if `β_j(R) ≥ 0` for `0 ≤ j ≤ n`, then `‖p‖_{L¹} ≥ ∑_{j=0}^n β_j(R)|a_j|` for every
polynomial `p` of degree at most `n`. -/
theorem theorem1_1_weighted {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := by
  have hw : ∀ j ≤ n, 0 ≤ (beta R j).re := fun j hj => (Complex.nonneg_iff.1 (hβ j hj)).1
  have hws : ∀ j ≤ n, (beta R (n - j)).re = (beta R j).re := fun j hj =>
    congrArg Complex.re (hR.beta_symm hj)
  have h1 := integral_weightedCoeff_Qθ_ge hw hws p
  have h2 := mul_le_mul_of_nonneg_left (integral_weightedCoeff_Qθ_le hR hβ hp)
    (inv_nonneg.2 two_pi_pos.le)
  have h3 := integral_l1Norm_Qθ hp
  have hpos : (0 : ℝ) < 2 / π := by positivity
  exact le_of_mul_le_mul_left (by linarith) hpos

/-! ### Equality in (1.3) (used for Corollary 1.2) -/

/-- A continuous, nonnegative, `2π`-periodic function with nonpositive integral over `[0, 2π]`
vanishes identically. -/
private theorem eq_zero_of_periodic_of_integral_nonpos {E : ℝ → ℝ} (hc : Continuous E)
    (hper : Function.Periodic E (2 * π)) (hnn : ∀ θ, 0 ≤ E θ)
    (hint : ∫ θ in (0 : ℝ)..2 * π, E θ ≤ 0) (θ : ℝ) : E θ = 0 := by
  obtain ⟨y, hy, hEy⟩ := hper.exists_mem_Ico₀ two_pi_pos θ
  rw [hEy]
  by_contra hne
  have hpos : 0 < E y := lt_of_le_of_ne (hnn y) (Ne.symm hne)
  have := intervalIntegral.integral_pos two_pi_pos hc.continuousOn (fun x _ => hnn x)
    ⟨y, Set.Ico_subset_Icc_self hy, hpos⟩
  linarith

/-- If `p` attains equality in (1.3), then every `Q_θ` attains equality in Proposition 5.1
(`E(θ) = 0` in the proof of Corollary 1.2, lines 1531–1552). -/
theorem l1Norm_Qθ_eq_weightedCoeff_of_eq {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖) (θ : ℝ) :
    l1Norm (Qθ n p θ) = ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖(Qθ n p θ).coeff j‖ := by
  have hw : ∀ j ≤ n, 0 ≤ (beta R j).re := fun j hj => (Complex.nonneg_iff.1 (hβ j hj)).1
  have hws : ∀ j ≤ n, (beta R (n - j)).re = (beta R j).re := fun j hj =>
    congrArg Complex.re (hR.beta_symm hj)
  set S : ℝ → ℝ := fun θ => ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖(Qθ n p θ).coeff j‖
    with hS
  have hSc : Continuous S := continuous_weightedCoeff_Qθ n p _
  have hLc : Continuous fun θ => l1Norm (Qθ n p θ) := continuous_l1Norm_Qθ n p
  have hint : ∫ θ in (0 : ℝ)..2 * π, (l1Norm (Qθ n p θ) - S θ) ≤ 0 := by
    rw [intervalIntegral.integral_sub (hLc.intervalIntegrable _ _) (hSc.intervalIntegrable _ _)]
    have h1 := integral_l1Norm_Qθ hp
    have h2 := integral_weightedCoeff_Qθ_ge hw hws p
    rw [← heq] at h2
    by_contra hlt
    replace hlt := not_le.1 hlt
    have := mul_pos (inv_pos.2 two_pi_pos) hlt
    rw [mul_sub] at this
    linarith
  have hz := eq_zero_of_periodic_of_integral_nonpos (E := fun θ => l1Norm (Qθ n p θ) - S θ)
    (hLc.sub hSc)
    (fun θ => by simp only [Qθ_add_two_pi, l1Norm_neg, hS, coeff_neg, norm_neg])
    (fun θ => sub_nonneg.2 (weightedCoeff_Qθ_le hR hβ hp θ)) hint θ
  exact sub_eq_zero.1 hz

/-! ### Theorem 1.1 -/

/-- A complex number `z ≥ 0` equals its norm. -/
private theorem ofReal_norm_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ((‖z‖ : ℝ) : ℂ) = z := by
  rw [← Complex.re_eq_norm.2 hz]
  exact (Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hz)).symm

/-- **Theorem 1.1** (p. 2): equality holds in (1.3) when `p = R`. -/
theorem theorem1_1_eq {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n) (hb : ∀ j, 0 ≤ R.coeff j) :
    l1Norm R = ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖R.coeff j‖ := by
  have h := congrArg Complex.re (lemma2_2 hdeg)
  rw [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : R.coeff j = ((‖R.coeff j‖ : ℝ) : ℂ) := (ofReal_norm_of_nonneg (hb j)).symm
  rw [this, Complex.re_ofReal_mul, mul_comm]
  simp

/-- `R + ε z^j` has degree at most `n` for `j ≤ n`. -/
theorem natDegree_add_C_mul_X_pow_le {n j : ℕ} {R : ℂ[X]} (hR : R.natDegree ≤ n) (hj : j ≤ n)
    (ε : ℂ) : (R + C ε * X ^ j).natDegree ≤ n := by
  exact natDegree_add_le_of_degree_le hR ((natDegree_C_mul_X_pow_le ε j).trans hj)

/-- `|b_i| ≤ |coeff_i (R + ε z^j)|` for `b_i ≥ 0` and `ε ≥ 0` (proof of Theorem 1.1, line 849). -/
theorem norm_coeff_le_norm_coeff_add_C_mul_X_pow {R : ℂ[X]} (hb : ∀ i, 0 ≤ R.coeff i) {ε : ℝ}
    (hε : 0 ≤ ε) (j i : ℕ) : ‖R.coeff i‖ ≤ ‖(R + C (ε : ℂ) * X ^ j).coeff i‖ := by
  rw [coeff_add, coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    have h0 : R.coeff i = ((‖R.coeff i‖ : ℝ) : ℂ) := (ofReal_norm_of_nonneg (hb i)).symm
    conv_rhs => rw [h0]
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) hε)]
    linarith
  · rw [add_zero]

/-- A function with a minimum at `0` from the right has nonnegative derivative at `0`. -/
private theorem nonneg_of_hasDerivAt_of_forall_le {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (h : ∀ ε > 0, f 0 ≤ f ε) : 0 ≤ f' := by
  refine ge_of_tendsto hf.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (h t ht))

/-- Condition (2) of Theorem 1.1 implies `Re β_j(R) ≥ 0` (lines 847–855). -/
theorem re_beta_nonneg_of_forall_le {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (h : ∀ p : ℂ[X], p.natDegree ≤ n → (∀ j ≤ n, ‖R.coeff j‖ ≤ ‖p.coeff j‖) →
      l1Norm R ≤ l1Norm p) {j : ℕ} (hj : j ≤ n) : 0 ≤ (beta R j).re := by
  refine nonneg_of_hasDerivAt_of_forall_le (lemma2_3 hR.ne_zero j) fun ε hε => ?_
  simp only [Complex.ofReal_zero, map_zero, zero_mul, add_zero]
  exact h _ (natDegree_add_C_mul_X_pow_le hR.natDegree_le hj _) fun i _ =>
    norm_coeff_le_norm_coeff_add_C_mul_X_pow hR.coeff_nonneg hε.le j i

/-- **Theorem 1.1** (p. 1), the equivalence: `β_j(R) ≥ 0` for all `0 ≤ j ≤ n` if and only if
every polynomial `p = ∑_{j=0}^n a_j z^j` with `|a_j| ≥ b_j` satisfies `‖p‖_{L¹} ≥ ‖R‖_{L¹}`. -/
theorem theorem1_1 {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) :
    (∀ j ≤ n, 0 ≤ beta R j) ↔
      ∀ p : ℂ[X], p.natDegree ≤ n → (∀ j ≤ n, ‖R.coeff j‖ ≤ ‖p.coeff j‖) →
        l1Norm R ≤ l1Norm p := by
  constructor
  · intro hβ p hp hab
    calc l1Norm R = ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖R.coeff j‖ :=
          theorem1_1_eq hR.natDegree_le hR.coeff_nonneg
      _ ≤ ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hab j (by simp at hj; omega))
              (Complex.nonneg_iff.1 (hβ j (by simp at hj; omega))).1
      _ ≤ l1Norm p := theorem1_1_weighted hR hβ hp
  · intro h j hj
    exact Complex.nonneg_iff.2 ⟨re_beta_nonneg_of_forall_le hR h hj,
      (lemma2_1_im hR.im_coeff j).symm⟩

end WL1

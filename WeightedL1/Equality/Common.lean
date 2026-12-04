/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Dirichlet
public import WeightedL1.Rigidity

/-!
# M13, part 1. Common tools for the equality cases

Tools shared by the proofs of Lemma 7.5 (even degree) and Lemma 7.7 (odd degree)
(blueprint M13, §§1–5):

* the functions `G = tan(π H_*/4)` (`tanHerglotz`) and `b = tan(π h/4)` of Lemma 7.3
  (`tanTrigPhase`), whose Taylor coefficients are the `α_k` and `η_k` of the paper;
* odd functions have vanishing even Taylor coefficients (`taylorCoeff_eq_zero_of_odd`), and the
  oddness of `G` and `b` in the odd case (`tanHerglotz_neg`, `tanTrigPhase_neg`);
* the Toeplitz rigidity step `‖T_d(η)‖ = 1 ≥ ‖T_d(α)‖ ⇒ |η_k| = α_k`
  (`norm_eq_of_opNorm_toeplitz`, `norm_eq_of_opNorm_toeplitz_odd`);
* bridges to Lemmas 4.5, 4.6, 7.3 and B.2 (`alpha_eta_of_equality`,
  `taylorCoeff_tanHerglotz_pos`, `taylorCoeff_tanHerglotz_eq`, `tanTrigPhase_eq`);
* from the phases to the zeros of `T` (`integral_realTrig_mul_shift_eq`,
  `realTrig_eq_zero_of_jump`, using Lemma B.5);
* from `n` zeros to `p = c D_n(e^{iθ} z)` (`exists_eq_const_mul_dirichlet`).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### §1. The functions `G` and `b` -/

/-- The Schur function `G = tan(π H_* / 4)` of (4.7), `H_* = herglotz σ`; its Taylor coefficients
are the `α_k` of Lemma 4.6. -/
def tanHerglotz (σ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.tan (↑π / 4 * herglotz σ z)

/-- The function `b = tan(π h / 4)` of Lemma 7.3, `h = μ + 2 ∑_{k=1}^d q_k z^k`,
`μ = σ̂(0) ph(ξ₀)`, `q_k = σ̂(k) ph(ξ_k)`; its Taylor coefficients are the `η_k`.  The body is the
function of the statement of `lemma7_3`, verbatim. -/
def tanTrigPhase (σ : ℝ → ℝ) (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) (z : ℂ) : ℂ :=
  Complex.tan (↑π / 4 * (fourierCoeffR σ 0 * ph ξ₀ +
    2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * ph (ξ k) * z ^ k))

/-! ### §2. Odd functions -/

/-- An odd function has vanishing even Taylor coefficients at `0`. -/
theorem taylorCoeff_eq_zero_of_odd {f : ℂ → ℂ} (hf : ∀ z, f (-z) = -f z) {k : ℕ}
    (hk : Even k) : taylorCoeff f k = 0 := by
  sorry

/-- If `σ(t + π) = -σ(t)`, then the Herglotz integral `H_*` of `σ` is odd (TeX line 1403). -/
theorem herglotz_neg {σ : ℝ → ℝ} (hanti : ∀ t, σ (t + π) = -σ t) (z : ℂ) :
    herglotz σ (-z) = -herglotz σ z := by
  sorry

/-- If `σ(t + π) = -σ(t)`, then `G = tan(π H_*/4)` is odd. -/
theorem tanHerglotz_neg {σ : ℝ → ℝ} (hanti : ∀ t, σ (t + π) = -σ t) (z : ℂ) :
    tanHerglotz σ (-z) = -tanHerglotz σ z := by
  sorry

/-- If `μ = 0` and `q_k = 0` for even `k`, then `b` is odd (TeX line 1413). -/
theorem tanTrigPhase_neg {σ : ℝ → ℝ} {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    (h0 : fourierCoeffR σ 0 * ph ξ₀ = 0)
    (hev : ∀ k ∈ Finset.Icc 1 d, Even k → fourierCoeffR σ k * ph (ξ k) = 0) (z : ℂ) :
    tanTrigPhase σ d ξ₀ ξ (-z) = -tanTrigPhase σ d ξ₀ ξ z := by
  sorry

/-! ### §3. Toeplitz rigidity -/

/-- If `|η_k| ≤ α_k`, `α_k > 0` (`k ≤ d`), `‖T_d(η)‖ = 1` and `‖T_d(α)‖ ≤ 1`, then `|η_k| = α_k`
(TeX lines 1206–1213: domination and Lemma B.3). -/
theorem norm_eq_of_opNorm_toeplitz {d : ℕ} {α η : ℕ → ℂ} (hpos : ∀ k ≤ d, 0 < α k)
    (hle : ∀ k ≤ d, (‖η k‖ : ℂ) ≤ α k) (hη : opNorm (toeplitz d η) = 1)
    (hα : opNorm (toeplitz d α) ≤ 1) {k : ℕ} (hk : k ≤ d) : (‖η k‖ : ℂ) = α k := by
  sorry

/-- The odd version (TeX lines 1423–1434: Lemma 7.6, domination and Lemma B.3): if the even
coefficients of `α` and `η` vanish, `|η_{2j+1}| ≤ α_{2j+1}`, `α_{2j+1} > 0` (`j ≤ m`),
`‖T_{2m+1}(η)‖ = 1` and `‖T_{2m+1}(α)‖ ≤ 1`, then `|η_{2j+1}| = α_{2j+1}`. -/
theorem norm_eq_of_opNorm_toeplitz_odd {m : ℕ} {α η : ℕ → ℂ}
    (hα0 : ∀ j ≤ m, α (2 * j) = 0) (hη0 : ∀ j ≤ m, η (2 * j) = 0)
    (hpos : ∀ j ≤ m, 0 < α (2 * j + 1))
    (hle : ∀ j ≤ m, (‖η (2 * j + 1)‖ : ℂ) ≤ α (2 * j + 1))
    (hη : opNorm (toeplitz (2 * m + 1) η) = 1) (hα : opNorm (toeplitz (2 * m + 1) α) ≤ 1)
    {j : ℕ} (hj : j ≤ m) : (‖η (2 * j + 1)‖ : ℂ) = α (2 * j + 1) := by
  sorry

/-! ### §4. Bridges to §4 and Lemma 7.3 -/

/-- Lemmas 4.5, 4.6, 7.3 and Theorem 4.2 in the form used by Lemmas 7.5 and 7.7: under the
hypotheses of Lemma 7.3, `‖T_d(η)‖ = 1`, `‖T_d(α)‖ ≤ 1` and `|η_k| ≤ α_k` for `k ≤ d`. -/
theorem alpha_eta_of_equality {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ) (ξ : ℕ → ℂ)
    (hT : ∃ t, realTrig d ξ₀ ξ t ≠ 0)
    (heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| =
      (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖) :
    opNorm (toeplitz d (taylorCoeff (tanTrigPhase σ d ξ₀ ξ))) = 1 ∧
      opNorm (toeplitz d (taylorCoeff (tanHerglotz σ))) ≤ 1 ∧
      ∀ k ≤ d, (‖taylorCoeff (tanTrigPhase σ d ξ₀ ξ) k‖ : ℂ) ≤ taylorCoeff (tanHerglotz σ) k := by
  sorry

/-- Positivity of the Taylor coefficients of `G` (`lemma4_6_pos`; TeX lines 1197 and 1430, a gap
of the paper): `α_k > 0` whenever `σ̂(k) > 0`, `k ≤ d`. -/
theorem taylorCoeff_tanHerglotz_pos {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {d : ℕ} (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) {k : ℕ} (hkd : k ≤ d)
    (hpos : 0 < fourierCoeffR σ k) : 0 < taylorCoeff (tanHerglotz σ) k := by
  sorry

/-- Taylor coefficients of the polynomial function `x + ∑_{i=1}^N c_i z^i`. -/
private theorem taylorCoeff_const_add_sum_pow (x : ℂ) (c : ℕ → ℂ) {N k : ℕ} (hk : k ≤ N) :
    taylorCoeff (fun z => x + ∑ i ∈ Finset.Icc 1 N, c i * z ^ i) k = if k = 0 then x else c k := by
  sorry

/-- `tan` is analytic at real points of `(-π/2, π/2)`. -/
private theorem analyticAt_tan_ofReal {x : ℝ} (hx : |x| < π / 2) :
    AnalyticAt ℂ Complex.tan (x : ℂ) := by
  sorry

/-- The Taylor coefficients of `π H_* / 4` (Lemma 4.5; **bridge** to M08): `π σ̂(0)/4` and
`π σ̂(k)/2` for `k ≥ 1`. -/
theorem taylorCoeff_mul_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    (k : ℕ) :
    taylorCoeff (fun z => ↑π / 4 * herglotz σ z) k =
      if k = 0 then ↑π / 4 * fourierCoeffR σ 0 else ↑π / 2 * fourierCoeffR σ k := by
  sorry

/-- Truncation (TeX lines 1221–1224 and 1442–1445, via Lemma B.2): for `k ≤ N`, `α_k` is the
`k`-th Taylor coefficient of `tan(x + ∑_{i=1}^N v_i z^i)`, `x = π σ̂(0)/4`, `v_i = π σ̂(i)/2`. -/
theorem taylorCoeff_tanHerglotz_eq {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {N : ℕ} (hk : ∀ k ∈ Finset.Icc 1 N, 0 ≤ fourierCoeffR σ k) {x : ℝ}
    (hx : π / 4 * (fourierCoeffR σ 0).re = x) {k : ℕ} (hkN : k ≤ N) :
    taylorCoeff (tanHerglotz σ) k =
      taylorCoeff (fun z => Complex.tan ((x : ℂ) +
        ∑ i ∈ Finset.Icc 1 N, ((π / 2 * (fourierCoeffR σ i).re : ℝ) : ℂ) * z ^ i)) k := by
  sorry

/-- `b` in the form `tan(x + ∑_{i=1}^d u_i z^i)` of Lemma 7.4, `u_i = π q_i / 2`, when
`π μ / 4 = x` is real. -/
theorem tanTrigPhase_eq {σ : ℝ → ℝ} {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ} {x : ℝ}
    (hx : (π : ℂ) / 4 * (fourierCoeffR σ 0 * ph ξ₀) = x) :
    tanTrigPhase σ d ξ₀ ξ = fun z => Complex.tan ((x : ℂ) +
      ∑ i ∈ Finset.Icc 1 d, (π / 2 * (fourierCoeffR σ i * ph (ξ i))) * z ^ i) := by
  sorry

/-! ### §5. From the phases to the zeros -/

/-- If `s` is real and `s ph(ξ) = s e`, then `Re(ξ conj(e s)) = Re(s) |ξ|`. -/
private theorem re_mul_conj_of_phase {ξ s e : ℂ} (hs : s.im = 0) (h : s * ph ξ = s * e) :
    (ξ * conj (e * s)).re = s.re * ‖ξ‖ := by
  sorry

/-- The computation (7.12) / (7.16) (TeX lines 1234–1247 and 1455–1463): if the phases of the
`ξ_k` are `e^{ikθ}` (where `σ̂(k) ≠ 0`), `ξ₀ ≥ 0` and `T = realTrig d ξ₀ ξ` attains equality,
then `∫ T(t) σ(t + θ) dt = ∫ |T|`. -/
theorem integral_realTrig_mul_shift_eq {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσp : Function.Periodic σ (2 * π)) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    (hξ₀ : 0 ≤ ξ₀) (hreal : ∀ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).im = 0) {θ : ℝ}
    (hphase : ∀ k ∈ Finset.Icc 1 d,
      fourierCoeffR σ k * ph (ξ k) = fourierCoeffR σ k * exp ((k : ℂ) * θ * I))
    (heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| =
      (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖) :
    ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * σ (t + θ) =
      ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  sorry

/-- Lemma B.5 for `g(t) = σ(t + θ)`: if `∫ T g = ∫ |T|` and `σ` jumps between `±1` at `s`, then
`T(s - θ) = 0` (TeX lines 1257 and 1477). -/
theorem realTrig_eq_zero_of_jump {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσp : Function.Periodic σ (2 * π)) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    {θ : ℝ} (hint : ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * σ (t + θ) =
      ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t|)
    {s δ ε : ℝ} (hδ : 0 < δ) (hε : ε = 1 ∨ ε = -1)
    (hleft : ∀ t ∈ Set.Ioo (s - δ) s, σ t = ε) (hright : ∀ t ∈ Set.Ioo s (s + δ), σ t = -ε) :
    realTrig d ξ₀ ξ (s - θ) = 0 := by
  sorry

/-! ### §6. From the zeros to the rotated Dirichlet kernel -/

/-- A nonzero `p` of degree at most `n` vanishing at `e^{i(2πj/(n+1) - θ)}`, `1 ≤ j ≤ n` (the
zeros of `D_n(e^{iθ} z)`), is `c D_n(e^{iθ} z)` with `c ≠ 0` (TeX lines 1261–1265 and
1484–1488). -/
theorem exists_eq_const_mul_dirichlet {n : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ n)
    (θ : ℝ) (hroot : ∀ j ∈ Finset.Icc 1 n,
      p.eval (exp (((2 * π * j / (n + 1) - θ : ℝ) : ℂ) * I)) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, p.eval z = c * (dirichlet n).eval (exp ((θ : ℂ) * I) * z) := by
  sorry

/-! ### §7. Conjugate reciprocal polynomials -/

/-- The coefficients of a conjugate reciprocal `p`: `a_j = conj(a_{n-j})` for `j ≤ n`. -/
theorem coeff_eq_conj_of_conjRecip_eq {n : ℕ} {p : ℂ[X]} (hpc : conjRecip n p = p) {j : ℕ}
    (hj : j ≤ n) : p.coeff j = conj (p.coeff (n - j)) := by
  sorry

/-- `|a_{n-j}| = |a_j|` for a conjugate reciprocal `p` and `j ≤ n`. -/
theorem norm_coeff_sub_of_conjRecip_eq {n : ℕ} {p : ℂ[X]} (hpc : conjRecip n p = p) {j : ℕ}
    (hj : j ≤ n) : ‖p.coeff (n - j)‖ = ‖p.coeff j‖ := by
  sorry

/-- `(a p)^* = conj(a) p^*`. -/
theorem conjRecip_C_mul_eq_conj_mul (n : ℕ) (a : ℂ) (p : ℂ[X]) :
    conjRecip n (C a * p) = C (conj a) * conjRecip n p := by
  sorry

end WL1

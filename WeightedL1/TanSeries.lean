/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Jets

/-!
# M06. Taylor coefficients of the tangent

The derivative polynomials of `tan`, positivity of Taylor coefficients, jet majorization (core of
Lemma 4.6) and Lemma 7.4 (blueprint M06).

* `tanPoly r` is the polynomial with `tan^{(r)} = tanPoly r ∘ tan` (`iteratedDeriv_tan`); it has
  natural coefficients, only in degrees `j ≡ r + 1 (mod 2)`, `j ≤ r + 1`, all positive there.
* `tanCoeff x r = tan^{(r)}(x) / r!` for real `x`; `tanJet d x w = ∑_{r ≤ d} tanCoeff x r · w^r`
  is the jet of `tan ∘ F` when `F` has the jet `x + w` (`hasJet_tan_comp`).
* `JetMajorized d a b`: `|a_k| ≤ b_k` for `k ≤ d` (`b_k` real); closed under sums, products and
  `tanJet` (`tanJet_majorized`).
* `lemma7_4`: phase rigidity, via the algebraic `phase_rigidity_series`.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-- The derivative polynomials of the tangent: `tanPoly 0 = X` and
`tanPoly (r + 1) = (tanPoly r)' * (1 + X ^ 2)`, so that `tan^{(r)} = tanPoly r ∘ tan`. -/
def tanPoly : ℕ → ℕ[X]
  | 0 => X
  | r + 1 => derivative (tanPoly r) * (1 + X ^ 2)

/-- The `r`-th Taylor coefficient of `tan` at the real point `x`: `tan^{(r)}(x) / r!`. -/
def tanCoeff (x : ℝ) (r : ℕ) : ℝ :=
  aeval (Real.tan x) (tanPoly r) / r.factorial

/-- The jet `∑_{r ≤ d} t_r(x) w^r` of `tan(x + w)`, `t_r(x) = tanCoeff x r`. -/
def tanJet (d : ℕ) (x : ℝ) (w : PowerSeries ℂ) : PowerSeries ℂ :=
  compJet (fun r => (tanCoeff x r : ℂ)) d w

/-- Coefficientwise majorization up to degree `d`: `|a_k| ≤ b_k` for `k ≤ d`, where `b_k` is real
(`ComplexOrder`). -/
def JetMajorized (d : ℕ) (a b : PowerSeries ℂ) : Prop :=
  ∀ k ≤ d, (‖PowerSeries.coeff k a‖ : ℂ) ≤ PowerSeries.coeff k b

/-- The power series `∑_{i=1}^N u_i X^i`. -/
def incrSeries (N : ℕ) (u : ℕ → ℂ) : PowerSeries ℂ :=
  ∑ i ∈ Finset.Icc 1 N, PowerSeries.C (u i) * PowerSeries.X ^ i

/-! ### The polynomials `tanPoly r` -/

/-- `tanPoly 0 = X`. -/
@[simp]
theorem tanPoly_zero : tanPoly 0 = X := by
  sorry

/-- The defining recurrence `tanPoly (r + 1) = (tanPoly r)' (1 + X²)`. -/
theorem tanPoly_succ (r : ℕ) : tanPoly (r + 1) = derivative (tanPoly r) * (1 + X ^ 2) := by
  sorry

/-- `tanPoly 1 = 1 + X²` (`tan' = 1 + tan²`). -/
theorem tanPoly_one : tanPoly 1 = 1 + X ^ 2 := by
  sorry

/-- Recurrence for the constant coefficient. -/
theorem coeff_tanPoly_succ_zero (r : ℕ) : (tanPoly (r + 1)).coeff 0 = (tanPoly r).coeff 1 := by
  sorry

/-- Recurrence for the coefficient of `X`. -/
theorem coeff_tanPoly_succ_one (r : ℕ) :
    (tanPoly (r + 1)).coeff 1 = 2 * (tanPoly r).coeff 2 := by
  sorry

/-- Recurrence for the coefficient of `X^{j+2}`. -/
theorem coeff_tanPoly_succ_add_two (r j : ℕ) :
    (tanPoly (r + 1)).coeff (j + 2) =
      (j + 3) * (tanPoly r).coeff (j + 3) + (j + 1) * (tanPoly r).coeff (j + 1) := by
  sorry

/-- `tanPoly r` has degree `≤ r + 1`. -/
theorem coeff_tanPoly_eq_zero_of_lt {r j : ℕ} (h : r + 1 < j) : (tanPoly r).coeff j = 0 := by
  sorry

/-- `tanPoly r` only has monomials of degree `j ≡ r + 1 (mod 2)`. -/
theorem coeff_tanPoly_eq_zero_of_even {r j : ℕ} (h : Even (r + j)) :
    (tanPoly r).coeff j = 0 := by
  sorry

/-- The coefficients of `tanPoly r` of degree `j ≤ r + 1`, `j ≡ r + 1 (mod 2)`, are positive. -/
theorem coeff_tanPoly_pos {r j : ℕ} (hj : j ≤ r + 1) (h : Odd (r + j)) :
    0 < (tanPoly r).coeff j := by
  sorry

/-! ### Polynomials with natural coefficients at real points -/

/-- A polynomial with natural coefficients is nonnegative at `t ≥ 0`. -/
theorem aeval_nonneg_of_nonneg (p : ℕ[X]) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ aeval t p := by
  sorry

/-- A single monomial bounds a polynomial with natural coefficients at `t ≥ 0` from below. -/
theorem coeff_mul_pow_le_aeval (p : ℕ[X]) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    (p.coeff j : ℝ) * t ^ j ≤ aeval t p := by
  sorry

/-- `|p(t)| ≤ p(|t|)` for a polynomial with natural coefficients. -/
theorem abs_aeval_le_aeval_abs (p : ℕ[X]) (t : ℝ) : |aeval t p| ≤ aeval |t| p := by
  sorry

/-- A polynomial with natural coefficients is monotone on `[0, ∞)`. -/
theorem aeval_le_aeval_of_le (p : ℕ[X]) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    aeval s p ≤ aeval t p := by
  sorry

/-! ### The real Taylor coefficients `tanCoeff x r` -/

/-- `t_0(x) = tan x`. -/
theorem tanCoeff_zero_right (x : ℝ) : tanCoeff x 0 = Real.tan x := by
  sorry

/-- `t_1(x) = 1 + tan² x`. -/
theorem tanCoeff_one_right (x : ℝ) : tanCoeff x 1 = 1 + Real.tan x ^ 2 := by
  sorry

/-- `t_1(x) > 0`. -/
theorem tanCoeff_one_pos (x : ℝ) : 0 < tanCoeff x 1 := by
  sorry

/-- `t_r(x) ≥ 0` for `0 ≤ x ≤ π/2`. -/
theorem tanCoeff_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2) (r : ℕ) : 0 ≤ tanCoeff x r := by
  sorry

/-- `t_r(x) > 0` for `0 < x < π/2`. -/
theorem tanCoeff_pos {x : ℝ} (hx0 : 0 < x) (hx : x < π / 2) (r : ℕ) : 0 < tanCoeff x r := by
  sorry

/-- `t_r(0) = 0` for even `r` (`tan` is odd). -/
theorem tanCoeff_zero_even {r : ℕ} (hr : Even r) : tanCoeff 0 r = 0 := by
  sorry

/-- `t_r(0) > 0` for odd `r`. -/
theorem tanCoeff_zero_odd_pos {r : ℕ} (hr : Odd r) : 0 < tanCoeff 0 r := by
  sorry

/-- `|tan x| ≤ tan y` for `|x| ≤ y < π/2`. -/
theorem abs_tan_le_tan {x y : ℝ} (hxy : |x| ≤ y) (hy : y < π / 2) :
    |Real.tan x| ≤ Real.tan y := by
  sorry

/-- `|t_r(x)| ≤ t_r(y)` for `|x| ≤ y < π/2`. -/
theorem abs_tanCoeff_le {x y : ℝ} (hxy : |x| ≤ y) (hy : y < π / 2) (r : ℕ) :
    |tanCoeff x r| ≤ tanCoeff y r := by
  sorry

/-! ### Derivatives of the complex tangent -/

/-- `tan` is analytic where `cos ≠ 0`. -/
theorem analyticAt_tan {z : ℂ} (hz : Complex.cos z ≠ 0) : AnalyticAt ℂ Complex.tan z := by
  sorry

/-- `tan' = 1 + tan²` where `cos ≠ 0`. -/
theorem hasDerivAt_tan_one_add_sq {z : ℂ} (hz : Complex.cos z ≠ 0) :
    HasDerivAt Complex.tan (1 + Complex.tan z ^ 2) z := by
  sorry

/-- `tan^{(r)} = tanPoly r ∘ tan` on the open set `{cos ≠ 0}`. -/
theorem iteratedDeriv_tan_eqOn (r : ℕ) :
    Set.EqOn (iteratedDeriv r Complex.tan) (fun z => aeval (Complex.tan z) (tanPoly r))
      {z | Complex.cos z ≠ 0} := by
  sorry

/-- `tan^{(r)}(z) = tanPoly r (tan z)` where `cos z ≠ 0`. -/
theorem iteratedDeriv_tan {z : ℂ} (hz : Complex.cos z ≠ 0) (r : ℕ) :
    iteratedDeriv r Complex.tan z = aeval (Complex.tan z) (tanPoly r) := by
  sorry

/-- At a real point, `tan^{(r)}(x) / r! = t_r(x)`. -/
theorem iteratedDeriv_tan_ofReal {x : ℝ} (hx : Real.cos x ≠ 0) (r : ℕ) :
    iteratedDeriv r Complex.tan (x : ℂ) / r.factorial = (tanCoeff x r : ℂ) := by
  sorry

/-! ### Jets of `tan ∘ F` -/

/-- **The jet of `tan ∘ F`** when `F 0 = x` is real with `cos x ≠ 0`: it is
`∑_{r ≤ d} t_r(x) (f - x)^r`. -/
theorem hasJet_tan_comp {F : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} {x : ℝ} (hF : HasJet F d f)
    (hx : F 0 = x) (hcos : Real.cos x ≠ 0) :
    HasJet (fun z => Complex.tan (F z)) d
      (fun k => PowerSeries.coeff k (tanJet d x (PowerSeries.mk f - PowerSeries.C (x : ℂ)))) := by
  sorry

/-- The Taylor coefficients of `tan ∘ F` up to degree `d`, for `F` analytic at `0`. -/
theorem taylorCoeff_tan_comp {F : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} {x : ℝ} (hFa : AnalyticAt ℂ F 0)
    (hF : HasJet F d f) (hx : F 0 = x) (hcos : Real.cos x ≠ 0) :
    ∀ k ≤ d, taylorCoeff (fun z => Complex.tan (F z)) k =
      PowerSeries.coeff k (tanJet d x (PowerSeries.mk f - PowerSeries.C (x : ℂ))) := by
  sorry

/-- The constant term of `tanJet d x w` is `tan x` when `w` has no constant term. -/
theorem coeff_zero_tanJet {d : ℕ} {x : ℝ} {w : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0) :
    PowerSeries.coeff 0 (tanJet d x w) = (Real.tan x : ℂ) := by
  sorry

/-! ### Majorization -/

/-- A majorant has nonnegative (real) coefficients up to degree `d`. -/
theorem JetMajorized.nonneg {d : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b) {k : ℕ}
    (hk : k ≤ d) : 0 ≤ PowerSeries.coeff k b := by
  sorry

/-- Real form of majorization: `|a_k| ≤ Re b_k`. -/
theorem JetMajorized.norm_le_re {d : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b) {k : ℕ}
    (hk : k ≤ d) : ‖PowerSeries.coeff k a‖ ≤ (PowerSeries.coeff k b).re := by
  sorry

/-- Majorization up to `d` implies majorization up to every `d' ≤ d`. -/
theorem JetMajorized.mono {d d' : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b)
    (hd : d' ≤ d) : JetMajorized d' a b := by
  sorry

/-- A power series majorizes itself iff its coefficients of degree `≤ d` are `≥ 0`. -/
theorem jetMajorized_self_iff {d : ℕ} {b : PowerSeries ℂ} :
    JetMajorized d b b ↔ ∀ k ≤ d, 0 ≤ PowerSeries.coeff k b := by
  sorry

/-- Constants: `C α` is majorized by `C β` when `|α| ≤ β`. -/
theorem jetMajorized_C {α : ℂ} {β : ℝ} (h : ‖α‖ ≤ β) (d : ℕ) :
    JetMajorized d (PowerSeries.C α) (PowerSeries.C (β : ℂ)) := by
  sorry

/-- Majorization is closed under sums. -/
theorem JetMajorized.add {d : ℕ} {a₁ a₂ b₁ b₂ : PowerSeries ℂ} (h₁ : JetMajorized d a₁ b₁)
    (h₂ : JetMajorized d a₂ b₂) : JetMajorized d (a₁ + a₂) (b₁ + b₂) := by
  sorry

/-- Majorization is closed under finite sums. -/
theorem JetMajorized.sum {ι : Type*} (s : Finset ι) {d : ℕ} {a b : ι → PowerSeries ℂ}
    (h : ∀ i ∈ s, JetMajorized d (a i) (b i)) :
    JetMajorized d (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  sorry

/-- Majorization is closed under Cauchy products. -/
theorem JetMajorized.mul {d : ℕ} {a₁ a₂ b₁ b₂ : PowerSeries ℂ} (h₁ : JetMajorized d a₁ b₁)
    (h₂ : JetMajorized d a₂ b₂) : JetMajorized d (a₁ * a₂) (b₁ * b₂) := by
  sorry

/-- Majorization is closed under powers. -/
theorem JetMajorized.pow {d : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b) (r : ℕ) :
    JetMajorized d (a ^ r) (b ^ r) := by
  sorry

/-- Majorization of finite compositions with majorized coefficients. -/
theorem jetMajorized_compJet {d n : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b)
    {c : ℕ → ℂ} {c' : ℕ → ℝ} (hc : ∀ r ≤ n, ‖c r‖ ≤ c' r) :
    JetMajorized d (compJet c n a) (compJet (fun r => (c' r : ℂ)) n b) := by
  sorry

/-- **Majorization of tangent jets** (core of Lemma 4.6): if `|x| ≤ y < π/2` and `u` is
majorized by `w`, then `tanJet n x u` is majorized by `tanJet n y w`. -/
theorem tanJet_majorized {d n : ℕ} {x y : ℝ} (hxy : |x| ≤ y) (hy : y < π / 2)
    {u w : PowerSeries ℂ} (h : JetMajorized d u w) :
    JetMajorized d (tanJet n x u) (tanJet n y w) := by
  sorry

/-- The linear term bounds a coefficient of a tangent jet with nonnegative data from below:
`t_1(y) w_k ≤ (tanJet d y w)_k` for `1 ≤ k ≤ d`. -/
theorem le_coeff_tanJet {d : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ π / 2) {w : PowerSeries ℂ}
    (hw : ∀ k ≤ d, 0 ≤ PowerSeries.coeff k w) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    (tanCoeff y 1 : ℂ) * PowerSeries.coeff k w ≤ PowerSeries.coeff k (tanJet d y w) := by
  sorry

/-- Powers of an odd jet have the parity of the exponent. -/
theorem coeff_pow_eq_zero_of_parity {d : ℕ} {w : PowerSeries ℂ}
    (hw : ∀ k ≤ d, Even k → PowerSeries.coeff k w = 0) (r : ℕ) :
    ∀ k ≤ d, Odd (k + r) → PowerSeries.coeff k (w ^ r) = 0 := by
  sorry

/-- **Odd jets stay odd under `tan`**: if `w` has no even coefficients up to degree `d`, neither
has `tanJet d 0 w`. -/
theorem tanJet_odd {d : ℕ} {w : PowerSeries ℂ}
    (hw : ∀ k ≤ d, Even k → PowerSeries.coeff k w = 0) :
    ∀ k ≤ d, Even k → PowerSeries.coeff k (tanJet d 0 w) = 0 := by
  sorry

/-! ### Power series without constant term -/

/-- The coefficients of `∑_{i=1}^N u_i X^i`. -/
theorem coeff_incrSeries (N : ℕ) (u : ℕ → ℂ) (k : ℕ) :
    PowerSeries.coeff k (incrSeries N u) = if k ∈ Finset.Icc 1 N then u k else 0 := by
  sorry

/-- `∑_{i=1}^N u_i X^i` has no constant term. -/
theorem coeff_zero_incrSeries (N : ℕ) (u : ℕ → ℂ) :
    PowerSeries.coeff 0 (incrSeries N u) = 0 := by
  sorry

/-- `w^r` has no coefficients below degree `r` when `w` has no constant term. -/
theorem coeff_pow_eq_zero_of_lt {w : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0) {k r : ℕ}
    (hkr : k < r) : PowerSeries.coeff k (w ^ r) = 0 := by
  sorry

/-- The leading coefficient of `w^k` is `w_1^k` when `w` has no constant term. -/
theorem coeff_pow_self {w : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0) (k : ℕ) :
    PowerSeries.coeff k (w ^ k) = PowerSeries.coeff 1 w ^ k := by
  sorry

/-- For `r ≥ 2`, the coefficient of degree `k` of `w^r` only depends on the coefficients of `w`
of degree `< k` (when `w` has no constant term). -/
theorem coeff_pow_eq_of_coeff_eq {w w' : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0)
    (hw' : PowerSeries.coeff 0 w' = 0) {k : ℕ}
    (hk : ∀ j < k, PowerSeries.coeff j w = PowerSeries.coeff j w') {r : ℕ} (hr : 2 ≤ r) :
    PowerSeries.coeff k (w ^ r) = PowerSeries.coeff k (w' ^ r) := by
  sorry

/-- Splitting off the constant and linear terms of a finite composition (`k ≥ 1`). -/
theorem coeff_compJet_eq {c : ℕ → ℂ} {N : ℕ} {w : PowerSeries ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hN : 1 ≤ N) :
    PowerSeries.coeff k (compJet c N w) = c 1 * PowerSeries.coeff k w +
      ∑ r ∈ Finset.Ico 2 (N + 1), c r * PowerSeries.coeff k (w ^ r) := by
  sorry

/-- The coefficient of degree `1` of a finite composition. -/
theorem coeff_one_compJet {c : ℕ → ℂ} {N : ℕ} {w : PowerSeries ℂ}
    (hw : PowerSeries.coeff 0 w = 0) (hN : 1 ≤ N) :
    PowerSeries.coeff 1 (compJet c N w) = c 1 * PowerSeries.coeff 1 w := by
  sorry

/-- Rescaling `X ↦ aX` commutes with finite compositions. -/
theorem rescale_compJet (a : ℂ) (c : ℕ → ℂ) (N : ℕ) (w : PowerSeries ℂ) :
    PowerSeries.rescale a (compJet c N w) = compJet c N (PowerSeries.rescale a w) := by
  sorry

/-- Rescaling `X ↦ aX` multiplies `u_i` by `a^i`. -/
theorem rescale_incrSeries (a : ℂ) (N : ℕ) (u : ℕ → ℂ) :
    PowerSeries.rescale a (incrSeries N u) = incrSeries N (fun i => a ^ i * u i) := by
  sorry

/-! ### Lemma 7.4 -/

/-- Equality in the triangle inequality against a positive real. -/
theorem eq_norm_of_norm_add_ofReal {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : ‖a + ρ‖ = ‖a‖ + ρ) :
    a = ‖a‖ := by
  sorry

/-- The Taylor coefficients of `tan(x + ∑_{i=1}^N u_i z^i)` up to degree `N`. -/
theorem taylorCoeff_tan_incr {N : ℕ} {x : ℝ} (hx : Real.cos x ≠ 0) (u : ℕ → ℂ) {k : ℕ}
    (hk : k ≤ N) :
    taylorCoeff (fun z => Complex.tan (x + ∑ i ∈ Finset.Icc 1 N, u i * z ^ i)) k =
      PowerSeries.coeff k (tanJet N x (incrSeries N u)) := by
  sorry

/-- Phase rigidity after rotation (`u_1 = v_1`): induction on `k`. -/
theorem phase_rigidity_aux {N : ℕ} {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ c r) (hc1 : 0 < c 1) {u : ℕ → ℂ}
    {v : ℕ → ℝ} (huv : ∀ k ∈ Finset.Icc 1 N, ‖u k‖ ≤ v k) (hv1 : 0 < v 1) (hu1 : u 1 = v 1)
    (hcv : ∀ k ∈ Finset.Icc 2 N, 0 < v k → 0 < c k)
    (heq : ∀ k ∈ Finset.Icc 1 N,
      (‖PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N u))‖ : ℂ) =
        PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => (v i : ℂ)))) :
    ∀ k ∈ Finset.Icc 1 N, u k = v k := by
  sorry

/-- **Phase rigidity for finite compositions** with nonnegative coefficients `c_r`, `c_1 > 0`. -/
theorem phase_rigidity_series {N : ℕ} {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ c r) (hc1 : 0 < c 1)
    {u : ℕ → ℂ} {v : ℕ → ℝ} (huv : ∀ k ∈ Finset.Icc 1 N, ‖u k‖ ≤ v k) (hv1 : 0 < v 1)
    (hcv : ∀ k ∈ Finset.Icc 2 N, 0 < v k → 0 < c k)
    (heq : ∀ k ∈ Finset.Icc 1 N,
      (‖PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N u))‖ : ℂ) =
        PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => (v i : ℂ)))) :
    ∃ θ : ℝ, ∀ k ∈ Finset.Icc 1 N, u k = v k * exp (↑k * ↑θ * I) := by
  sorry

/-- **Lemma 7.4** (phase rigidity, p. 16), with `0 ≤ x < π/2` (the paper assumes `x < π/4`):
if `|u_k| ≤ v_k`, `v_1 > 0`, `v_k = 0` for even `k` when `x = 0`, and the Taylor coefficients of
`tan(x + ∑ u_k z^k)` and `tan(x + ∑ v_k z^k)` satisfy `|η_k| = α_k` for `1 ≤ k ≤ N`, then
`u_k = v_k e^{ikθ}` for some `θ ∈ ℝ`. -/
theorem lemma7_4 {N : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x < π / 2) {u : ℕ → ℂ} {v : ℕ → ℝ}
    (huv : ∀ k ∈ Finset.Icc 1 N, ‖u k‖ ≤ v k) (hv1 : 0 < v 1)
    (hpar : x = 0 → ∀ k ∈ Finset.Icc 1 N, Even k → v k = 0)
    (heq : ∀ k ∈ Finset.Icc 1 N,
      (‖taylorCoeff (fun z => Complex.tan (x + ∑ i ∈ Finset.Icc 1 N, u i * z ^ i)) k‖ : ℂ) =
        taylorCoeff (fun z => Complex.tan (x + ∑ i ∈ Finset.Icc 1 N, (v i : ℂ) * z ^ i)) k) :
    ∃ θ : ℝ, ∀ k ∈ Finset.Icc 1 N, u k = v k * exp (↑k * ↑θ * I) := by sorry

end WL1

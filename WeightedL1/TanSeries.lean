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
Lemma 2.6) and Lemma 3.4 (blueprint M06).

* `tanPoly r` is the polynomial with `tan^{(r)} = tanPoly r ∘ tan` (`iteratedDeriv_tan`); it has
  natural coefficients, only in degrees `j ≡ r + 1 (mod 2)`, `j ≤ r + 1`, all positive there.
* `tanCoeff x r = tan^{(r)}(x) / r!` for real `x`; `tanJet d x w = ∑_{r ≤ d} tanCoeff x r · w^r`
  is the jet of `tan ∘ F` when `F` has the jet `x + w` (`hasJet_tan_comp`).
* `JetMajorized d a b`: `|a_k| ≤ b_k` for `k ≤ d` (`b_k` real); closed under sums, products and
  `tanJet` (`tanJet_majorized`).
* `lemma3_4`: phase rigidity, via the algebraic `phase_rigidity_series`.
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
  rfl

/-- The defining recurrence `tanPoly (r + 1) = (tanPoly r)' (1 + X²)`. -/
theorem tanPoly_succ (r : ℕ) : tanPoly (r + 1) = derivative (tanPoly r) * (1 + X ^ 2) := by
  rfl

/-- `tanPoly 1 = 1 + X²` (`tan' = 1 + tan²`). -/
theorem tanPoly_one : tanPoly 1 = 1 + X ^ 2 := by
  rw [tanPoly_succ, tanPoly_zero, derivative_X, one_mul]

/-- Recurrence for the constant coefficient. -/
theorem coeff_tanPoly_succ_zero (r : ℕ) : (tanPoly (r + 1)).coeff 0 = (tanPoly r).coeff 1 := by
  rw [tanPoly_succ, mul_add, mul_one, coeff_add, Polynomial.coeff_mul_X_pow', coeff_derivative]
  simp

/-- Recurrence for the coefficient of `X`. -/
theorem coeff_tanPoly_succ_one (r : ℕ) :
    (tanPoly (r + 1)).coeff 1 = 2 * (tanPoly r).coeff 2 := by
  rw [tanPoly_succ, mul_add, mul_one, coeff_add, Polynomial.coeff_mul_X_pow', coeff_derivative]
  simp
  ring

/-- Recurrence for the coefficient of `X^{j+2}`. -/
theorem coeff_tanPoly_succ_add_two (r j : ℕ) :
    (tanPoly (r + 1)).coeff (j + 2) =
      (j + 3) * (tanPoly r).coeff (j + 3) + (j + 1) * (tanPoly r).coeff (j + 1) := by
  rw [tanPoly_succ, mul_add, mul_one, coeff_add, coeff_derivative,
    Polynomial.coeff_mul_X_pow, coeff_derivative]
  push_cast
  ring

/-- `tanPoly r` has degree `≤ r + 1`. -/
theorem coeff_tanPoly_eq_zero_of_lt {r j : ℕ} (h : r + 1 < j) : (tanPoly r).coeff j = 0 := by
  induction r generalizing j with
  | zero => rw [tanPoly_zero, Polynomial.coeff_X, ite_eq_right (by omega)]
  | succ r ih =>
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    rw [coeff_tanPoly_succ_add_two, ih (by omega), ih (by omega)]
    simp

/-- `tanPoly r` only has monomials of degree `j ≡ r + 1 (mod 2)`. -/
theorem coeff_tanPoly_eq_zero_of_even {r j : ℕ} (h : Even (r + j)) :
    (tanPoly r).coeff j = 0 := by
  induction r generalizing j with
  | zero =>
    have : j ≠ 1 := by rw [Nat.even_iff] at h; omega
    rw [tanPoly_zero, Polynomial.coeff_X, ite_eq_right (by omega)]
  | succ r ih =>
    rcases j with _ | _ | i
    · rw [coeff_tanPoly_succ_zero, ih (by rw [Nat.even_iff] at h ⊢; omega)]
    · rw [coeff_tanPoly_succ_one, ih (by rw [Nat.even_iff] at h ⊢; omega)]
    · rw [coeff_tanPoly_succ_add_two, ih (by rw [Nat.even_iff] at h ⊢; omega),
        ih (by rw [Nat.even_iff] at h ⊢; omega)]
      simp

/-- The coefficients of `tanPoly r` of degree `j ≤ r + 1`, `j ≡ r + 1 (mod 2)`, are positive. -/
theorem coeff_tanPoly_pos {r j : ℕ} (hj : j ≤ r + 1) (h : Odd (r + j)) :
    0 < (tanPoly r).coeff j := by
  induction r generalizing j with
  | zero =>
    obtain rfl : j = 1 := by rw [Nat.odd_iff] at h; omega
    rw [tanPoly_zero, Polynomial.coeff_X, ite_eq_left rfl]
    exact one_pos
  | succ r ih =>
    rcases j with _ | _ | i
    · rw [coeff_tanPoly_succ_zero]
      exact ih (by omega) (by rw [Nat.odd_iff] at h ⊢; omega)
    · rw [coeff_tanPoly_succ_one]
      have hr : 2 ≤ r + 1 := by rw [Nat.odd_iff] at h; omega
      exact Nat.mul_pos two_pos (ih hr (by rw [Nat.odd_iff] at h ⊢; omega))
    · rw [coeff_tanPoly_succ_add_two]
      have := ih (j := i + 1) (by omega) (by rw [Nat.odd_iff] at h ⊢; omega)
      exact Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos i) this)

/-! ### Polynomials with natural coefficients at real points -/

/-- A polynomial with natural coefficients is nonnegative at `t ≥ 0`. -/
theorem aeval_nonneg_of_nonneg (p : ℕ[X]) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ aeval t p := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => by
    rw [nsmul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _)

/-- A single monomial bounds a polynomial with natural coefficients at `t ≥ 0` from below. -/
theorem coeff_mul_pow_le_aeval (p : ℕ[X]) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    (p.coeff j : ℝ) * t ^ j ≤ aeval t p := by
  by_cases h : j ≤ p.natDegree
  · rw [Polynomial.aeval_eq_sum_range]
    have := Finset.single_le_sum (f := fun i => p.coeff i • t ^ i)
      (fun i _ => by
        rw [nsmul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _))
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))
    simpa [nsmul_eq_mul] using this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp h)]
    simpa using aeval_nonneg_of_nonneg p ht

/-- `|p(t)| ≤ p(|t|)` for a polynomial with natural coefficients. -/
theorem abs_aeval_le_aeval_abs (p : ℕ[X]) (t : ℝ) : |aeval t p| ≤ aeval |t| p := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  rw [nsmul_eq_mul, nsmul_eq_mul, abs_mul, Nat.abs_cast, abs_pow]

/-- A polynomial with natural coefficients is monotone on `[0, ∞)`. -/
theorem aeval_le_aeval_of_le (p : ℕ[X]) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    aeval s p ≤ aeval t p := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => by
    rw [nsmul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst i) (Nat.cast_nonneg _)

/-! ### The real Taylor coefficients `tanCoeff x r` -/

/-- `t_0(x) = tan x`. -/
theorem tanCoeff_zero_right (x : ℝ) : tanCoeff x 0 = Real.tan x := by
  simp [tanCoeff]

/-- `t_1(x) = 1 + tan² x`. -/
theorem tanCoeff_one_right (x : ℝ) : tanCoeff x 1 = 1 + Real.tan x ^ 2 := by
  simp [tanCoeff, tanPoly_one]

/-- `t_1(x) > 0`. -/
theorem tanCoeff_one_pos (x : ℝ) : 0 < tanCoeff x 1 := by
  rw [tanCoeff_one_right]; positivity

/-- `t_r(x) ≥ 0` for `0 ≤ x ≤ π/2`. -/
theorem tanCoeff_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2) (r : ℕ) : 0 ≤ tanCoeff x r := by
  exact div_nonneg (aeval_nonneg_of_nonneg _
    (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx0 hx)) (Nat.cast_nonneg _)

/-- `t_r(x) > 0` for `0 < x < π/2`. -/
theorem tanCoeff_pos {x : ℝ} (hx0 : 0 < x) (hx : x < π / 2) (r : ℕ) : 0 < tanCoeff x r := by
  have ht : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx0 hx
  have h1 := coeff_mul_pow_le_aeval (tanPoly r) ht.le (r + 1)
  have h2 : (0 : ℝ) < ((tanPoly r).coeff (r + 1) : ℝ) * Real.tan x ^ (r + 1) :=
    mul_pos (Nat.cast_pos.mpr (coeff_tanPoly_pos le_rfl ⟨r, by ring⟩)) (pow_pos ht _)
  exact div_pos (h2.trans_le h1) (Nat.cast_pos.mpr (Nat.factorial_pos r))

/-- `t_r(0) = 0` for even `r` (`tan` is odd). -/
theorem tanCoeff_zero_even {r : ℕ} (hr : Even r) : tanCoeff 0 r = 0 := by
  have : aeval (Real.tan 0) (tanPoly r) = ((tanPoly r).coeff 0 : ℝ) := by
    rw [Real.tan_zero, ← Polynomial.coeff_zero_eq_aeval_zero']
    simp
  rw [tanCoeff, this, coeff_tanPoly_eq_zero_of_even (by simpa using hr)]
  simp

/-- `t_r(0) > 0` for odd `r`. -/
theorem tanCoeff_zero_odd_pos {r : ℕ} (hr : Odd r) : 0 < tanCoeff 0 r := by
  have : aeval (Real.tan 0) (tanPoly r) = ((tanPoly r).coeff 0 : ℝ) := by
    rw [Real.tan_zero, ← Polynomial.coeff_zero_eq_aeval_zero']
    simp
  rw [tanCoeff, this]
  exact div_pos (Nat.cast_pos.mpr (coeff_tanPoly_pos (Nat.zero_le _) (by simpa using hr)))
    (Nat.cast_pos.mpr (Nat.factorial_pos r))

/-- `|tan x| ≤ tan y` for `|x| ≤ y < π/2`. -/
theorem abs_tan_le_tan {x y : ℝ} (hxy : |x| ≤ y) (hy : y < π / 2) :
    |Real.tan x| ≤ Real.tan y := by
  have hy0 : 0 ≤ y := (abs_nonneg x).trans hxy
  have hpi := Real.pi_pos
  have habs : |Real.tan x| = Real.tan |x| := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
      exact abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h
        (by rw [abs_of_nonneg h] at hxy; linarith))
    · rw [abs_of_neg h, Real.tan_neg]
      refine abs_of_nonpos ?_
      rw [← neg_nonneg, ← Real.tan_neg]
      exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith)
        (by rw [abs_of_neg h] at hxy; linarith)
  rw [habs]
  exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith [abs_nonneg x], by linarith⟩
    ⟨by linarith, hy⟩ hxy

/-- `|t_r(x)| ≤ t_r(y)` for `|x| ≤ y < π/2`. -/
theorem abs_tanCoeff_le {x y : ℝ} (hxy : |x| ≤ y) (hy : y < π / 2) (r : ℕ) :
    |tanCoeff x r| ≤ tanCoeff y r := by
  unfold tanCoeff
  rw [abs_div, Nat.abs_cast]
  gcongr
  exact (abs_aeval_le_aeval_abs _ _).trans (aeval_le_aeval_of_le _ (abs_nonneg _)
    (abs_tan_le_tan hxy hy))

/-! ### Derivatives of the complex tangent -/

/-- `tan` is analytic where `cos ≠ 0`. -/
theorem analyticAt_tan {z : ℂ} (hz : Complex.cos z ≠ 0) : AnalyticAt ℂ Complex.tan z := by
  have e : Complex.tan = fun z => Complex.sin z / Complex.cos z :=
    funext Complex.tan_eq_sin_div_cos
  rw [e]
  exact Complex.analyticAt_sin.fun_div Complex.analyticAt_cos hz

/-- `tan' = 1 + tan²` where `cos ≠ 0`. -/
theorem hasDerivAt_tan_one_add_sq {z : ℂ} (hz : Complex.cos z ≠ 0) :
    HasDerivAt Complex.tan (1 + Complex.tan z ^ 2) z := by
  refine (Complex.hasDerivAt_tan hz).congr_deriv ?_
  rw [Complex.tan_eq_sin_div_cos]
  field_simp
  linear_combination (-1 : ℂ) * Complex.sin_sq_add_cos_sq z

/-- `tan^{(r)} = tanPoly r ∘ tan` on the open set `{cos ≠ 0}`. -/
theorem iteratedDeriv_tan_eqOn (r : ℕ) :
    Set.EqOn (iteratedDeriv r Complex.tan) (fun z => aeval (Complex.tan z) (tanPoly r))
      {z | Complex.cos z ≠ 0} := by
  have hU : IsOpen {z : ℂ | Complex.cos z ≠ 0} :=
    isOpen_ne_fun Complex.continuous_cos continuous_const
  induction r with
  | zero => intro z _; simp [tanPoly_zero]
  | succ r ih =>
    intro z hz
    rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (hU.mem_nhds hz)).deriv_eq]
    have := ((tanPoly r).hasDerivAt_aeval (Complex.tan z)).comp z (hasDerivAt_tan_one_add_sq hz)
    rw [show (fun z => aeval (Complex.tan z) (tanPoly r)) =
      (fun x => aeval x (tanPoly r)) ∘ Complex.tan from rfl, this.deriv, tanPoly_succ]
    simp [map_mul, map_add, map_pow]

/-- `tan^{(r)}(z) = tanPoly r (tan z)` where `cos z ≠ 0`. -/
theorem iteratedDeriv_tan {z : ℂ} (hz : Complex.cos z ≠ 0) (r : ℕ) :
    iteratedDeriv r Complex.tan z = aeval (Complex.tan z) (tanPoly r) := by
  exact iteratedDeriv_tan_eqOn r hz

/-- At a real point, `tan^{(r)}(x) / r! = t_r(x)`. -/
theorem iteratedDeriv_tan_ofReal {x : ℝ} (hx : Real.cos x ≠ 0) (r : ℕ) :
    iteratedDeriv r Complex.tan (x : ℂ) / r.factorial = (tanCoeff x r : ℂ) := by
  have hc : Complex.cos ↑x ≠ 0 := by
    rw [← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hx
  rw [iteratedDeriv_tan hc, ← Complex.ofReal_tan,
    show ((Real.tan x : ℝ) : ℂ) = algebraMap ℝ ℂ (Real.tan x) from rfl,
    Polynomial.aeval_algebraMap_apply ℂ (Real.tan x) (tanPoly r), Complex.coe_algebraMap,
    tanCoeff, Complex.ofReal_div, Complex.ofReal_natCast]

/-! ### Jets of `tan ∘ F` -/

/-- **The jet of `tan ∘ F`** when `F 0 = x` is real with `cos x ≠ 0`: it is
`∑_{r ≤ d} t_r(x) (f - x)^r`. -/
theorem hasJet_tan_comp {F : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} {x : ℝ} (hF : HasJet F d f)
    (hx : F 0 = x) (hcos : Real.cos x ≠ 0) :
    HasJet (fun z => Complex.tan (F z)) d
      (fun k => PowerSeries.coeff k (tanJet d x (PowerSeries.mk f - PowerSeries.C (x : ℂ)))) := by
  have hcos' : Complex.cos (F 0) ≠ 0 := by
    rw [hx, ← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hcos
  have h := hF.comp (analyticAt_tan hcos')
  rw [hx] at h
  have e : (fun r => iteratedDeriv r Complex.tan (x : ℂ) / r.factorial) =
      fun r => (tanCoeff x r : ℂ) := funext fun r => iteratedDeriv_tan_ofReal hcos r
  rw [e] at h
  exact h

/-- The Taylor coefficients of `tan ∘ F` up to degree `d`, for `F` analytic at `0`. -/
theorem taylorCoeff_tan_comp {F : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} {x : ℝ} (hFa : AnalyticAt ℂ F 0)
    (hF : HasJet F d f) (hx : F 0 = x) (hcos : Real.cos x ≠ 0) :
    ∀ k ≤ d, taylorCoeff (fun z => Complex.tan (F z)) k =
      PowerSeries.coeff k (tanJet d x (PowerSeries.mk f - PowerSeries.C (x : ℂ))) := by
  have hcos' : Complex.cos (F 0) ≠ 0 := by
    rw [hx, ← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hcos
  have hA : AnalyticAt ℂ (fun z => Complex.tan (F z)) 0 := (analyticAt_tan hcos').comp hFa
  exact (hasJet_iff_taylorCoeff hA).mp (hasJet_tan_comp hF hx hcos)

/-- The constant term of `tanJet d x w` is `tan x` when `w` has no constant term. -/
theorem coeff_zero_tanJet {d : ℕ} {x : ℝ} {w : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0) :
    PowerSeries.coeff 0 (tanJet d x w) = (Real.tan x : ℂ) := by
  unfold tanJet compJet
  rw [map_sum, Finset.sum_range_succ']
  have : ∀ r ∈ Finset.range d, PowerSeries.coeff 0
      (PowerSeries.C (tanCoeff x (r + 1) : ℂ) * w ^ (r + 1)) = 0 := by
    intro r _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw]
    simp
  rw [Finset.sum_eq_zero this]
  simp [tanCoeff_zero_right]

/-! ### Majorization -/

/-- A majorant has nonnegative (real) coefficients up to degree `d`. -/
theorem JetMajorized.nonneg {d : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b) {k : ℕ}
    (hk : k ≤ d) : 0 ≤ PowerSeries.coeff k b := by
  exact (Complex.zero_le_real.mpr (norm_nonneg _)).trans (h k hk)

/-- Real form of majorization: `|a_k| ≤ Re b_k`. -/
theorem JetMajorized.norm_le_re {d : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b) {k : ℕ}
    (hk : k ≤ d) : ‖PowerSeries.coeff k a‖ ≤ (PowerSeries.coeff k b).re := by
  simpa using (Complex.le_def.mp (h k hk)).1

/-- Majorization up to `d` implies majorization up to every `d' ≤ d`. -/
theorem JetMajorized.mono {d d' : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b)
    (hd : d' ≤ d) : JetMajorized d' a b := by
  exact fun k hk => h k (hk.trans hd)

/-- A power series majorizes itself iff its coefficients of degree `≤ d` are `≥ 0`. -/
theorem jetMajorized_self_iff {d : ℕ} {b : PowerSeries ℂ} :
    JetMajorized d b b ↔ ∀ k ≤ d, 0 ≤ PowerSeries.coeff k b := by
  refine ⟨fun h k hk => h.nonneg hk, fun h k hk => ?_⟩
  have h0 := h k hk
  rw [← Complex.re_eq_norm.mpr h0]
  exact le_of_eq (Complex.eq_re_of_ofReal_le h0).symm

/-- Constants: `C α` is majorized by `C β` when `|α| ≤ β`. -/
theorem jetMajorized_C {α : ℂ} {β : ℝ} (h : ‖α‖ ≤ β) (d : ℕ) :
    JetMajorized d (PowerSeries.C α) (PowerSeries.C (β : ℂ)) := by
  intro k _
  rw [PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs
  · exact Complex.real_le_real.mpr h
  · simp

/-- Majorization is closed under sums. -/
theorem JetMajorized.add {d : ℕ} {a₁ a₂ b₁ b₂ : PowerSeries ℂ} (h₁ : JetMajorized d a₁ b₁)
    (h₂ : JetMajorized d a₂ b₂) : JetMajorized d (a₁ + a₂) (b₁ + b₂) := by
  intro k hk
  rw [map_add, map_add]
  refine le_trans ?_ (add_le_add (h₁ k hk) (h₂ k hk))
  rw [← Complex.ofReal_add]
  exact Complex.real_le_real.mpr (norm_add_le _ _)

/-- Majorization is closed under finite sums. -/
theorem JetMajorized.sum {ι : Type*} (s : Finset ι) {d : ℕ} {a b : ι → PowerSeries ℂ}
    (h : ∀ i ∈ s, JetMajorized d (a i) (b i)) :
    JetMajorized d (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k _
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Majorization is closed under Cauchy products. -/
theorem JetMajorized.mul {d : ℕ} {a₁ a₂ b₁ b₂ : PowerSeries ℂ} (h₁ : JetMajorized d a₁ b₁)
    (h₂ : JetMajorized d a₂ b₂) : JetMajorized d (a₁ * a₂) (b₁ * b₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  calc (‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff p.1 a₁ * PowerSeries.coeff p.2 a₂‖ : ℂ)
      ≤ ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ‖PowerSeries.coeff p.1 a₁‖ * ‖PowerSeries.coeff p.2 a₂‖ : ℝ) : ℂ) := by
        rw [Complex.real_le_real]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (‖PowerSeries.coeff p.1 a₁‖ : ℂ) * ‖PowerSeries.coeff p.2 a₂‖ := by push_cast; rfl
    _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff p.1 b₁ * PowerSeries.coeff p.2 b₂ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        exact mul_le_mul (h₁ _ (by omega)) (h₂ _ (by omega))
          (Complex.zero_le_real.mpr (norm_nonneg _)) (h₁.nonneg (by omega))

/-- Majorization is closed under powers. -/
theorem JetMajorized.pow {d : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b) (r : ℕ) :
    JetMajorized d (a ^ r) (b ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one PowerSeries.C]
    exact jetMajorized_C (by simp) d
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

/-- Majorization of finite compositions with majorized coefficients. -/
theorem jetMajorized_compJet {d n : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b)
    {c : ℕ → ℂ} {c' : ℕ → ℝ} (hc : ∀ r ≤ n, ‖c r‖ ≤ c' r) :
    JetMajorized d (compJet c n a) (compJet (fun r => (c' r : ℂ)) n b) := by
  unfold compJet
  refine JetMajorized.sum _ fun r hr => ?_
  exact (jetMajorized_C (hc r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) d).mul (h.pow r)

/-- **Majorization of tangent jets** (core of Lemma 2.6): if `|x| ≤ y < π/2` and `u` is
majorized by `w`, then `tanJet n x u` is majorized by `tanJet n y w`. -/
theorem tanJet_majorized {d n : ℕ} {x y : ℝ} (hxy : |x| ≤ y) (hy : y < π / 2)
    {u w : PowerSeries ℂ} (h : JetMajorized d u w) :
    JetMajorized d (tanJet n x u) (tanJet n y w) := by
  refine jetMajorized_compJet h (c' := fun r => tanCoeff y r) fun r _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_tanCoeff_le hxy hy r

/-- The linear term bounds a coefficient of a tangent jet with nonnegative data from below:
`t_1(y) w_k ≤ (tanJet d y w)_k` for `1 ≤ k ≤ d`. -/
theorem le_coeff_tanJet {d : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ π / 2) {w : PowerSeries ℂ}
    (hw : ∀ k ≤ d, 0 ≤ PowerSeries.coeff k w) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    (tanCoeff y 1 : ℂ) * PowerSeries.coeff k w ≤ PowerSeries.coeff k (tanJet d y w) := by
  unfold tanJet compJet
  rw [map_sum]
  simp_rw [PowerSeries.coeff_C_mul]
  have hnn : ∀ r, 0 ≤ (tanCoeff y r : ℂ) * PowerSeries.coeff k (w ^ r) := fun r =>
    mul_nonneg (Complex.zero_le_real.mpr (tanCoeff_nonneg hy0 hy r))
      (((jetMajorized_self_iff.mpr hw).pow r).nonneg hkd)
  have := Finset.single_le_sum (f := fun r => (tanCoeff y r : ℂ) * PowerSeries.coeff k (w ^ r))
    (fun r _ => hnn r) (Finset.mem_range.mpr (by omega : 1 < d + 1))
  simpa using this

/-- Powers of an odd jet have the parity of the exponent. -/
theorem coeff_pow_eq_zero_of_parity {d : ℕ} {w : PowerSeries ℂ}
    (hw : ∀ k ≤ d, Even k → PowerSeries.coeff k w = 0) (r : ℕ) :
    ∀ k ≤ d, Odd (k + r) → PowerSeries.coeff k (w ^ r) = 0 := by
  induction r with
  | zero =>
    intro k _ hk
    rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by rw [Nat.odd_iff] at hk; omega)]
  | succ r ih =>
    intro k hkd hk
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rcases Nat.even_or_odd (p.1 + r) with he | ho
    · have h2 : Even p.2 := by
        rw [Nat.even_iff] at he ⊢; rw [Nat.odd_iff] at hk; omega
      rw [hw p.2 (by omega) h2, mul_zero]
    · rw [ih p.1 (by omega) ho, zero_mul]

/-- **Odd jets stay odd under `tan`**: if `w` has no even coefficients up to degree `d`, neither
has `tanJet d 0 w`. -/
theorem tanJet_odd {d : ℕ} {w : PowerSeries ℂ}
    (hw : ∀ k ≤ d, Even k → PowerSeries.coeff k w = 0) :
    ∀ k ≤ d, Even k → PowerSeries.coeff k (tanJet d 0 w) = 0 := by
  intro k hk hke
  unfold tanJet compJet
  rw [map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [PowerSeries.coeff_C_mul]
  rcases Nat.even_or_odd r with he | ho
  · beta_reduce
    rw [tanCoeff_zero_even he]; simp
  · have : Odd (k + r) := hke.add_odd ho
    rw [coeff_pow_eq_zero_of_parity hw r k hk this, mul_zero]

/-! ### Power series without constant term -/

/-- The coefficients of `∑_{i=1}^N u_i X^i`. -/
theorem coeff_incrSeries (N : ℕ) (u : ℕ → ℂ) (k : ℕ) :
    PowerSeries.coeff k (incrSeries N u) = if k ∈ Finset.Icc 1 N then u k else 0 := by
  unfold incrSeries
  rw [map_sum]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

/-- `∑_{i=1}^N u_i X^i` has no constant term. -/
theorem coeff_zero_incrSeries (N : ℕ) (u : ℕ → ℂ) :
    PowerSeries.coeff 0 (incrSeries N u) = 0 := by
  rw [coeff_incrSeries, ite_eq_right (by simp)]

/-- `w^r` has no coefficients below degree `r` when `w` has no constant term. -/
theorem coeff_pow_eq_zero_of_lt {w : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0) {k r : ℕ}
    (hkr : k < r) : PowerSeries.coeff k (w ^ r) = 0 := by
  obtain ⟨v, rfl⟩ := PowerSeries.X_dvd_iff.mpr
    (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] : PowerSeries.constantCoeff w = 0)
  rw [mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- The leading coefficient of `w^k` is `w_1^k` when `w` has no constant term. -/
theorem coeff_pow_self {w : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0) (k : ℕ) :
    PowerSeries.coeff k (w ^ k) = PowerSeries.coeff 1 w ^ k := by
  obtain ⟨v, rfl⟩ := PowerSeries.X_dvd_iff.mpr
    (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] : PowerSeries.constantCoeff w = 0)
  rw [mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- For `r ≥ 2`, the coefficient of degree `k` of `w^r` only depends on the coefficients of `w`
of degree `< k` (when `w` has no constant term). -/
theorem coeff_pow_eq_of_coeff_eq {w w' : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0)
    (hw' : PowerSeries.coeff 0 w' = 0) {k : ℕ}
    (hk : ∀ j < k, PowerSeries.coeff j w = PowerSeries.coeff j w') {r : ℕ} (hr : 2 ≤ r) :
    PowerSeries.coeff k (w ^ r) = PowerSeries.coeff k (w' ^ r) := by
  have hXk : (PowerSeries.X : PowerSeries ℂ) ^ k ∣ w - w' := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, hk j hj, sub_self]
  have hX : (PowerSeries.X : PowerSeries ℂ) ∣ w :=
    PowerSeries.X_dvd_iff.mpr (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply])
  have hX' : (PowerSeries.X : PowerSeries ℂ) ∣ w' :=
    PowerSeries.X_dvd_iff.mpr (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply])
  have key : ∀ r, 2 ≤ r → (PowerSeries.X : PowerSeries ℂ) ^ (k + 1) ∣ w ^ r - w' ^ r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      have : w ^ 2 - w' ^ 2 = (w + w') * (w - w') := by ring
      rw [this, pow_succ']
      exact mul_dvd_mul (dvd_add hX hX') hXk
    | succ r hr ih =>
      have : w ^ (r + 1) - w' ^ (r + 1) = w * (w ^ r - w' ^ r) + (w - w') * w' ^ r := by ring
      rw [this]
      refine dvd_add ?_ ?_
      · rw [pow_succ']
        exact mul_dvd_mul hX ((pow_dvd_pow _ (Nat.le_succ k)).trans ih)
      · rw [pow_succ]
        exact mul_dvd_mul hXk (dvd_pow hX' (by omega))
  have := (PowerSeries.X_pow_dvd_iff.mp (key r hr)) k (Nat.lt_succ_self k)
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- Splitting off the constant and linear terms of a finite composition (`k ≥ 1`). -/
theorem coeff_compJet_eq {c : ℕ → ℂ} {N : ℕ} {w : PowerSeries ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hN : 1 ≤ N) :
    PowerSeries.coeff k (compJet c N w) = c 1 * PowerSeries.coeff k w +
      ∑ r ∈ Finset.Ico 2 (N + 1), c r * PowerSeries.coeff k (w ^ r) := by
  unfold compJet
  rw [map_sum, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N + 1)]
  simp [PowerSeries.coeff_C, show k ≠ 0 by omega]

/-- The coefficient of degree `1` of a finite composition. -/
theorem coeff_one_compJet {c : ℕ → ℂ} {N : ℕ} {w : PowerSeries ℂ}
    (hw : PowerSeries.coeff 0 w = 0) (hN : 1 ≤ N) :
    PowerSeries.coeff 1 (compJet c N w) = c 1 * PowerSeries.coeff 1 w := by
  rw [coeff_compJet_eq le_rfl hN, Finset.sum_eq_zero, add_zero]
  intro r hr
  rw [coeff_pow_eq_zero_of_lt hw (by have := (Finset.mem_Ico.mp hr).1; omega), mul_zero]

/-- Rescaling `X ↦ aX` commutes with finite compositions. -/
theorem rescale_compJet (a : ℂ) (c : ℕ → ℂ) (N : ℕ) (w : PowerSeries ℂ) :
    PowerSeries.rescale a (compJet c N w) = compJet c N (PowerSeries.rescale a w) := by
  unfold compJet
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow]
  congr 1
  ext k
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs <;> simp_all

/-- Rescaling `X ↦ aX` multiplies `u_i` by `a^i`. -/
theorem rescale_incrSeries (a : ℂ) (N : ℕ) (u : ℕ → ℂ) :
    PowerSeries.rescale a (incrSeries N u) = incrSeries N (fun i => a ^ i * u i) := by
  ext k
  rw [PowerSeries.coeff_rescale, coeff_incrSeries, coeff_incrSeries]
  split_ifs <;> simp

/-! ### Lemma 3.4 -/

/-- Equality in the triangle inequality against a positive real. -/
theorem eq_norm_of_norm_add_ofReal {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : ‖a + ρ‖ = ‖a‖ + ρ) :
    a = ‖a‖ := by
  have h' : ‖a + (ρ : ℂ)‖ = ‖a‖ + ‖(ρ : ℂ)‖ := by rw [Complex.norm_of_nonneg hρ.le]; exact h
  rcases Complex.norm_add_eq_iff.mp h' with h0 | h0 | h0
  · simp [h0]
  · exact absurd h0 (Complex.ofReal_ne_zero.mpr hρ.ne')
  · rw [Complex.arg_ofReal_of_nonneg hρ.le] at h0
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
    rw [h0]; simp

/-- The Taylor coefficients of `tan(x + ∑_{i=1}^N u_i z^i)` up to degree `N`. -/
theorem taylorCoeff_tan_incr {N : ℕ} {x : ℝ} (hx : Real.cos x ≠ 0) (u : ℕ → ℂ) {k : ℕ}
    (hk : k ≤ N) :
    taylorCoeff (fun z => Complex.tan (x + ∑ i ∈ Finset.Icc 1 N, u i * z ^ i)) k =
      PowerSeries.coeff k (tanJet N x (incrSeries N u)) := by
  have hF0 : ((x : ℂ) + ∑ i ∈ Finset.Icc 1 N, u i * (0 : ℂ) ^ i) = x := by
    rw [Finset.sum_eq_zero, add_zero]
    intro i hi
    rw [zero_pow (by have := (Finset.mem_Icc.mp hi).1; omega), mul_zero]
  have hJ := (hasJet_const (x : ℂ) N).add (hasJet_sum_monomial (Finset.Icc 1 N) u N)
  have hFa : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) + ∑ i ∈ Finset.Icc 1 N, u i * z ^ i) 0 :=
    Differentiable.analyticAt (by fun_prop) 0
  have h := taylorCoeff_tan_comp hFa hJ hF0 hx k hk
  have hmk : PowerSeries.mk (fun k => (if k = 0 then (x : ℂ) else 0) +
      (if k ∈ Finset.Icc 1 N then u k else 0)) - PowerSeries.C (x : ℂ) = incrSeries N u := by
    ext j
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C, coeff_incrSeries]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have : j ≠ 0 := by omega
      simp [this]
  rw [hmk] at h
  exact h

/-- The scalar step of phase rigidity: if `|u| ≤ v`, `c₁ > 0`, `ρ > 0` and
`|c₁ u + ρ| = c₁ v + ρ`, then `u = v`. -/
theorem eq_of_norm_mul_add_ofReal_eq {u : ℂ} {v c₁ ρ : ℝ} (hc₁ : 0 < c₁) (hρ : 0 < ρ)
    (huv : ‖u‖ ≤ v) (h : ‖(c₁ : ℂ) * u + ρ‖ = c₁ * v + ρ) : u = v := by
  have hn1 : ‖(c₁ : ℂ) * u‖ = c₁ * ‖u‖ := by rw [norm_mul, Complex.norm_of_nonneg hc₁.le]
  have htri := norm_add_le ((c₁ : ℂ) * u) (ρ : ℂ)
  rw [Complex.norm_of_nonneg hρ.le, hn1, h] at htri
  have hnorm : ‖u‖ = v := le_antisymm huv (le_of_mul_le_mul_left (by linarith) hc₁)
  have := eq_norm_of_norm_add_ofReal hρ (a := (c₁ : ℂ) * u) (by rw [h, hn1, hnorm])
  rw [hn1, hnorm] at this
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc₁.ne')
  rw [this]; push_cast; ring

/-- The coefficient of degree `k` (`1 ≤ k ≤ N`) of a finite composition with `∑_{i=1}^N u_i X^i`
is `c_1 u_k` plus a remainder that only depends on the coefficients of degree `< k`: it may be
computed with any `u'` that agrees with `u` below `k`. -/
theorem coeff_compJet_incrSeries_eq {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (c : ℕ → ℂ)
    {u u' : ℕ → ℂ} (hlow : ∀ j < k, PowerSeries.coeff j (incrSeries N u) =
      PowerSeries.coeff j (incrSeries N u')) :
    PowerSeries.coeff k (compJet c N (incrSeries N u)) =
      c 1 * u k + ∑ r ∈ Finset.Ico 2 (N + 1), c r * PowerSeries.coeff k (incrSeries N u' ^ r) := by
  rw [coeff_compJet_eq hk1 (hk1.trans hkN), coeff_incrSeries,
    ite_eq_left (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [coeff_pow_eq_of_coeff_eq (coeff_zero_incrSeries N u) (coeff_zero_incrSeries N u') hlow
    (Finset.mem_Ico.mp hr).1]

/-- The remainder `∑_{r=2}^N c_r [w^r]_k` of a finite composition with nonnegative data
(`c_r ≥ 0`, `w = ∑_{i=1}^N v_i X^i` with `v_i ≥ 0`) is a positive real number when `c_k > 0` and
`v_1 > 0`, `2 ≤ k ≤ N` (it contains `c_k v_1^k`). -/
private theorem exists_pos_sum_coeff_pow_incrSeries {N k : ℕ} {c v : ℕ → ℝ}
    (hc : ∀ r, 0 ≤ c r) (hv0 : ∀ i ∈ Finset.Icc 1 N, 0 ≤ v i) (hv1 : 0 < v 1) (hk2 : 2 ≤ k)
    (hkN : k ≤ N) (hck : 0 < c k) :
    ∃ ρ : ℝ, ∑ r ∈ Finset.Ico 2 (N + 1),
      (c r : ℂ) * PowerSeries.coeff k ((incrSeries N fun i => (v i : ℂ)) ^ r) = ρ ∧ 0 < ρ := by
  have hVnn : ∀ j, 0 ≤ PowerSeries.coeff j (incrSeries N fun i => (v i : ℂ)) := by
    intro j; rw [coeff_incrSeries]; split_ifs with h
    · exact Complex.zero_le_real.mpr (hv0 j h)
    · exact le_rfl
  have hterm : ∀ r, 0 ≤ (c r : ℂ) *
      PowerSeries.coeff k ((incrSeries N fun i => (v i : ℂ)) ^ r) := fun r =>
    mul_nonneg (Complex.zero_le_real.mpr (hc r))
      (((jetMajorized_self_iff.mpr fun j _ => hVnn j).pow r).nonneg le_rfl)
  have hle := Finset.single_le_sum
    (f := fun r => (c r : ℂ) * PowerSeries.coeff k ((incrSeries N fun i => (v i : ℂ)) ^ r))
    (fun r _ => hterm r) (Finset.mem_Ico.mpr ⟨hk2, (by omega : k < N + 1)⟩)
  have hV1 : PowerSeries.coeff 1 (incrSeries N fun i => (v i : ℂ)) = v 1 := by
    rw [coeff_incrSeries, ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
  simp only [coeff_pow_self (coeff_zero_incrSeries N _), hV1] at hle
  have h0 : (0 : ℂ) < c k * v 1 ^ k := by exact_mod_cast mul_pos hck (pow_pos hv1 k)
  have hpos := lt_of_lt_of_le h0 hle
  exact ⟨_, Complex.eq_re_of_ofReal_le hpos.le, (Complex.pos_iff.mp hpos).1⟩

/-- Phase rigidity after rotation (`u_1 = v_1`): by induction on `k`, the coefficient equation of
degree `k` reads `|c_1 u_k + ρ| = c_1 v_k + ρ` with the same remainder `ρ > 0` on both sides
(`coeff_compJet_incrSeries_eq`), which forces `u_k = v_k` (`eq_of_norm_mul_add_ofReal_eq`). -/
theorem phase_rigidity_aux {N : ℕ} {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ c r) (hc1 : 0 < c 1) {u : ℕ → ℂ}
    {v : ℕ → ℝ} (huv : ∀ k ∈ Finset.Icc 1 N, ‖u k‖ ≤ v k) (hv1 : 0 < v 1) (hu1 : u 1 = v 1)
    (hcv : ∀ k ∈ Finset.Icc 2 N, 0 < v k → 0 < c k)
    (heq : ∀ k ∈ Finset.Icc 1 N,
      (‖PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N u))‖ : ℂ) =
        PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => (v i : ℂ)))) :
    ∀ k ∈ Finset.Icc 1 N, u k = v k := by
  have hv0 : ∀ i ∈ Finset.Icc 1 N, 0 ≤ v i := fun i hi => (norm_nonneg _).trans (huv i hi)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro hk
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · exact hu1
  have hlow : ∀ j < k, PowerSeries.coeff j (incrSeries N u) =
      PowerSeries.coeff j (incrSeries N fun i => (v i : ℂ)) := by
    intro j hj
    rw [coeff_incrSeries, coeff_incrSeries]
    split_ifs with h
    · exact IH j hj h
    · rfl
  rcases (hv0 k hk).eq_or_lt with h0 | hpos
  · have : ‖u k‖ ≤ 0 := h0 ▸ huv k hk
    rw [← h0]; simpa using norm_le_zero_iff.mp this
  obtain ⟨ρ, hρ, hρ0⟩ := exists_pos_sum_coeff_pow_incrSeries hc hv0 hv1 hk2 hkN
    (hcv k (Finset.mem_Icc.mpr ⟨hk2, hkN⟩) hpos)
  have h := heq k hk
  rw [coeff_compJet_incrSeries_eq hk1 hkN _ hlow,
    coeff_compJet_incrSeries_eq hk1 hkN _ (fun _ _ => rfl), hρ] at h
  exact eq_of_norm_mul_add_ofReal_eq hc1 hρ0 (huv k hk) (by exact_mod_cast h)

/-- **Phase rigidity for finite compositions** with nonnegative coefficients `c_r`, `c_1 > 0`. -/
theorem phase_rigidity_series {N : ℕ} {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ c r) (hc1 : 0 < c 1)
    {u : ℕ → ℂ} {v : ℕ → ℝ} (huv : ∀ k ∈ Finset.Icc 1 N, ‖u k‖ ≤ v k) (hv1 : 0 < v 1)
    (hcv : ∀ k ∈ Finset.Icc 2 N, 0 < v k → 0 < c k)
    (heq : ∀ k ∈ Finset.Icc 1 N,
      (‖PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N u))‖ : ℂ) =
        PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => (v i : ℂ)))) :
    ∃ θ : ℝ, ∀ k ∈ Finset.Icc 1 N, u k = v k * exp (↑k * ↑θ * I) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, fun k hk => by simp at hk⟩
    have h1 : (1:ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    have hu1n : ‖u 1‖ = v 1 := by
      have h := heq 1 h1
      rw [coeff_one_compJet (coeff_zero_incrSeries N u) hN,
        coeff_one_compJet (coeff_zero_incrSeries N _) hN,
        coeff_incrSeries, coeff_incrSeries, ite_eq_left h1, ite_eq_left h1] at h
      have h' : ‖(c 1 : ℂ) * u 1‖ = c 1 * v 1 := by exact_mod_cast h
      rw [norm_mul, Complex.norm_of_nonneg (hc 1)] at h'
      exact mul_left_cancel₀ hc1.ne' h'
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = Complex.arg (u 1) := ⟨_, rfl⟩
    obtain ⟨e, he_def⟩ : ∃ e : ℂ, e = Complex.exp (↑(-θ) * I) := ⟨_, rfl⟩
    have he : ‖e‖ = 1 := by rw [he_def]; exact Complex.norm_exp_ofReal_mul_I _
    have hrot : ∀ k, PowerSeries.coeff k
        (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => e ^ i * u i)) =
        e ^ k * PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N u)) := by
      intro k
      rw [← rescale_incrSeries, ← rescale_compJet, PowerSeries.coeff_rescale]
    have huv' : ∀ k ∈ Finset.Icc 1 N, ‖(fun i => e ^ i * u i) k‖ ≤ v k := fun k hk => by
      simp only [norm_mul, norm_pow, he, one_pow, one_mul]; exact huv k hk
    have heq' : ∀ k ∈ Finset.Icc 1 N,
        (‖PowerSeries.coeff k
          (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => e ^ i * u i))‖ : ℂ) =
        PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => (v i : ℂ))) :=
      fun k hk => by rw [hrot, norm_mul, norm_pow, he, one_pow, one_mul]; exact heq k hk
    have hu1' : (fun i => e ^ i * u i) 1 = v 1 := by
      simp only [pow_one]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (u 1)]
      rw [hu1n, mul_left_comm, he_def, ← hθ, ← Complex.exp_add]
      simp
    have hfin := phase_rigidity_aux hc hc1 huv' hv1 hu1' hcv heq'
    refine ⟨θ, fun k hk => ?_⟩
    have hk' : e ^ k * u k = v k := hfin k hk
    have hek : e ^ k * Complex.exp (↑k * ↑θ * I) = 1 := by
      rw [he_def, ← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast; ring_nf; simp
    calc u k = (e ^ k * Complex.exp (↑k * ↑θ * I)) * u k := by rw [hek, one_mul]
      _ = Complex.exp (↑k * ↑θ * I) * (e ^ k * u k) := by ring
      _ = v k * Complex.exp (↑k * ↑θ * I) := by rw [hk']; ring

/-- **Lemma 3.4** (phase rigidity, p. 16), with `0 ≤ x < π/2` (the paper assumes `x < π/4`):
if `|u_k| ≤ v_k`, `v_1 > 0`, `v_k = 0` for even `k` when `x = 0`, and the Taylor coefficients of
`tan(x + ∑ u_k z^k)` and `tan(x + ∑ v_k z^k)` satisfy `|η_k| = α_k` for `1 ≤ k ≤ N`, then
`u_k = v_k e^{ikθ}` for some `θ ∈ ℝ`. -/
theorem lemma3_4 {N : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x < π / 2) {u : ℕ → ℂ} {v : ℕ → ℝ}
    (huv : ∀ k ∈ Finset.Icc 1 N, ‖u k‖ ≤ v k) (hv1 : 0 < v 1)
    (hpar : x = 0 → ∀ k ∈ Finset.Icc 1 N, Even k → v k = 0)
    (heq : ∀ k ∈ Finset.Icc 1 N,
      (‖taylorCoeff (fun z => Complex.tan (x + ∑ i ∈ Finset.Icc 1 N, u i * z ^ i)) k‖ : ℂ) =
        taylorCoeff (fun z => Complex.tan (x + ∑ i ∈ Finset.Icc 1 N, (v i : ℂ) * z ^ i)) k) :
    ∃ θ : ℝ, ∀ k ∈ Finset.Icc 1 N, u k = v k * exp (↑k * ↑θ * I) := by
    have hcos : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx⟩).ne'
    refine phase_rigidity_series (c := tanCoeff x) (fun r => tanCoeff_nonneg hx0 hx.le r)
      (tanCoeff_one_pos x) huv hv1 ?_ ?_
    · intro k hk hvk
      obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk
      rcases hx0.eq_or_lt with h0 | hpos
      · have hodd : Odd k := by
          rw [← Nat.not_even_iff_odd]; intro he
          have := hpar h0.symm k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩) he
          linarith
        rw [← h0]; exact tanCoeff_zero_odd_pos hodd
      · exact tanCoeff_pos hpos hx k
    · intro k hk
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      have := heq k hk
      rw [taylorCoeff_tan_incr hcos u hkN, taylorCoeff_tan_incr hcos (fun i => (v i : ℂ)) hkN]
        at this
      exact this

end WL1

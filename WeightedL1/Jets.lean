/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Defs

/-!
# M04. Jets of functions at the origin

The relation `HasJet F d c` (`F = ∑_{k ≤ d} c_k z^k + O(z^{d+1})`), its calculus, Taylor
coefficients of analytic functions, Lemma B.1 (blueprint M04).

Jets are manipulated as coefficient sequences `c : ℕ → ℂ`; products, inverses and compositions are
computed in `PowerSeries ℂ` (a jet `c` is identified with `PowerSeries.mk c`), and only the
coefficients of degree `≤ d` matter.  The finite composition `∑_{r ≤ d} c_r w^r` of a polynomial
with a power series is `compJet c d w`.

## Main declarations

* `HasJet.unique`, `HasJet.apply_zero`, `HasJet.mono`: basic properties.
* `HasJet.add`, `HasJet.sub`, `HasJet.const_mul`, `HasJet.sum`, `HasJet.mul`, `HasJet.pow`,
  `HasJet.inv`, `HasJet.div`, `HasJet.mul_X`, `HasJet.of_mul_X`: the jet calculus.
* `HasJet.comp`: the jet of `ψ ∘ F` for `ψ` analytic at `F 0`.
* `AnalyticAt.hasJet_taylorCoeff`, `hasJet_iff_taylorCoeff`: jets of analytic functions are given
  by their Taylor coefficients.
* `lemmaB_1`: Lemma B.1 of the paper.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology Asymptotics
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-- `F` agrees to order `d` at `0` with the polynomial `∑_{k ≤ d} c_k z^k`:
`F z - ∑_{k ≤ d} c_k z^k = O(z^{d+1})` as `z → 0`. -/
def HasJet (F : ℂ → ℂ) (d : ℕ) (c : ℕ → ℂ) : Prop :=
  (fun z => F z - ∑ k ∈ Finset.range (d + 1), c k * z ^ k) =O[𝓝 0] fun z => z ^ (d + 1)

/-- The finite composition `∑_{r ≤ d} c_r w^r` of the polynomial with coefficients `c_0, …, c_d`
and the power series `w`.  With `w = f - f_0` it is the jet of `ψ ∘ F` (`HasJet.comp`). -/
def compJet (c : ℕ → ℂ) (d : ℕ) (w : PowerSeries ℂ) : PowerSeries ℂ :=
  ∑ r ∈ Finset.range (d + 1), PowerSeries.C (c r) * w ^ r

/-! ### Auxiliary facts on power series and big-O at the origin -/

/-- A power series is the power series of its coefficient sequence. -/
@[simp]
theorem mk_coeff (φ : PowerSeries ℂ) : PowerSeries.mk (fun k => PowerSeries.coeff k φ) = φ := by
  exact PowerSeries.ext fun k => PowerSeries.coeff_mk k _

/-- `z ^ n = O(z ^ m)` at `0` when `m ≤ n`. -/
theorem isBigO_pow_pow_of_le {m n : ℕ} (h : m ≤ n) :
    (fun z : ℂ => z ^ n) =O[𝓝 0] fun z => z ^ m := by
  rcases h.eq_or_lt with rfl | hlt
  · exact isBigO_refl _ _
  · exact (isLittleO_pow_pow hlt).isBigO

/-- A polynomial whose coefficients of degree `≤ d` vanish is `O(z^{d+1})` at `0`. -/
theorem isBigO_eval_of_coeff_eq_zero {p : ℂ[X]} {d : ℕ} (hp : ∀ k ≤ d, p.coeff k = 0) :
    (fun z => p.eval z) =O[𝓝 0] fun z => z ^ (d + 1) := by
  obtain ⟨q, hq⟩ := (Polynomial.X_pow_dvd_iff (f := p) (n := d + 1)).2
    fun k hk => hp k (Nat.lt_succ_iff.mp hk)
  have h3 : (fun z => q.eval z) =O[𝓝 0] fun _ => (1 : ℂ) :=
    q.continuous.continuousAt.isBigO
  have h4 := (isBigO_refl (fun z : ℂ => z ^ (d + 1)) (𝓝 0)).mul h3
  simp only [mul_one] at h4
  refine h4.congr_left fun z => ?_
  rw [hq]
  simp

/-- A sum of monomials of degrees `≥ m` is `O(z^m)` at `0`. -/
theorem isBigO_sum_monomial_of_le {s : Finset ℕ} {a : ℕ → ℂ} {m : ℕ} (hs : ∀ k ∈ s, m ≤ k) :
    (fun z => ∑ k ∈ s, a k * z ^ k) =O[𝓝 0] fun z => z ^ m := by
  refine IsBigO.fun_sum fun k hk => ?_
  exact (isBigO_pow_pow_of_le (hs k hk)).const_mul_left (a k)

/-- A monomial `a z^j` which is `O(z^{j+1})` at `0` vanishes. -/
theorem eq_zero_of_isBigO_monomial {a : ℂ} {j : ℕ}
    (h : (fun z : ℂ => a * z ^ j) =O[𝓝 0] fun z => z ^ (j + 1)) : a = 0 := by
  by_contra ha
  have hz : (fun z : ℂ => z ^ j) =O[𝓝 0] fun z => z ^ (j + 1) :=
    (h.const_mul_left a⁻¹).congr_left fun z => by rw [inv_mul_cancel_left₀ ha]
  have hoo := hz.trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self j))
  have hfreq : ∃ᶠ z in 𝓝 (0 : ℂ), z ^ j ≠ 0 :=
    ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).mono fun z hz =>
      pow_ne_zero j hz).frequently.filter_mono nhdsWithin_le_nhds
  exact isLittleO_irrefl hfreq hoo

/-- A polynomial of degree `≤ d` which is `O(z^{d+1})` at `0` has zero coefficients. -/
theorem eq_zero_of_isBigO_sum {a : ℕ → ℂ} {d : ℕ}
    (h : (fun z => ∑ k ∈ Finset.range (d + 1), a k * z ^ k) =O[𝓝 0] fun z => z ^ (d + 1)) :
    ∀ k ≤ d, a k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hkmem : k ∈ Finset.range (d + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
  have hR : (fun z : ℂ => ∑ j ∈ (Finset.range (d + 1)).erase k, a j * z ^ j)
      =O[𝓝 0] fun z => z ^ (k + 1) := by
    refine IsBigO.fun_sum fun j hj => ?_
    have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hj0 := ih j hlt (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase hj); omega)
      simp only [hj0, zero_mul]
      exact isBigO_zero _ _
    · exact (isBigO_pow_pow_of_le (by omega : k + 1 ≤ j)).const_mul_left (a j)
  have hfull : (fun z : ℂ => ∑ j ∈ Finset.range (d + 1), a j * z ^ j)
      =O[𝓝 0] fun z => z ^ (k + 1) := h.trans (isBigO_pow_pow_of_le (by omega))
  refine eq_zero_of_isBigO_monomial ((hfull.sub hR).congr_left fun z => ?_)
  rw [← Finset.add_sum_erase _ _ hkmem]
  ring

/-- The product of two jet polynomials agrees to order `d` with the jet polynomial of the product
of the power series. -/
theorem isBigO_jetSum_mul_sub (a b : ℕ → ℂ) (d : ℕ) :
    (fun z => (∑ k ∈ Finset.range (d + 1), a k * z ^ k) *
        (∑ k ∈ Finset.range (d + 1), b k * z ^ k) -
      ∑ k ∈ Finset.range (d + 1),
        PowerSeries.coeff k (PowerSeries.mk a * PowerSeries.mk b) * z ^ k)
      =O[𝓝 0] fun z => z ^ (d + 1) := by
  set A : ℂ[X] := ∑ k ∈ Finset.range (d + 1), Polynomial.C (a k) * Polynomial.X ^ k with hA
  set B : ℂ[X] := ∑ k ∈ Finset.range (d + 1), Polynomial.C (b k) * Polynomial.X ^ k with hB
  set T : ℂ[X] := ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (PowerSeries.coeff k (PowerSeries.mk a * PowerSeries.mk b)) *
      Polynomial.X ^ k with hT
  have hcoef : ∀ (u : ℕ → ℂ) (i : ℕ), (∑ k ∈ Finset.range (d + 1),
      Polynomial.C (u k) * Polynomial.X ^ k : ℂ[X]).coeff i = if i ∈ Finset.range (d + 1)
        then u i else 0 := by
    intro u i
    simp
  have hR : ∀ j ≤ d, (A * B - T).coeff j = 0 := by
    intro j hj
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, hT, hcoef]
    simp only [Finset.mem_range, Nat.lt_succ_of_le hj, ↓reduceIte]
    rw [PowerSeries.coeff_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have h1 : x.1 < d + 1 := by omega
    have h2 : x.2 < d + 1 := by omega
    rw [hA, hB, hcoef, hcoef]
    simp only [Finset.mem_range, h1, h2, ↓reduceIte, PowerSeries.coeff_mk]
  have := isBigO_eval_of_coeff_eq_zero hR
  refine this.congr_left fun z => ?_
  simp [hA, hB, hT, Polynomial.eval_finsetSum]

/-! ### Basic properties of jets -/

/-- Only the coefficients of degree `≤ d` of a jet matter. -/
theorem HasJet.congr_coeff {F : ℂ → ℂ} {d : ℕ} {c c' : ℕ → ℂ} (h : HasJet F d c)
    (hc : ∀ k ≤ d, c k = c' k) : HasJet F d c' := by
  unfold HasJet at h ⊢
  refine h.congr_left fun z => ?_
  rw [Finset.sum_congr rfl fun k hk => by
    rw [hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]

/-- Jets only depend on the germ at `0`. -/
theorem HasJet.congr_eventuallyEq {F G : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c)
    (hFG : F =ᶠ[𝓝 0] G) : HasJet G d c := by
  unfold HasJet at h ⊢
  exact h.congr' (hFG.mono fun z hz => by simp [hz]) (EventuallyEq.refl _ _)

/-- Functions differing by `O(z^{d+1})` have the same jet of order `d`. -/
theorem HasJet.congr_isBigO {F G : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c)
    (hFG : (fun z => G z - F z) =O[𝓝 0] fun z => z ^ (d + 1)) : HasJet G d c := by
  unfold HasJet at h ⊢
  exact (hFG.add h).congr_left fun z => by ring

/-- The constant term of a jet is the value at `0`. -/
theorem HasJet.apply_zero {F : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c) : F 0 = c 0 := by
  have h1 := h.eq_zero_imp
  have h2 := h1.self_of_nhds
  rw [zero_pow (Nat.succ_ne_zero d)] at h2
  have h3 := h2 rfl
  rw [sub_eq_zero] at h3
  rw [h3, Finset.sum_range_succ']
  simp

/-- A jet of order `d` is a jet of every order `d' ≤ d`. -/
theorem HasJet.mono {F : ℂ → ℂ} {d d' : ℕ} {c : ℕ → ℂ} (h : HasJet F d c) (hd : d' ≤ d) :
    HasJet F d' c := by
  unfold HasJet at h ⊢
  have h1 : (fun z : ℂ => ∑ k ∈ Finset.Ico (d' + 1) (d + 1), c k * z ^ k)
      =O[𝓝 0] fun z => z ^ (d' + 1) :=
    isBigO_sum_monomial_of_le fun k hk => (Finset.mem_Ico.1 hk).1
  refine ((h.trans (isBigO_pow_pow_of_le (by omega : d' + 1 ≤ d + 1))).add h1).congr_left
    fun z => ?_
  rw [← Finset.sum_range_add_sum_Ico (fun k => c k * z ^ k) (by omega : d' + 1 ≤ d + 1)]
  ring

/-- A function with a jet is `F 0 + O(z)` at `0`. -/
theorem HasJet.isBigO_sub_apply_zero {F : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c) :
    (fun z => F z - F 0) =O[𝓝 0] fun z => z := by
  have h1 := h.mono (Nat.zero_le d)
  simpa [HasJet, h.apply_zero] using h1

/-- A function with a jet is continuous at `0`. -/
theorem HasJet.continuousAt {F : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c) :
    ContinuousAt F 0 := by
  have h1 := h.isBigO_sub_apply_zero.trans_tendsto (tendsto_id (x := (𝓝 (0 : ℂ))))
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  exact h1

/-- **Uniqueness of jets.** -/
theorem HasJet.unique {F : ℂ → ℂ} {d : ℕ} {c c' : ℕ → ℂ} (h₁ : HasJet F d c)
    (h₂ : HasJet F d c') : ∀ k ≤ d, c k = c' k := by
  have h1 := h₁.sub h₂
  have h2 : (fun z : ℂ => ∑ k ∈ Finset.range (d + 1), (c' k - c k) * z ^ k)
      =O[𝓝 0] fun z => z ^ (d + 1) := by
    refine h1.congr_left fun z => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  intro k hk
  exact (sub_eq_zero.1 (eq_zero_of_isBigO_sum h2 k hk)).symm

/-! ### Jets of elementary functions -/

/-- The jet of a polynomial is given by its coefficients. -/
theorem hasJet_polynomial (p : ℂ[X]) (d : ℕ) :
    HasJet (fun z => p.eval z) d (fun k => p.coeff k) := by
  set T : ℂ[X] := ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k
    with hT
  have hR : ∀ j ≤ d, (p - T).coeff j = 0 := by
    intro j hj
    rw [Polynomial.coeff_sub, hT]
    simp [Nat.lt_succ_of_le hj]
  refine (isBigO_eval_of_coeff_eq_zero hR).congr_left fun z => ?_
  simp [hT, Polynomial.eval_finsetSum]

/-- The jet of a constant. -/
theorem hasJet_const (a : ℂ) (d : ℕ) :
    HasJet (fun _ => a) d (fun k => if k = 0 then a else 0) := by
  unfold HasJet
  refine (isBigO_zero _ _).congr_left fun z => ?_
  rw [Finset.sum_range_succ']
  simp

/-- The jet of the identity. -/
theorem hasJet_id (d : ℕ) : HasJet (fun z => z) d (fun k => if k = 1 then 1 else 0) := by
  have h1 := hasJet_polynomial (Polynomial.X : ℂ[X]) d
  refine (h1.congr_coeff fun k _ => ?_).congr_eventuallyEq (Eventually.of_forall fun z => ?_)
  · simp [Polynomial.coeff_X, eq_comm]
  · simp

/-- A jet polynomial is its own jet. -/
theorem hasJet_sum_range (c : ℕ → ℂ) (d : ℕ) :
    HasJet (fun z => ∑ k ∈ Finset.range (d + 1), c k * z ^ k) d c := by
  unfold HasJet
  exact (isBigO_zero _ _).congr_left fun z => (sub_self _).symm

/-- The jet of a finite sum of monomials `∑_{i ∈ s} a_i z^i`. -/
theorem hasJet_sum_monomial (s : Finset ℕ) (a : ℕ → ℂ) (d : ℕ) :
    HasJet (fun z => ∑ i ∈ s, a i * z ^ i) d (fun k => if k ∈ s then a k else 0) := by
  have h1 := hasJet_polynomial (∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ i) d
  refine (h1.congr_coeff fun k _ => ?_).congr_eventuallyEq (Eventually.of_forall fun z => ?_)
  · simp
  · simp [Polynomial.eval_finsetSum]

/-! ### The jet calculus -/

/-- The jet of a sum. -/
theorem HasJet.add {F G : ℂ → ℂ} {d : ℕ} {a b : ℕ → ℂ} (hF : HasJet F d a) (hG : HasJet G d b) :
    HasJet (fun z => F z + G z) d (fun k => a k + b k) := by
  unfold HasJet at hF hG ⊢
  refine (hF.add hG).congr_left fun z => ?_
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- The jet of a difference. -/
theorem HasJet.sub {F G : ℂ → ℂ} {d : ℕ} {a b : ℕ → ℂ} (hF : HasJet F d a) (hG : HasJet G d b) :
    HasJet (fun z => F z - G z) d (fun k => a k - b k) := by
  unfold HasJet at hF hG ⊢
  refine (hF.sub hG).congr_left fun z => ?_
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- The jet of a constant multiple. -/
theorem HasJet.const_mul {F : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c) (a : ℂ) :
    HasJet (fun z => a * F z) d (fun k => a * c k) := by
  unfold HasJet at h ⊢
  refine (h.const_mul_left a).congr_left fun z => ?_
  rw [mul_sub, Finset.mul_sum]
  simp only [mul_assoc]

/-- The jet of a finite sum of functions. -/
theorem HasJet.sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {d : ℕ} {c : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, HasJet (F i) d (c i)) :
    HasJet (fun z => ∑ i ∈ s, F i z) d (fun k => ∑ i ∈ s, c i k) := by
  unfold HasJet at h ⊢
  refine (IsBigO.fun_sum h).congr_left fun z => ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The jet of a product is the product of the power series of the jets. -/
theorem HasJet.mul {F G : ℂ → ℂ} {d : ℕ} {a b : ℕ → ℂ} (hF : HasJet F d a) (hG : HasJet G d b) :
    HasJet (fun z => F z * G z) d
      (fun k => PowerSeries.coeff k (PowerSeries.mk a * PowerSeries.mk b)) := by
  have hGc := hG.continuousAt
  have hPc : Continuous fun z : ℂ => ∑ k ∈ Finset.range (d + 1), a k * z ^ k := by fun_prop
  have hJ := isBigO_jetSum_mul_sub a b d
  unfold HasJet at hF hG ⊢
  have h1 := hF.mul (hGc.isBigO (F := ℂ))
  have h2 := (hPc.continuousAt.isBigO (F := ℂ)).mul hG
  simp only [mul_one] at h1
  simp only [one_mul] at h2
  exact ((h1.add h2).add hJ).congr_left fun z => by ring

/-- The jet of a power. -/
theorem HasJet.pow {F : ℂ → ℂ} {d : ℕ} {a : ℕ → ℂ} (h : HasJet F d a) (r : ℕ) :
    HasJet (fun z => F z ^ r) d (fun k => PowerSeries.coeff k (PowerSeries.mk a ^ r)) := by
  induction r with
  | zero =>
    simp only [pow_zero]
    refine (hasJet_const (1 : ℂ) d).congr_coeff fun k _ => ?_
    simp [PowerSeries.coeff_one]
  | succ r ih =>
    have h1 := ih.mul h
    simp only [mk_coeff] at h1
    refine (h1.congr_coeff fun k _ => ?_).congr_eventuallyEq
      (Eventually.of_forall fun z => (pow_succ _ _).symm)
    rw [pow_succ]

/-- The jet of `F - b` for a constant `b`, in power series form. -/
theorem HasJet.sub_const {F : ℂ → ℂ} {d : ℕ} {a : ℕ → ℂ} (h : HasJet F d a) (b : ℂ) :
    HasJet (fun z => F z - b) d
      (fun k => PowerSeries.coeff k (PowerSeries.mk a - PowerSeries.C b)) := by
  refine (h.sub (hasJet_const b d)).congr_coeff fun k _ => ?_
  simp [PowerSeries.coeff_C]

/-- The jet of an inverse: if `a 0 ≠ 0` (so `F 0 ≠ 0`), the jet of `F⁻¹` is the inverse power
series. -/
theorem HasJet.inv {F : ℂ → ℂ} {d : ℕ} {a : ℕ → ℂ} (hF : HasJet F d a) (ha : a 0 ≠ 0) :
    HasJet (fun z => (F z)⁻¹) d (fun k => PowerSeries.coeff k (PowerSeries.mk a)⁻¹) := by
  have h0 : F 0 = a 0 := hF.apply_zero
  have hc := hF.continuousAt
  have hF0 : F 0 ≠ 0 := h0 ▸ ha
  have hne : ∀ᶠ z in 𝓝 0, F z ≠ 0 := hc.eventually_ne hF0
  have hb : (fun z => (F z)⁻¹) =O[𝓝 0] fun _ => (1 : ℂ) := (hc.inv₀ hF0).isBigO
  have hcst : PowerSeries.constantCoeff (PowerSeries.mk a) ≠ 0 := by simpa using ha
  have hFQ := hF.mul (hasJet_sum_range (fun k => PowerSeries.coeff k (PowerSeries.mk a)⁻¹) d)
  rw [mk_coeff, PowerSeries.mul_inv_cancel _ hcst] at hFQ
  have h2 : (fun z => F z * (∑ k ∈ Finset.range (d + 1),
      PowerSeries.coeff k (PowerSeries.mk a)⁻¹ * z ^ k) - 1) =O[𝓝 0] fun z => z ^ (d + 1) := by
    refine hFQ.congr_left fun z => ?_
    rw [Finset.sum_range_succ']
    simp [PowerSeries.coeff_one]
  have h3 := hb.mul h2.neg_left
  unfold HasJet
  simp only [one_mul] at h3
  refine h3.congr' ?_ (Eventually.of_forall fun z => rfl)
  filter_upwards [hne] with z hz
  field_simp
  ring

/-- The jet of a quotient with nonvanishing denominator at `0`. -/
theorem HasJet.div {F G : ℂ → ℂ} {d : ℕ} {a b : ℕ → ℂ} (hF : HasJet F d a) (hG : HasJet G d b)
    (hb : b 0 ≠ 0) :
    HasJet (fun z => F z / G z) d
      (fun k => PowerSeries.coeff k (PowerSeries.mk a * (PowerSeries.mk b)⁻¹)) := by
  simp only [div_eq_mul_inv]
  have h1 := hF.mul (hG.inv hb)
  simp only [mk_coeff] at h1
  exact h1

/-- Multiplication by `z` shifts the jet: the jet of `z G(z)` of order `d + 1` is `X · g`. -/
theorem HasJet.mul_X {G : ℂ → ℂ} {d : ℕ} {g : ℕ → ℂ} (h : HasJet G d g) :
    HasJet (fun z => z * G z) (d + 1)
      (fun k => PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk g)) := by
  have e : ∀ z : ℂ, ∑ k ∈ Finset.range (d + 1 + 1),
      PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk g) * z ^ k =
      z * ∑ k ∈ Finset.range (d + 1), g k * z ^ k := by
    intro z
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_X_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  unfold HasJet at h ⊢
  refine (((isBigO_refl (fun z : ℂ => z) (𝓝 0)).mul h).congr_left fun z => ?_).congr_right
    fun z => ?_
  · rw [e]; ring
  · ring

/-- Division by `z`: if `z G(z)` has the jet `g` of order `d + 1` and `G` is continuous at `0`,
then `G` has the shifted jet `k ↦ g (k + 1)` of order `d`. -/
theorem HasJet.of_mul_X {G : ℂ → ℂ} {d : ℕ} {g : ℕ → ℂ}
    (h : HasJet (fun z => z * G z) (d + 1) g) (hG : ContinuousAt G 0) :
    HasJet G d (fun k => g (k + 1)) := by
  have hg0 : g 0 = 0 := by simpa using h.apply_zero.symm
  set Q : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (d + 1), g (k + 1) * z ^ k with hQ
  have hid : ∀ z : ℂ, ∑ k ∈ Finset.range (d + 1 + 1), g k * z ^ k = z * Q z := by
    intro z
    rw [Finset.sum_range_succ', hg0, hQ]
    simp only [zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : (fun z => z * (G z - Q z)) =O[𝓝 0] fun z => z ^ (d + 1 + 1) := by
    refine h.congr_left fun z => ?_
    rw [hid]; ring
  obtain ⟨C, hCpos, hC⟩ := h2.exists_pos
  have hbd : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → ‖G z - Q z‖ ≤ C * ‖z‖ ^ (d + 1) := by
    filter_upwards [hC.bound] with z hz hz0
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [norm_mul, norm_pow] at hz
    have h3 : ‖z‖ * ‖G z - Q z‖ ≤ ‖z‖ * (C * ‖z‖ ^ (d + 1)) := by
      calc ‖z‖ * ‖G z - Q z‖ ≤ C * ‖z‖ ^ (d + 1 + 1) := hz
        _ = ‖z‖ * (C * ‖z‖ ^ (d + 1)) := by ring
    exact le_of_mul_le_mul_left h3 hzpos
  have hQc : Continuous Q := by rw [hQ]; fun_prop
  have hE : ContinuousAt (fun z => G z - Q z) 0 := hG.sub hQc.continuousAt
  have t2 : Tendsto (fun z => G z - Q z) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun z : ℂ => C * ‖z‖ ^ (d + 1)) _ _)
    · filter_upwards [nhdsWithin_le_nhds hbd, self_mem_nhdsWithin] with z hz hz0
      exact hz hz0
    · have : Tendsto (fun z : ℂ => C * ‖z‖ ^ (d + 1)) (𝓝 0) (𝓝 (C * ‖(0 : ℂ)‖ ^ (d + 1))) :=
        (continuous_const.mul (continuous_norm.pow _)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
  have hE0 : G 0 - Q 0 = 0 :=
    tendsto_nhds_unique ((hE.tendsto).mono_left nhdsWithin_le_nhds) t2
  refine IsBigO.of_bound C ?_
  filter_upwards [hbd] with z hz
  by_cases hz0 : z = 0
  · subst hz0
    rw [hE0, norm_zero]
    exact mul_nonneg hCpos.le (norm_nonneg _)
  · simpa [norm_pow] using hz hz0

/-! ### Composition -/

/-- The jet of `∑_{r ≤ d} c_r (F - a)^r` is `compJet c d (f - a)`. -/
theorem HasJet.compJet_sub {F : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} (h : HasJet F d f) (c : ℕ → ℂ)
    (a : ℂ) :
    HasJet (fun z => ∑ r ∈ Finset.range (d + 1), c r * (F z - a) ^ r) d
      (fun k => PowerSeries.coeff k (compJet c d (PowerSeries.mk f - PowerSeries.C a))) := by
  have hr : ∀ r, HasJet (fun z => c r * (F z - a) ^ r) d
      (fun k => PowerSeries.coeff k (PowerSeries.C (c r) *
        (PowerSeries.mk f - PowerSeries.C a) ^ r)) := by
    intro r
    have h1 := ((h.sub_const a).pow r).const_mul (c r)
    simp only [mk_coeff] at h1
    refine h1.congr_coeff fun k _ => ?_
    rw [PowerSeries.coeff_C_mul]
  have h2 := HasJet.sum (Finset.range (d + 1)) fun r _ => hr r
  refine h2.congr_coeff fun k _ => ?_
  simp [compJet, map_sum]

/-- **Taylor's formula at `a`** for `ψ` analytic at `a`, with a remainder `w^n Φ(w)`,
`Φ` continuous at `0`. -/
theorem exists_taylor_shift {ψ : ℂ → ℂ} {a : ℂ} (hψ : AnalyticAt ℂ ψ a) (n : ℕ) :
    ∃ Φ : ℂ → ℂ, ContinuousAt Φ 0 ∧ ∀ w, ψ (a + w) =
      ∑ r ∈ Finset.range n, iteratedDeriv r ψ a / r.factorial * w ^ r + w ^ n * Φ w := by
  have hφ : AnalyticAt ℂ (fun w => ψ (a + w)) 0 :=
    hψ.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  obtain ⟨Φ, hΦ, hEq⟩ := hφ.exists_eq_sum_add_pow_mul n
  refine ⟨Φ, hΦ.continuousAt, fun w => ?_⟩
  rw [hEq w, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [iteratedDeriv_comp_const_add, add_zero, smul_eq_mul]
  ring

/-- The Taylor polynomial of `ψ` at `F 0`, composed with `F`, approximates `ψ ∘ F` to order
`d`. -/
theorem HasJet.isBigO_comp_sub_taylor {F ψ : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} (h : HasJet F d f)
    (hψ : AnalyticAt ℂ ψ (F 0)) :
    (fun z => ψ (F z) - ∑ r ∈ Finset.range (d + 1),
        iteratedDeriv r ψ (F 0) / r.factorial * (F z - F 0) ^ r) =O[𝓝 0]
      fun z => z ^ (d + 1) := by
  obtain ⟨Φ, hΦ, hEq⟩ := exists_taylor_shift hψ (d + 1)
  have h2 := h.isBigO_sub_apply_zero.pow (d + 1)
  have h3 : Tendsto (fun z => F z - F 0) (𝓝 0) (𝓝 0) := by
    rw [tendsto_sub_nhds_zero_iff]; exact h.continuousAt
  have h4 : Tendsto (fun z => Φ (F z - F 0)) (𝓝 0) (𝓝 (Φ 0)) :=
    (hΦ.tendsto.comp h3).congr' (Eventually.of_forall fun z => rfl) |>.mono_right (by simp)
  have h5 := (h2.mul (h4.isBigO_one ℂ))
  simp only [mul_one] at h5
  refine h5.congr_left fun z => ?_
  have := hEq (F z - F 0)
  rw [add_sub_cancel] at this
  rw [this]
  ring

/-- **The jet of a composition.**  If `F` has the jet `f` of order `d` and `ψ` is analytic at
`F 0`, then `ψ ∘ F` has the jet `∑_{r ≤ d} (ψ^{(r)}(F 0) / r!) (f - F 0)^r`. -/
theorem HasJet.comp {F ψ : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} (hF : HasJet F d f)
    (hψ : AnalyticAt ℂ ψ (F 0)) :
    HasJet (fun z => ψ (F z)) d (fun k => PowerSeries.coeff k
      (compJet (fun r => iteratedDeriv r ψ (F 0) / r.factorial) d
        (PowerSeries.mk f - PowerSeries.C (F 0)))) := by
  exact (hF.compJet_sub (fun r => iteratedDeriv r ψ (F 0) / r.factorial) (F 0)).congr_isBigO
    (hF.isBigO_comp_sub_taylor hψ)

/-! ### Taylor coefficients -/

/-- The Taylor coefficient of order `0` is the value at `0`. -/
@[simp]
theorem taylorCoeff_zero (F : ℂ → ℂ) : taylorCoeff F 0 = F 0 := by
  simp [taylorCoeff]

/-- Taylor coefficients only depend on the germ at `0`. -/
theorem taylorCoeff_congr {F G : ℂ → ℂ} (h : F =ᶠ[𝓝 0] G) (k : ℕ) :
    taylorCoeff F k = taylorCoeff G k := by
  simp only [taylorCoeff, h.iteratedDeriv_eq k]

/-- **Taylor's formula.**  A function analytic at `0` has the jet given by its Taylor
coefficients.  (Call it as `AnalyticAt.hasJet_taylorCoeff hF d`: dot notation does not reach
`WL1.AnalyticAt`.) -/
theorem AnalyticAt.hasJet_taylorCoeff {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (d : ℕ) :
    HasJet F d (taylorCoeff F) := by
  obtain ⟨G, hG, hFG⟩ := hF.exists_eq_sum_add_pow_mul (d + 1)
  have key : ∀ z, F z - ∑ k ∈ Finset.range (d + 1), taylorCoeff F k * z ^ k =
      z ^ (d + 1) * G z := by
    intro z
    rw [hFG z, smul_eq_mul]
    have : ∑ i ∈ Finset.range (d + 1), (z ^ i / (i.factorial : ℂ)) • iteratedDeriv i F 0 =
        ∑ k ∈ Finset.range (d + 1), taylorCoeff F k * z ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [taylorCoeff, smul_eq_mul]; ring
    rw [this]; ring
  unfold HasJet
  simp only [key]
  simpa using (isBigO_refl (fun z : ℂ => z ^ (d + 1)) (𝓝 0)).mul
    (hG.continuousAt.isBigO (F := ℂ))

/-- For `F` analytic at `0`, the jets of `F` are exactly its truncated Taylor series. -/
theorem hasJet_iff_taylorCoeff {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) {d : ℕ} {c : ℕ → ℂ} :
    HasJet F d c ↔ ∀ k ≤ d, taylorCoeff F k = c k := by
  constructor
  · intro h k hk
    exact (HasJet.unique h (AnalyticAt.hasJet_taylorCoeff hF d) k hk).symm
  · intro hc
    exact (AnalyticAt.hasJet_taylorCoeff hF d).congr_coeff hc

/-- Taylor coefficients of the polynomial function `x + ∑_{i=1}^N c_i z^i`. -/
theorem taylorCoeff_const_add_sum_pow (x : ℂ) (c : ℕ → ℂ) {N k : ℕ} (hk : k ≤ N) :
    taylorCoeff (fun z => x + ∑ i ∈ Finset.Icc 1 N, c i * z ^ i) k = if k = 0 then x else c k := by
  set P : ℂ[X] := C x + ∑ i ∈ Finset.Icc 1 N, C (c i) * X ^ i with hP
  have hF : (fun z => x + ∑ i ∈ Finset.Icc 1 N, c i * z ^ i) = fun z => P.eval z := by
    funext z; simp [hP, Polynomial.eval_finsetSum]
  have han : AnalyticAt ℂ (fun z => P.eval z) 0 := (AnalyticOnNhd.eval_polynomial P) 0 trivial
  rw [hF, (hasJet_iff_taylorCoeff han).mp (hasJet_polynomial P N) k hk]
  simp only [hP, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [Finset.sum_ite_eq]; simp [h0, Finset.mem_Icc]; omega

/-- **Lemma B.1** (p. 25): if `F₁, F₂` are analytic at `0` with the same Taylor coefficients up
to degree `d` and `ψ` is analytic at `F₁(0)`, then `ψ ∘ F₁` and `ψ ∘ F₂` have the same Taylor
coefficients up to degree `d`. -/
theorem lemmaB_1 {F₁ F₂ ψ : ℂ → ℂ} {d : ℕ} (h₁ : AnalyticAt ℂ F₁ 0) (h₂ : AnalyticAt ℂ F₂ 0)
    (h : ∀ k ≤ d, taylorCoeff F₁ k = taylorCoeff F₂ k) (hψ : AnalyticAt ℂ ψ (F₁ 0)) :
    ∀ k ≤ d, taylorCoeff (ψ ∘ F₁) k = taylorCoeff (ψ ∘ F₂) k := by
  have h0 : F₁ 0 = F₂ 0 := by
    have := h 0 (Nat.zero_le d)
    simpa using this
  have hψ₂ : AnalyticAt ℂ ψ (F₂ 0) := h0 ▸ hψ
  have J₁ := AnalyticAt.hasJet_taylorCoeff h₁ d
  have J₂ := (AnalyticAt.hasJet_taylorCoeff h₂ d).congr_coeff fun k hk => (h k hk).symm
  have K₁ := J₁.comp hψ
  have K₂ := J₂.comp hψ₂
  rw [h0] at K₁
  have A₁ : AnalyticAt ℂ (ψ ∘ F₁) 0 := hψ.comp h₁
  have A₂ : AnalyticAt ℂ (ψ ∘ F₂) 0 := hψ₂.comp h₂
  intro k hk
  have e₁ := (hasJet_iff_taylorCoeff A₁).1 K₁ k hk
  have e₂ := (hasJet_iff_taylorCoeff A₂).1 K₂ k hk
  rw [e₁, e₂]

end WL1

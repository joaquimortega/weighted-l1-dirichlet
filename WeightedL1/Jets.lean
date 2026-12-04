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
coefficients of analytic functions, Lemma B.2 (blueprint M04).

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
* `lemmaB_2`: Lemma B.2 of the paper.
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
  sorry

/-- `z ^ n = O(z ^ m)` at `0` when `m ≤ n`. -/
theorem isBigO_pow_pow_of_le {m n : ℕ} (h : m ≤ n) :
    (fun z : ℂ => z ^ n) =O[𝓝 0] fun z => z ^ m := by
  sorry

/-- A polynomial whose coefficients of degree `≤ d` vanish is `O(z^{d+1})` at `0`. -/
theorem isBigO_eval_of_coeff_eq_zero {p : ℂ[X]} {d : ℕ} (hp : ∀ k ≤ d, p.coeff k = 0) :
    (fun z => p.eval z) =O[𝓝 0] fun z => z ^ (d + 1) := by
  sorry

/-- A sum of monomials of degrees `≥ m` is `O(z^m)` at `0`. -/
theorem isBigO_sum_monomial_of_le {s : Finset ℕ} {a : ℕ → ℂ} {m : ℕ} (hs : ∀ k ∈ s, m ≤ k) :
    (fun z => ∑ k ∈ s, a k * z ^ k) =O[𝓝 0] fun z => z ^ m := by
  sorry

/-- A monomial `a z^j` which is `O(z^{j+1})` at `0` vanishes. -/
theorem eq_zero_of_isBigO_monomial {a : ℂ} {j : ℕ}
    (h : (fun z : ℂ => a * z ^ j) =O[𝓝 0] fun z => z ^ (j + 1)) : a = 0 := by
  sorry

/-- A polynomial of degree `≤ d` which is `O(z^{d+1})` at `0` has zero coefficients. -/
theorem eq_zero_of_isBigO_sum {a : ℕ → ℂ} {d : ℕ}
    (h : (fun z => ∑ k ∈ Finset.range (d + 1), a k * z ^ k) =O[𝓝 0] fun z => z ^ (d + 1)) :
    ∀ k ≤ d, a k = 0 := by
  sorry

/-- The product of two jet polynomials agrees to order `d` with the jet polynomial of the product
of the power series. -/
theorem isBigO_jetSum_mul_sub (a b : ℕ → ℂ) (d : ℕ) :
    (fun z => (∑ k ∈ Finset.range (d + 1), a k * z ^ k) *
        (∑ k ∈ Finset.range (d + 1), b k * z ^ k) -
      ∑ k ∈ Finset.range (d + 1),
        PowerSeries.coeff k (PowerSeries.mk a * PowerSeries.mk b) * z ^ k)
      =O[𝓝 0] fun z => z ^ (d + 1) := by
  sorry

/-! ### Basic properties of jets -/

/-- Only the coefficients of degree `≤ d` of a jet matter. -/
theorem HasJet.congr_coeff {F : ℂ → ℂ} {d : ℕ} {c c' : ℕ → ℂ} (h : HasJet F d c)
    (hc : ∀ k ≤ d, c k = c' k) : HasJet F d c' := by
  sorry

/-- Jets only depend on the germ at `0`. -/
theorem HasJet.congr_eventuallyEq {F G : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c)
    (hFG : F =ᶠ[𝓝 0] G) : HasJet G d c := by
  sorry

/-- Functions differing by `O(z^{d+1})` have the same jet of order `d`. -/
theorem HasJet.congr_isBigO {F G : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c)
    (hFG : (fun z => G z - F z) =O[𝓝 0] fun z => z ^ (d + 1)) : HasJet G d c := by
  sorry

/-- The constant term of a jet is the value at `0`. -/
theorem HasJet.apply_zero {F : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c) : F 0 = c 0 := by
  sorry

/-- A jet of order `d` is a jet of every order `d' ≤ d`. -/
theorem HasJet.mono {F : ℂ → ℂ} {d d' : ℕ} {c : ℕ → ℂ} (h : HasJet F d c) (hd : d' ≤ d) :
    HasJet F d' c := by
  sorry

/-- A function with a jet is `F 0 + O(z)` at `0`. -/
theorem HasJet.isBigO_sub_apply_zero {F : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c) :
    (fun z => F z - F 0) =O[𝓝 0] fun z => z := by
  sorry

/-- A function with a jet is continuous at `0`. -/
theorem HasJet.continuousAt {F : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c) :
    ContinuousAt F 0 := by
  sorry

/-- **Uniqueness of jets.** -/
theorem HasJet.unique {F : ℂ → ℂ} {d : ℕ} {c c' : ℕ → ℂ} (h₁ : HasJet F d c)
    (h₂ : HasJet F d c') : ∀ k ≤ d, c k = c' k := by
  sorry

/-! ### Jets of elementary functions -/

/-- The jet of a constant. -/
theorem hasJet_const (a : ℂ) (d : ℕ) :
    HasJet (fun _ => a) d (fun k => if k = 0 then a else 0) := by
  sorry

/-- The jet of the identity. -/
theorem hasJet_id (d : ℕ) : HasJet (fun z => z) d (fun k => if k = 1 then 1 else 0) := by
  sorry

/-- A jet polynomial is its own jet. -/
theorem hasJet_sum_range (c : ℕ → ℂ) (d : ℕ) :
    HasJet (fun z => ∑ k ∈ Finset.range (d + 1), c k * z ^ k) d c := by
  sorry

/-- The jet of a polynomial is given by its coefficients. -/
theorem hasJet_polynomial (p : ℂ[X]) (d : ℕ) :
    HasJet (fun z => p.eval z) d (fun k => p.coeff k) := by
  sorry

/-- The jet of a finite sum of monomials `∑_{i ∈ s} a_i z^i`. -/
theorem hasJet_sum_monomial (s : Finset ℕ) (a : ℕ → ℂ) (d : ℕ) :
    HasJet (fun z => ∑ i ∈ s, a i * z ^ i) d (fun k => if k ∈ s then a k else 0) := by
  sorry

/-! ### The jet calculus -/

/-- The jet of a sum. -/
theorem HasJet.add {F G : ℂ → ℂ} {d : ℕ} {a b : ℕ → ℂ} (hF : HasJet F d a) (hG : HasJet G d b) :
    HasJet (fun z => F z + G z) d (fun k => a k + b k) := by
  sorry

/-- The jet of a difference. -/
theorem HasJet.sub {F G : ℂ → ℂ} {d : ℕ} {a b : ℕ → ℂ} (hF : HasJet F d a) (hG : HasJet G d b) :
    HasJet (fun z => F z - G z) d (fun k => a k - b k) := by
  sorry

/-- The jet of a constant multiple. -/
theorem HasJet.const_mul {F : ℂ → ℂ} {d : ℕ} {c : ℕ → ℂ} (h : HasJet F d c) (a : ℂ) :
    HasJet (fun z => a * F z) d (fun k => a * c k) := by
  sorry

/-- The jet of a finite sum of functions. -/
theorem HasJet.sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {d : ℕ} {c : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, HasJet (F i) d (c i)) :
    HasJet (fun z => ∑ i ∈ s, F i z) d (fun k => ∑ i ∈ s, c i k) := by
  sorry

/-- The jet of a product is the product of the power series of the jets. -/
theorem HasJet.mul {F G : ℂ → ℂ} {d : ℕ} {a b : ℕ → ℂ} (hF : HasJet F d a) (hG : HasJet G d b) :
    HasJet (fun z => F z * G z) d
      (fun k => PowerSeries.coeff k (PowerSeries.mk a * PowerSeries.mk b)) := by
  sorry

/-- The jet of a power. -/
theorem HasJet.pow {F : ℂ → ℂ} {d : ℕ} {a : ℕ → ℂ} (h : HasJet F d a) (r : ℕ) :
    HasJet (fun z => F z ^ r) d (fun k => PowerSeries.coeff k (PowerSeries.mk a ^ r)) := by
  sorry

/-- The jet of `F - b` for a constant `b`, in power series form. -/
theorem HasJet.sub_const {F : ℂ → ℂ} {d : ℕ} {a : ℕ → ℂ} (h : HasJet F d a) (b : ℂ) :
    HasJet (fun z => F z - b) d
      (fun k => PowerSeries.coeff k (PowerSeries.mk a - PowerSeries.C b)) := by
  sorry

/-- The jet of an inverse: if `a 0 ≠ 0` (so `F 0 ≠ 0`), the jet of `F⁻¹` is the inverse power
series. -/
theorem HasJet.inv {F : ℂ → ℂ} {d : ℕ} {a : ℕ → ℂ} (hF : HasJet F d a) (ha : a 0 ≠ 0) :
    HasJet (fun z => (F z)⁻¹) d (fun k => PowerSeries.coeff k (PowerSeries.mk a)⁻¹) := by
  sorry

/-- The jet of a quotient with nonvanishing denominator at `0`. -/
theorem HasJet.div {F G : ℂ → ℂ} {d : ℕ} {a b : ℕ → ℂ} (hF : HasJet F d a) (hG : HasJet G d b)
    (hb : b 0 ≠ 0) :
    HasJet (fun z => F z / G z) d
      (fun k => PowerSeries.coeff k (PowerSeries.mk a * (PowerSeries.mk b)⁻¹)) := by
  sorry

/-- Multiplication by `z` shifts the jet: the jet of `z G(z)` of order `d + 1` is `X · g`. -/
theorem HasJet.mul_X {G : ℂ → ℂ} {d : ℕ} {g : ℕ → ℂ} (h : HasJet G d g) :
    HasJet (fun z => z * G z) (d + 1)
      (fun k => PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk g)) := by
  sorry

/-- Division by `z`: if `z G(z)` has the jet `g` of order `d + 1` and `G` is continuous at `0`,
then `G` has the shifted jet `k ↦ g (k + 1)` of order `d`. -/
theorem HasJet.of_mul_X {G : ℂ → ℂ} {d : ℕ} {g : ℕ → ℂ}
    (h : HasJet (fun z => z * G z) (d + 1) g) (hG : ContinuousAt G 0) :
    HasJet G d (fun k => g (k + 1)) := by
  sorry

/-! ### Composition -/

/-- The jet of `∑_{r ≤ d} c_r (F - a)^r` is `compJet c d (f - a)`. -/
theorem HasJet.compJet_sub {F : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} (h : HasJet F d f) (c : ℕ → ℂ)
    (a : ℂ) :
    HasJet (fun z => ∑ r ∈ Finset.range (d + 1), c r * (F z - a) ^ r) d
      (fun k => PowerSeries.coeff k (compJet c d (PowerSeries.mk f - PowerSeries.C a))) := by
  sorry

/-- **Taylor's formula at `a`** for `ψ` analytic at `a`, with a remainder `w^n Φ(w)`,
`Φ` continuous at `0`. -/
theorem exists_taylor_shift {ψ : ℂ → ℂ} {a : ℂ} (hψ : AnalyticAt ℂ ψ a) (n : ℕ) :
    ∃ Φ : ℂ → ℂ, ContinuousAt Φ 0 ∧ ∀ w, ψ (a + w) =
      ∑ r ∈ Finset.range n, iteratedDeriv r ψ a / r.factorial * w ^ r + w ^ n * Φ w := by
  sorry

/-- The Taylor polynomial of `ψ` at `F 0`, composed with `F`, approximates `ψ ∘ F` to order
`d`. -/
theorem HasJet.isBigO_comp_sub_taylor {F ψ : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} (h : HasJet F d f)
    (hψ : AnalyticAt ℂ ψ (F 0)) :
    (fun z => ψ (F z) - ∑ r ∈ Finset.range (d + 1),
        iteratedDeriv r ψ (F 0) / r.factorial * (F z - F 0) ^ r) =O[𝓝 0]
      fun z => z ^ (d + 1) := by
  sorry

/-- **The jet of a composition.**  If `F` has the jet `f` of order `d` and `ψ` is analytic at
`F 0`, then `ψ ∘ F` has the jet `∑_{r ≤ d} (ψ^{(r)}(F 0) / r!) (f - F 0)^r`. -/
theorem HasJet.comp {F ψ : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} (hF : HasJet F d f)
    (hψ : AnalyticAt ℂ ψ (F 0)) :
    HasJet (fun z => ψ (F z)) d (fun k => PowerSeries.coeff k
      (compJet (fun r => iteratedDeriv r ψ (F 0) / r.factorial) d
        (PowerSeries.mk f - PowerSeries.C (F 0)))) := by
  sorry

/-! ### Taylor coefficients -/

/-- The Taylor coefficient of order `0` is the value at `0`. -/
@[simp]
theorem taylorCoeff_zero (F : ℂ → ℂ) : taylorCoeff F 0 = F 0 := by
  sorry

/-- Taylor coefficients only depend on the germ at `0`. -/
theorem taylorCoeff_congr {F G : ℂ → ℂ} (h : F =ᶠ[𝓝 0] G) (k : ℕ) :
    taylorCoeff F k = taylorCoeff G k := by
  sorry

/-- **Taylor's formula.**  A function analytic at `0` has the jet given by its Taylor
coefficients.  (Call it as `AnalyticAt.hasJet_taylorCoeff hF d`: dot notation does not reach
`WL1.AnalyticAt`.) -/
theorem AnalyticAt.hasJet_taylorCoeff {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (d : ℕ) :
    HasJet F d (taylorCoeff F) := by
  sorry

/-- For `F` analytic at `0`, the jets of `F` are exactly its truncated Taylor series. -/
theorem hasJet_iff_taylorCoeff {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) {d : ℕ} {c : ℕ → ℂ} :
    HasJet F d c ↔ ∀ k ≤ d, taylorCoeff F k = c k := by
  sorry

/-- **Lemma B.2** (p. 26): if `F₁, F₂` are analytic at `0` with the same Taylor coefficients up
to degree `d` and `ψ` is analytic at `F₁(0)`, then `ψ ∘ F₁` and `ψ ∘ F₂` have the same Taylor
coefficients up to degree `d`. -/
theorem lemmaB_2 {F₁ F₂ ψ : ℂ → ℂ} {d : ℕ} (h₁ : AnalyticAt ℂ F₁ 0) (h₂ : AnalyticAt ℂ F₂ 0)
    (h : ∀ k ≤ d, taylorCoeff F₁ k = taylorCoeff F₂ k) (hψ : AnalyticAt ℂ ψ (F₁ 0)) :
    ∀ k ≤ d, taylorCoeff (ψ ∘ F₁) k = taylorCoeff (ψ ∘ F₂) k := by sorry

end WL1

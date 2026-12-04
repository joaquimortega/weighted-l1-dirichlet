/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Toeplitz
public import WeightedL1.Jets
public import WeightedL1.CaratheodoryFejer.Schur

/-!
# M07. The Carathéodory–Fejér theorem

Theorem 4.2 by the Schur algorithm, and Proposition 4.3 (blueprint M07).

Both directions are proved by induction on `d`.  If `|c_0| = 1`, both sides force
`c_k = 0` for `1 ≤ k ≤ d` (maximum modulus, first column of `T_d(c)`).  If `|c_0| < 1`, the Schur
transform moves between level `d + 1` and level `d`: on functions
`F ↦ G₁ = (F − c_0)/(z(1 − c̄_0 F))` (Schwarz's lemma), on matrices
`T_{d+1}(c) ↦ T_d(c')` with `T_{d+1}(0, c') = (T_{d+1}(c) − c_0)(1 − c̄_0 T_{d+1}(c))⁻¹`
(Möbius lemma and shift lemma of M03).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The forward direction: `F ∈ 𝒮 ⇒ ‖T_d(F)‖ ≤ 1` -/

/-- Unimodular case of the forward direction: `F ∈ 𝒮`, `|F(0)| = 1` give `‖T_d(F)‖ = 1`. -/
theorem SchurClass.opNorm_toeplitz_taylorCoeff_of_norm_eq_one {F : ℂ → ℂ} (hF : SchurClass F)
    (h : ‖F 0‖ = 1) (d : ℕ) : opNorm (toeplitz d (taylorCoeff F)) = 1 := by sorry

/-- The forward Schur step: if the forward direction holds at level `d` for every function of
the Schur class, it holds at level `d + 1` for `F ∈ 𝒮` with `|F(0)| < 1`. -/
theorem cf_forward_step {d : ℕ}
    (ih : ∀ G : ℂ → ℂ, SchurClass G → opNorm (toeplitz d (taylorCoeff G)) ≤ 1)
    {F : ℂ → ℂ} (hF : SchurClass F) (hF0 : ‖F 0‖ < 1) :
    opNorm (toeplitz (d + 1) (taylorCoeff F)) ≤ 1 := by sorry

/-- **Carathéodory–Fejér, forward direction**: `F ∈ 𝒮` implies `‖T_d(F)‖ ≤ 1`, where
`T_d(F)` is the Toeplitz matrix of the Taylor coefficients of `F`. -/
theorem SchurClass.opNorm_toeplitz_taylorCoeff_le_one {F : ℂ → ℂ} (hF : SchurClass F)
    (d : ℕ) : opNorm (toeplitz d (taylorCoeff F)) ≤ 1 := by sorry

/-! ### The backward direction: `‖T_d(c)‖ ≤ 1 ⇒ ∃ F ∈ 𝒮` -/

/-- A scalar Toeplitz contraction is realized by a constant. -/
theorem exists_schurClass_const {d : ℕ} {c : ℕ → ℂ} (h : opNorm (toeplitz d c) ≤ 1)
    (hc : ∀ k, 1 ≤ k → k ≤ d → c k = 0) :
    ∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d, taylorCoeff F k = c k := by sorry

/-- The Schur transform of a Toeplitz contraction with `|c_0| < 1` is a Toeplitz contraction of
one size less. -/
theorem opNorm_toeplitz_schurSeries_le_one {d : ℕ} {c : ℕ → ℂ} (hc0 : ‖c 0‖ < 1)
    (h : opNorm (toeplitz (d + 1) c) ≤ 1) :
    opNorm (toeplitz d fun k => PowerSeries.coeff (k + 1) (schurSeries c)) ≤ 1 := by sorry

/-- The inverse Schur step has the prescribed Taylor coefficients: if `G ∈ 𝒮` has the Taylor
coefficients `e_1, …, e_{d+1}` of `schurSeries c`, then `schurInv (c 0) G` has Taylor
coefficients `c_0, …, c_{d+1}`. -/
theorem taylorCoeff_schurInv {d : ℕ} {c : ℕ → ℂ} (hc0 : ‖c 0‖ < 1) {G : ℂ → ℂ}
    (hG : SchurClass G)
    (hGc : ∀ k ≤ d, taylorCoeff G k = PowerSeries.coeff (k + 1) (schurSeries c)) :
    ∀ k ≤ d + 1, taylorCoeff (schurInv (c 0) G) k = c k := by sorry

/-- The backward Schur step. -/
theorem cf_backward_step {d : ℕ}
    (ih : ∀ c' : ℕ → ℂ, opNorm (toeplitz d c') ≤ 1 →
      ∃ G : ℂ → ℂ, SchurClass G ∧ ∀ k ≤ d, taylorCoeff G k = c' k)
    {c : ℕ → ℂ} (hc0 : ‖c 0‖ < 1) (h : opNorm (toeplitz (d + 1) c) ≤ 1) :
    ∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d + 1, taylorCoeff F k = c k := by sorry

/-- **Carathéodory–Fejér, backward direction**. -/
theorem exists_schurClass_of_opNorm_toeplitz_le_one (d : ℕ) {c : ℕ → ℂ}
    (h : opNorm (toeplitz d c) ≤ 1) :
    ∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d, taylorCoeff F k = c k := by sorry

/-! ### Theorem 4.2 and Proposition 4.3 -/

/-- **Theorem 4.2** (Carathéodory–Fejér, p. 5): there is `F ∈ 𝒮` whose Taylor coefficients of
order `≤ d` at `0` are `c_0, …, c_d` if and only if `‖T_d(c)‖ ≤ 1`. -/
theorem theorem4_2 (d : ℕ) (c : ℕ → ℂ) :
    (∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d, taylorCoeff F k = c k) ↔
      opNorm (toeplitz d c) ≤ 1 := by sorry

/-- **Proposition 4.3** (p. 5): if `G ∈ 𝒮` and `|c_j| ≤ φ_j` for its Taylor coefficients `φ_j`,
`j ≤ d` (so that `φ_j ≥ 0`), then some `B ∈ 𝒮` has Taylor coefficients `c_0, …, c_d`. -/
theorem proposition4_3 {G : ℂ → ℂ} (hG : SchurClass G) {d : ℕ} {c : ℕ → ℂ}
    (hc : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ taylorCoeff G k) :
    ∃ B : ℂ → ℂ, SchurClass B ∧ ∀ k ≤ d, taylorCoeff B k = c k := by sorry

/-! ### Strict contractions (for Lemma 7.3) -/

/-- If `‖T_d(c)‖ < 1`, the coefficients `c_0, …, c_d` are realized by an analytic function on
`𝔻` bounded by some `ρ < 1` (take `ρ = (1 + ‖T_d(c)‖)/2` and `B = ρ F` with `F ∈ 𝒮` realizing
`c/ρ`; lines 1021–1035). -/
theorem exists_bounded_of_opNorm_toeplitz_lt_one {d : ℕ} {c : ℕ → ℂ}
    (h : opNorm (toeplitz d c) < 1) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ ≤ ρ) ∧ ∀ k ≤ d, taylorCoeff B k = c k := by sorry

end WL1

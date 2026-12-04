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
    (h : ‖F 0‖ = 1) (d : ℕ) : opNorm (toeplitz d (taylorCoeff F)) = 1 := by
  rw [opNorm_toeplitz_of_eq_zero (fun k hk1 _ => hF.taylorCoeff_eq_zero_of_norm_eq_one h hk1),
    taylorCoeff_zero, h]

/-- The forward Schur step: if the forward direction holds at level `d` for every function of
the Schur class, it holds at level `d + 1` for `F ∈ 𝒮` with `|F(0)| < 1`. -/
theorem cf_forward_step {d : ℕ}
    (ih : ∀ G : ℂ → ℂ, SchurClass G → opNorm (toeplitz d (taylorCoeff G)) ≤ 1)
    {F : ℂ → ℂ} (hF : SchurClass F) (hF0 : ‖F 0‖ < 1) :
    opNorm (toeplitz (d + 1) (taylorCoeff F)) ≤ 1 := by
  set a := F 0
  set G₁ := dslope (schurMobius (F 0) F) 0
  have hG₁ : SchurClass G₁ := schurClass_dslope_schurMobius hF hF0
  have ih1 := ih G₁ hG₁
  set Ê : PowerSeries ℂ := PowerSeries.X * PowerSeries.mk (taylorCoeff G₁) with hÊ
  have hQ : opNorm (toeplitz (d + 1) fun k => PowerSeries.coeff k Ê) ≤ 1 := by
    rw [opNorm_toeplitz_succ_of_eq_zero (e := fun k => PowerSeries.coeff k Ê)
      (PowerSeries.coeff_zero_X_mul _)]
    simpa only [hÊ, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk] using ih1
  have hev : ∀ᶠ z in 𝓝 0, F z * (1 + conj a * (z * G₁ z)) = z * G₁ z + a :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz => hF.mul_one_add_eq hF0 hz
  have hPQ := coeff_relation_of_eventuallyEq (hF.hasJet (d + 1)) (hG₁.hasJet d) hev
  have := opNorm_toeplitz_mobius_le_one (P := PowerSeries.mk (taylorCoeff F)) (Q := Ê) hF0 hQ hPQ
  simpa only [PowerSeries.coeff_mk] using this

/-- **Carathéodory–Fejér, forward direction**: `F ∈ 𝒮` implies `‖T_d(F)‖ ≤ 1`, where
`T_d(F)` is the Toeplitz matrix of the Taylor coefficients of `F`. -/
theorem SchurClass.opNorm_toeplitz_taylorCoeff_le_one {F : ℂ → ℂ} (hF : SchurClass F)
    (d : ℕ) : opNorm (toeplitz d (taylorCoeff F)) ≤ 1 := by
  induction d generalizing F with
  | zero =>
    rw [opNorm_toeplitz_of_eq_zero (fun k h1 h2 => absurd h2 (by omega)), taylorCoeff_zero]
    exact hF.norm_apply_zero_le_one
  | succ d ih =>
    rcases hF.norm_apply_zero_le_one.lt_or_eq with h | h
    · exact cf_forward_step (fun G hG => ih hG) hF h
    · exact (hF.opNorm_toeplitz_taylorCoeff_of_norm_eq_one h _).le

/-! ### The backward direction: `‖T_d(c)‖ ≤ 1 ⇒ ∃ F ∈ 𝒮` -/

/-- A scalar Toeplitz contraction is realized by a constant. -/
theorem exists_schurClass_const {d : ℕ} {c : ℕ → ℂ} (h : opNorm (toeplitz d c) ≤ 1)
    (hc : ∀ k, 1 ≤ k → k ≤ d → c k = 0) :
    ∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d, taylorCoeff F k = c k := by
  refine ⟨fun _ => c 0, SchurClass.const ((norm_le_opNorm_toeplitz c (Nat.zero_le d)).trans h),
    fun k hk => ?_⟩
  rw [taylorCoeff_const_fun]
  split_ifs with hk0
  · subst hk0; rfl
  · exact (hc k (Nat.one_le_iff_ne_zero.2 hk0) hk).symm

/-- The Schur transform of a Toeplitz contraction with `|c_0| < 1` is a Toeplitz contraction of
one size less. -/
theorem opNorm_toeplitz_schurSeries_le_one {d : ℕ} {c : ℕ → ℂ} (hc0 : ‖c 0‖ < 1)
    (h : opNorm (toeplitz (d + 1) c) ≤ 1) :
    opNorm (toeplitz d fun k => PowerSeries.coeff (k + 1) (schurSeries c)) ≤ 1 := by
  have hE : opNorm (toeplitz (d + 1) fun k => PowerSeries.coeff k (schurSeries c)) ≤ 1 :=
    opNorm_toeplitz_mobius_le_one (P := schurSeries c) (Q := PowerSeries.mk c) (a := -c 0)
      (by rwa [norm_neg]) (by simpa only [PowerSeries.coeff_mk] using h)
      (fun k _ => by rw [schurSeries_mul hc0])
  have he : (fun k => PowerSeries.coeff k (schurSeries c)) 0 = 0 := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_schurSeries]
  rw [opNorm_toeplitz_succ_of_eq_zero he] at hE
  exact hE

/-- The inverse Schur step has the prescribed Taylor coefficients: if `G ∈ 𝒮` has the Taylor
coefficients `e_1, …, e_{d+1}` of `schurSeries c`, then `schurInv (c 0) G` has Taylor
coefficients `c_0, …, c_{d+1}`. -/
theorem taylorCoeff_schurInv {d : ℕ} {c : ℕ → ℂ} (hc0 : ‖c 0‖ < 1) {G : ℂ → ℂ}
    (hG : SchurClass G)
    (hGc : ∀ k ≤ d, taylorCoeff G k = PowerSeries.coeff (k + 1) (schurSeries c)) :
    ∀ k ≤ d + 1, taylorCoeff (schurInv (c 0) G) k = c k := by
  have hF := schurClass_schurInv hG hc0
  have hev : ∀ᶠ z in 𝓝 0, schurInv (c 0) G z * (1 + conj (c 0) * (z * G z)) =
      z * G z + c 0 :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz =>
      schurInv_mul_one_add_eq hG hc0 hz
  have hGj : HasJet G d (fun k => PowerSeries.coeff (k + 1) (schurSeries c)) :=
    (hG.hasJet d).congr_coeff hGc
  have hrel := coeff_relation_of_eventuallyEq (hF.hasJet (d + 1)) hGj hev
  rw [X_mul_mk_coeff_succ_schurSeries] at hrel
  have hS : PowerSeries.constantCoeff (1 + PowerSeries.C (conj (c 0)) * schurSeries c) ≠ 0 := by
    simp [constantCoeff_schurSeries]
  have key := coeff_eq_of_coeff_mul_eq (n := d + 1)
    (P := PowerSeries.mk (taylorCoeff (schurInv (c 0) G)))
    (P' := PowerSeries.mk c) hS (fun k hk => by
      rw [hrel k hk, ← mk_mul_schurSeries hc0]) 
  intro k hk
  simpa only [PowerSeries.coeff_mk] using key k hk

/-- The backward Schur step. -/
theorem cf_backward_step {d : ℕ}
    (ih : ∀ c' : ℕ → ℂ, opNorm (toeplitz d c') ≤ 1 →
      ∃ G : ℂ → ℂ, SchurClass G ∧ ∀ k ≤ d, taylorCoeff G k = c' k)
    {c : ℕ → ℂ} (hc0 : ‖c 0‖ < 1) (h : opNorm (toeplitz (d + 1) c) ≤ 1) :
    ∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d + 1, taylorCoeff F k = c k := by
  obtain ⟨G, hG, hGc⟩ := ih _ (opNorm_toeplitz_schurSeries_le_one hc0 h)
  exact ⟨schurInv (c 0) G, schurClass_schurInv hG hc0, taylorCoeff_schurInv hc0 hG hGc⟩

/-- **Carathéodory–Fejér, backward direction**. -/
theorem exists_schurClass_of_opNorm_toeplitz_le_one (d : ℕ) {c : ℕ → ℂ}
    (h : opNorm (toeplitz d c) ≤ 1) :
    ∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d, taylorCoeff F k = c k := by
  induction d generalizing c with
  | zero => exact exists_schurClass_const h (fun k h1 h2 => absurd h2 (by omega))
  | succ d ih =>
    have h0 := (norm_le_opNorm_toeplitz c (Nat.zero_le _)).trans h
    rcases h0.lt_or_eq with hlt | heq
    · exact cf_backward_step (fun c' hc' => ih hc') hlt h
    · exact exists_schurClass_const h
        (fun k h1 h2 => eq_zero_of_opNorm_toeplitz_le_one h heq h1 h2)

/-! ### Theorem 4.2 and Proposition 4.3 -/

/-- **Theorem 4.2** (Carathéodory–Fejér, p. 5): there is `F ∈ 𝒮` whose Taylor coefficients of
order `≤ d` at `0` are `c_0, …, c_d` if and only if `‖T_d(c)‖ ≤ 1`. -/
theorem theorem4_2 (d : ℕ) (c : ℕ → ℂ) :
    (∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d, taylorCoeff F k = c k) ↔
      opNorm (toeplitz d c) ≤ 1 := by
  constructor
  · rintro ⟨F, hF, hFc⟩
    rw [← opNorm_toeplitz_congr hFc]
    exact hF.opNorm_toeplitz_taylorCoeff_le_one d
  · exact exists_schurClass_of_opNorm_toeplitz_le_one d

/-- **Proposition 4.3** (p. 5): if `G ∈ 𝒮` and `|c_j| ≤ φ_j` for its Taylor coefficients `φ_j`,
`j ≤ d` (so that `φ_j ≥ 0`), then some `B ∈ 𝒮` has Taylor coefficients `c_0, …, c_d`. -/
theorem proposition4_3 {G : ℂ → ℂ} (hG : SchurClass G) {d : ℕ} {c : ℕ → ℂ}
    (hc : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ taylorCoeff G k) :
    ∃ B : ℂ → ℂ, SchurClass B ∧ ∀ k ≤ d, taylorCoeff B k = c k := by
  exact exists_schurClass_of_opNorm_toeplitz_le_one d
    ((opNorm_toeplitz_le_of_norm_le hc).trans (hG.opNorm_toeplitz_taylorCoeff_le_one d))

end WL1

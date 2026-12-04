/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Toeplitz
public import WeightedL1.Jets

/-!
# M07 (part 1). The Schur algorithm: functions and series

The ingredients of the Schur algorithm used to prove the Carathéodory–Fejér theorem:

* Möbius maps of the closed disc and the Schur class `𝒮`: constants, scalar multiples,
  `taylorCoeff` of constants and scalar multiples;
* the unimodular case: `F ∈ 𝒮`, `|F(0)| = 1` forces `F` to be constant (maximum modulus);
* the Schur transform `F ↦ (F − F(0))/(z(1 − conj F(0) F))` (`schurMobius` followed by
  `dslope · 0`, Schwarz's lemma) and its inverse `G ↦ (zG + a)/(1 + ā zG)` (`schurInv`);
* the single bridge to the jet calculus of M04 (`coeff_relation_of_eventuallyEq`): the identity
  `F (1 + ā zG) = zG + a` near `0` becomes an identity of truncated power series;
* the Schur transform of a coefficient sequence, `schurSeries`.

See `blueprint/M07_CaratheodoryFejer.md`, §§1–4.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### Möbius maps of the closed disc

(`one_add_conj_mul_ne_zero`, `one_sub_conj_mul_ne_zero` are in `WeightedL1.Toeplitz.OpNorm`.) -/

/-- `|(w + a)/(1 + ā w)| ≤ 1` for `|a| < 1`, `|w| ≤ 1`. -/
theorem norm_add_div_one_add_conj_mul_le_one {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖(w + a) / (1 + conj a * w)‖ ≤ 1 := by
  have hD := one_add_conj_mul_ne_zero ha hw
  have h := norm_sq_add_conj_mul_sub_norm_sq 1 w a
  simp only [mul_one, norm_one, one_pow] at h
  have h1 : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) ha.le))
      (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hw))
  have h2 : ‖w + a‖ ^ 2 ≤ ‖1 + conj a * w‖ ^ 2 := by
    linarith
  have h3 : ‖w + a‖ ≤ ‖1 + conj a * w‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.2 hD)).2 h3

/-- `|(w - a)/(1 - ā w)| ≤ 1` for `|a| < 1`, `|w| ≤ 1`. -/
theorem norm_sub_div_one_sub_conj_mul_le_one {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖(w - a) / (1 - conj a * w)‖ ≤ 1 := by
  have h : (w - a) / (1 - conj a * w) = (w + -a) / (1 + conj (-a) * w) := by
    rw [map_neg]; ring
  rw [h]
  exact norm_add_div_one_add_conj_mul_le_one (by rwa [norm_neg]) hw

/-! ### The Schur class -/

/-- A function of the Schur class is analytic at `0`. -/
theorem SchurClass.analyticAt {F : ℂ → ℂ} (hF : SchurClass F) : AnalyticAt ℂ F 0 := by
  exact hF.1.analyticAt (ball_mem_nhds 0 one_pos)

/-- `|F(0)| ≤ 1` for `F ∈ 𝒮`. -/
theorem SchurClass.norm_apply_zero_le_one {F : ℂ → ℂ} (hF : SchurClass F) : ‖F 0‖ ≤ 1 := by
  exact hF.2 0 (mem_ball_self one_pos)

/-- Constants of modulus at most `1` are in `𝒮`. -/
theorem SchurClass.const {a : ℂ} (ha : ‖a‖ ≤ 1) : SchurClass fun _ => a := by
  exact ⟨differentiableOn_const a, fun _ _ => ha⟩

/-- `r F ∈ 𝒮` for `F ∈ 𝒮`, `|r| ≤ 1`. -/
theorem SchurClass.const_mul {F : ℂ → ℂ} (hF : SchurClass F) {r : ℂ} (hr : ‖r‖ ≤ 1) :
    SchurClass fun z => r * F z := by
  refine ⟨hF.1.const_mul r, fun z hz => ?_⟩
  rw [norm_mul]
  simpa using mul_le_mul hr (hF.2 z hz) (norm_nonneg _) zero_le_one

/-- `F r ∈ 𝒮` for `F ∈ 𝒮`, `|r| ≤ 1`. -/
theorem SchurClass.mul_const {F : ℂ → ℂ} (hF : SchurClass F) {r : ℂ} (hr : ‖r‖ ≤ 1) :
    SchurClass fun z => F z * r := by
  refine ⟨hF.1.mul_const r, fun z hz => ?_⟩
  rw [norm_mul]
  simpa using mul_le_mul (hF.2 z hz) hr (norm_nonneg _) zero_le_one

/-! ### Taylor coefficients: elementary facts

(`taylorCoeff_zero` and `taylorCoeff_congr` are in `WeightedL1.Jets`, M04.) -/

/-- Taylor coefficients of a constant function. -/
theorem taylorCoeff_const_fun (a : ℂ) (k : ℕ) :
    taylorCoeff (fun _ => a) k = if k = 0 then a else 0 := by
  unfold taylorCoeff
  rw [iteratedDeriv_const]
  split_ifs with h
  · subst h; simp
  · simp

/-- Taylor coefficients of a scalar multiple (no regularity needed). -/
theorem taylorCoeff_const_mul (r : ℂ) (F : ℂ → ℂ) (k : ℕ) :
    taylorCoeff (fun z => r * F z) k = r * taylorCoeff F k := by
  unfold taylorCoeff
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

/-! ### The unimodular case -/

/-- **Maximum modulus**: if `F ∈ 𝒮` and `|F(0)| = 1`, then `F` is constant on `𝔻`. -/
theorem SchurClass.eqOn_of_norm_apply_zero_eq_one {F : ℂ → ℂ} (hF : SchurClass F)
    (h : ‖F 0‖ = 1) : Set.EqOn F (fun _ => F 0) (ball 0 1) := by
  refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball hF.1 (mem_ball_self one_pos) ?_
  intro z hz
  simp only [Set.mem_ofPred_eq, Function.comp_apply, h]
  exact hF.2 z hz

/-- If `F ∈ 𝒮` and `|F(0)| = 1`, all Taylor coefficients of positive order vanish. -/
theorem SchurClass.taylorCoeff_eq_zero_of_norm_eq_one {F : ℂ → ℂ} (hF : SchurClass F)
    (h : ‖F 0‖ = 1) {k : ℕ} (hk : 1 ≤ k) : taylorCoeff F k = 0 := by
  have he : F =ᶠ[𝓝 0] fun _ => F 0 :=
    (hF.eqOn_of_norm_apply_zero_eq_one h).eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)
  rw [taylorCoeff_congr he, taylorCoeff_const_fun]
  simp [show k ≠ 0 by omega]

/-! ### The Schur transform of a function and its inverse -/

/-- The Möbius map moving `a` to `0`, applied to `F`: `(F z - a)/(1 - ā F z)`. -/
def schurMobius (a : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (F z - a) / (1 - conj a * F z)

/-- The inverse Schur step: `(z G z + a)/(1 + ā z G z)`. -/
def schurInv (a : ℂ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z * G z + a) / (1 + conj a * (z * G z))

/-- `schurMobius (F 0) F` vanishes at `0`. -/
theorem schurMobius_apply_zero (F : ℂ → ℂ) : schurMobius (F 0) F 0 = 0 := by
  simp [schurMobius]

/-- `schurMobius a F ∈ 𝒮` for `F ∈ 𝒮`, `|a| < 1`. -/
theorem schurClass_schurMobius {F : ℂ → ℂ} (hF : SchurClass F) {a : ℂ} (ha : ‖a‖ < 1) :
    SchurClass (schurMobius a F) := by
  refine ⟨(hF.1.sub (differentiableOn_const a)).div
    ((differentiableOn_const 1).sub (hF.1.const_mul (conj a)))
    fun z hz => one_sub_conj_mul_ne_zero ha (hF.2 z hz), fun z hz => ?_⟩
  exact norm_sub_div_one_sub_conj_mul_le_one ha (hF.2 z hz)

/-- **Schwarz step**: for `F ∈ 𝒮` with `|F(0)| < 1`, the function
`G₁ = dslope (schurMobius (F 0) F) 0` (so that `schurMobius (F 0) F z = z G₁ z`) is in `𝒮`. -/
theorem schurClass_dslope_schurMobius {F : ℂ → ℂ} (hF : SchurClass F) (hF0 : ‖F 0‖ < 1) :
    SchurClass (dslope (schurMobius (F 0) F) 0) := by
  have hG := schurClass_schurMobius hF hF0
  refine ⟨(differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hG.1, fun z hz => ?_⟩
  have hmaps : Set.MapsTo (schurMobius (F 0) F) (ball 0 1)
      (closedBall (schurMobius (F 0) F 0) 1) := by
    intro w hw
    rw [schurMobius_apply_zero, mem_closedBall_zero_iff]
    exact hG.2 w hw
  simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hG.1 hmaps hz

/-- The relation `F (1 + ā z G₁) = z G₁ + a` on `𝔻`, with `a = F 0` and
`G₁ = dslope (schurMobius (F 0) F) 0`. -/
theorem SchurClass.mul_one_add_eq {F : ℂ → ℂ} (hF : SchurClass F) (hF0 : ‖F 0‖ < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    F z * (1 + conj (F 0) * (z * dslope (schurMobius (F 0) F) 0 z)) =
      z * dslope (schurMobius (F 0) F) 0 z + F 0 := by
  have hzG : z * dslope (schurMobius (F 0) F) 0 z = schurMobius (F 0) F z := by
    have := sub_smul_dslope (schurMobius (F 0) F) 0 z
    rw [schurMobius_apply_zero, sub_zero, sub_zero, smul_eq_mul] at this
    exact this
  have hD : 1 - conj (F 0) * F z ≠ 0 := one_sub_conj_mul_ne_zero hF0 (hF.2 z hz)
  rw [hzG]; unfold schurMobius
  rw [div_eq_mul_inv]
  linear_combination (-(F z - F 0)) * mul_inv_cancel₀ hD

/-- `schurInv a G ∈ 𝒮` for `G ∈ 𝒮`, `|a| < 1`. -/
theorem schurClass_schurInv {G : ℂ → ℂ} (hG : SchurClass G) {a : ℂ} (ha : ‖a‖ < 1) :
    SchurClass (schurInv a G) := by
  have hw : ∀ z ∈ ball (0 : ℂ) 1, ‖z * G z‖ ≤ 1 := fun z hz => by
    rw [norm_mul]
    simpa using mul_le_mul (mem_ball_zero_iff.1 hz).le (hG.2 z hz) (norm_nonneg _) zero_le_one
  refine ⟨(differentiableOn_id.mul hG.1 |>.add (differentiableOn_const a)).div
    ((differentiableOn_const 1).add ((differentiableOn_id.mul hG.1).const_mul (conj a)))
    fun z hz => one_add_conj_mul_ne_zero ha (hw z hz), fun z hz => ?_⟩
  exact norm_add_div_one_add_conj_mul_le_one ha (hw z hz)

/-- The relation `F (1 + ā z G) = z G + a` on `𝔻` for `F = schurInv a G`. -/
theorem schurInv_mul_one_add_eq {G : ℂ → ℂ} (hG : SchurClass G) {a : ℂ} (ha : ‖a‖ < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    schurInv a G z * (1 + conj a * (z * G z)) = z * G z + a := by
  have hw : ‖z * G z‖ ≤ 1 := by
    rw [norm_mul]
    simpa using mul_le_mul (mem_ball_zero_iff.1 hz).le (hG.2 z hz) (norm_nonneg _) zero_le_one
  unfold schurInv
  exact div_mul_cancel₀ _ (one_add_conj_mul_ne_zero ha hw)

/-! ### Bridge to jets -/

/-- A function of the Schur class has its Taylor coefficients as jet, to every order. -/
theorem SchurClass.hasJet {F : ℂ → ℂ} (hF : SchurClass F) (d : ℕ) :
    HasJet F d (taylorCoeff F) := by
  exact AnalyticAt.hasJet_taylorCoeff hF.analyticAt d

/-- **Jets of the Schur relation**: if `F` has jet `f` to order `d + 1`, `G` has jet `g` to
order `d`, and `F (1 + ā z G) = z G + a` near `0`, then
`f (1 + ā X g) ≡ X g + a` modulo `z^{d+2}` as power series. -/
theorem coeff_relation_of_eventuallyEq {F G : ℂ → ℂ} {a : ℂ} {d : ℕ} {f g : ℕ → ℂ}
    (hF : HasJet F (d + 1) f) (hG : HasJet G d g)
    (h : ∀ᶠ z in 𝓝 0, F z * (1 + conj a * (z * G z)) = z * G z + a) :
    ∀ k ≤ d + 1,
      PowerSeries.coeff k (PowerSeries.mk f *
          (1 + PowerSeries.C (conj a) * (PowerSeries.X * PowerSeries.mk g))) =
        PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk g + PowerSeries.C a) := by
  have h1 := HasJet.mul_X hG
  have h2 : HasJet (fun z => 1 + conj a * (z * G z)) (d + 1) (fun k => PowerSeries.coeff k
      (1 + PowerSeries.C (conj a) * (PowerSeries.X * PowerSeries.mk g))) := by
    refine ((hasJet_const 1 (d + 1)).add (h1.const_mul (conj a))).congr_coeff fun k _ => ?_
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
  have h3 := hF.mul h2
  simp only [mk_coeff] at h3
  have h4 : HasJet (fun z => z * G z + a) (d + 1) (fun k => PowerSeries.coeff k
      (PowerSeries.X * PowerSeries.mk g + PowerSeries.C a)) := by
    refine (h1.add (hasJet_const a (d + 1))).congr_coeff fun k _ => ?_
    rw [map_add, PowerSeries.coeff_C]
  have h3' := h3.congr_eventuallyEq h
  exact h3'.unique h4

/-! ### The Schur transform of a coefficient sequence -/

/-- The Schur transform of the power series `C = ∑ c_k z^k`:
`(C - c_0)(1 - c̄_0 C)⁻¹` (its constant coefficient is `0`). -/
def schurSeries (c : ℕ → ℂ) : PowerSeries ℂ :=
  (PowerSeries.mk c - PowerSeries.C (c 0)) *
    (1 - PowerSeries.C (conj (c 0)) * PowerSeries.mk c)⁻¹

/-- The constant coefficient of `schurSeries c` is `0`. -/
theorem constantCoeff_schurSeries (c : ℕ → ℂ) :
    PowerSeries.constantCoeff (schurSeries c) = 0 := by
  simp [schurSeries]

/-- `schurSeries c = X · ∑_k e_{k+1} z^k`. -/
theorem X_mul_mk_coeff_succ_schurSeries (c : ℕ → ℂ) :
    PowerSeries.X * PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) (schurSeries c)) =
      schurSeries c := by
  conv_rhs => rw [PowerSeries.eq_X_mul_shift_add_const (schurSeries c)]
  rw [constantCoeff_schurSeries, map_zero, add_zero]

/-- `E (1 - c̄_0 C) = C - c_0` for `E = schurSeries c`, written as a Möbius relation with
parameter `-c_0`. -/
theorem schurSeries_mul {c : ℕ → ℂ} (hc : ‖c 0‖ < 1) :
    schurSeries c * (1 + PowerSeries.C (conj (-c 0)) * PowerSeries.mk c) =
      PowerSeries.mk c + PowerSeries.C (-c 0) := by
  set S := 1 - PowerSeries.C (conj (c 0)) * PowerSeries.mk c with hSdef
  have hS : PowerSeries.constantCoeff S ≠ 0 := by
    simp only [S, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_mk, Complex.conj_mul']
    have h2 : ‖c 0‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hc two_ne_zero
    rw [sub_ne_zero]; intro h; have := congrArg Complex.re h
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at this; linarith
  have h2 : 1 + PowerSeries.C (conj (-c 0)) * PowerSeries.mk c = S := by
    rw [hSdef, map_neg, map_neg, neg_mul, ← sub_eq_add_neg]
  rw [h2, schurSeries, mul_assoc, PowerSeries.inv_mul_cancel S hS, mul_one, map_neg,
    sub_eq_add_neg]

/-- The inverse relation `C (1 + c̄_0 E) = E + c_0` for `E = schurSeries c`. -/
theorem mk_mul_schurSeries {c : ℕ → ℂ} (hc : ‖c 0‖ < 1) :
    PowerSeries.mk c * (1 + PowerSeries.C (conj (c 0)) * schurSeries c) =
      schurSeries c + PowerSeries.C (c 0) := by
  have h := schurSeries_mul hc
  simp only [map_neg] at h
  linear_combination (-1 : PowerSeries ℂ) * h

end WL1

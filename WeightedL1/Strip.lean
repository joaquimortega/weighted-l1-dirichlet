/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Defs

/-!
# M05. The strip and the disc

Complex `tan` and `arctan` between the strip `|Re w| < 1` (rescaled) and the unit disc;
Lemma B.1 (blueprint M05).

Mathlib defines `Complex.arctan z = -I/2 · log((1 + zI)/(1 - zI))` and proves `Complex.tan_arctan`
and `Complex.arctan_tan`, but not the analyticity of `arctan`.  Here: `|tan w| < 1` for
`|Re w| < π/4`, `|Re arctan z| < π/4` for `|z| < 1`, analyticity of `arctan` on the unit disc,
Lemma B.1, and the two composition statements used in §4 and §7 (`tan_comp_of_abs_re_lt`,
`arctan_comp_of_norm_lt`).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The tangent on vertical strips -/

/-- `cos w ≠ 0` on the strip `|Re w| < π/2`. -/
theorem cos_ne_zero_of_abs_re_lt {w : ℂ} (hw : |w.re| < π / 2) : Complex.cos w ≠ 0 := by
  sorry

/-- `arctan ∘ tan` is the identity on the strip `|Re w| < π/2`. -/
theorem arctan_tan_eq {w : ℂ} (hw : |w.re| < π / 2) : Complex.arctan (Complex.tan w) = w := by
  sorry

/-- `|cos w|² - |sin w|² = cos (2 Re w)`. -/
theorem norm_cos_sq_sub_norm_sin_sq (w : ℂ) :
    ‖Complex.cos w‖ ^ 2 - ‖Complex.sin w‖ ^ 2 = Real.cos (2 * w.re) := by
  sorry

/-- `|tan w| < 1` on the strip `|Re w| < π/4`. -/
theorem norm_tan_lt_one {w : ℂ} (hw : |w.re| < π / 4) : ‖Complex.tan w‖ < 1 := by
  sorry

/-! ### The arctangent on the unit disc -/

/-- `1 - zI ≠ 0` on the unit disc. -/
theorem one_sub_mul_I_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z * I ≠ 0 := by
  sorry

/-- The Cayley transform `(1 + zI)/(1 - zI)` maps the unit disc into the right half-plane. -/
theorem re_cayley_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ((1 + z * I) / (1 - z * I)).re := by
  sorry

/-- `Re arctan z = arg((1 + zI)/(1 - zI)) / 2`. -/
theorem re_arctan (z : ℂ) :
    (Complex.arctan z).re = Complex.arg ((1 + z * I) / (1 - z * I)) / 2 := by
  sorry

/-- `|Re arctan z| < π/4` on the unit disc. -/
theorem abs_re_arctan_lt {z : ℂ} (hz : ‖z‖ < 1) : |(Complex.arctan z).re| < π / 4 := by
  sorry

/-- `arctan` is complex differentiable on the unit disc. -/
theorem differentiableAt_arctan {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ Complex.arctan z := by
  sorry

/-- `arctan` is analytic (complex differentiable) on the unit disc. -/
theorem differentiableOn_arctan_ball : DifferentiableOn ℂ Complex.arctan (Metric.ball 0 1) := by
  sorry

/-- `arctan` is analytic at every point of the unit disc (for `HasJet.comp` and `lemmaB_2` with
`ψ = arctan`). -/
theorem analyticAt_arctan {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ Complex.arctan z := by
  sorry

/-- `tan ∘ arctan` is the identity on the unit disc. -/
theorem tan_arctan_eq {z : ℂ} (hz : ‖z‖ < 1) : Complex.tan (Complex.arctan z) = z := by
  sorry

/-- A uniform bound `|Re arctan z| ≤ M < π/4` on the closed disc `|z| ≤ ρ`, `ρ < 1`. -/
theorem exists_abs_re_arctan_le {ρ : ℝ} (hρ : ρ < 1) :
    ∃ M < π / 4, ∀ z : ℂ, ‖z‖ ≤ ρ → |(Complex.arctan z).re| ≤ M := by
  sorry

/-! ### Lemma B.1 -/

/-- `Re (π w / 4) = π Re w / 4`. -/
theorem re_pi_mul_div_four (w : ℂ) : (↑π * w / 4).re = π * w.re / 4 := by
  sorry

/-- `Re (π/4 · w) = π/4 · Re w`. -/
theorem re_pi_div_four_mul (w : ℂ) : (↑π / 4 * w).re = π / 4 * w.re := by
  sorry

/-- `Re ((4/π) z) = (4/π) Re z`. -/
theorem re_four_div_pi_mul (z : ℂ) : (4 / ↑π * z).re = 4 / π * z.re := by
  sorry

/-- **Lemma B.1** (p. 25): `Φ(w) = tan(πw/4)` is analytic on the strip `A = {|Re w| < 1}` and
maps it bijectively onto `𝔻`, with inverse `Φ⁻¹(z) = (4/π) arctan z` (principal branch),
analytic on `𝔻`. -/
theorem lemmaB_1 :
    DifferentiableOn ℂ (fun w => Complex.tan (↑π * w / 4)) strip ∧
      Set.BijOn (fun w => Complex.tan (↑π * w / 4)) strip (Metric.ball 0 1) ∧
      DifferentiableOn ℂ (fun z => 4 / ↑π * Complex.arctan z) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, 4 / ↑π * Complex.arctan z ∈ strip ∧
        Complex.tan (↑π * (4 / ↑π * Complex.arctan z) / 4) = z := by sorry

/-! ### Compositions -/

/-- If `H` is analytic on `U` with `|Re H| < 1` there, then `tan(π/4 · H)` is analytic on `U`
with modulus `< 1` there (used for `G = Φ ∘ H_*` in Lemma 4.5 and in Lemma 7.3). -/
theorem tan_comp_of_abs_re_lt {U : Set ℂ} {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (hre : ∀ z ∈ U, |(H z).re| < 1) :
    DifferentiableOn ℂ (fun z => Complex.tan (↑π / 4 * H z)) U ∧
      ∀ z ∈ U, ‖Complex.tan (↑π / 4 * H z)‖ < 1 := by
  sorry

/-- If `B` is analytic on `U` with `|B| < 1` there, then `(4/π) arctan B` is analytic on `U` with
`|Re| < 1` there, and `tan(π/4 · (4/π) arctan B) = B` (used for `H = Φ⁻¹ ∘ B` in
Proposition 4.4). -/
theorem arctan_comp_of_norm_lt {U : Set ℂ} {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B U)
    (hn : ∀ z ∈ U, ‖B z‖ < 1) :
    DifferentiableOn ℂ (fun z => 4 / ↑π * Complex.arctan (B z)) U ∧
      (∀ z ∈ U, |(4 / ↑π * Complex.arctan (B z)).re| < 1) ∧
      ∀ z ∈ U, Complex.tan (↑π / 4 * (4 / ↑π * Complex.arctan (B z))) = B z := by
  sorry

end WL1

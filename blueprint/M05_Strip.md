# M05 — The strip and the disc (`WeightedL1/Strip.lean`)

**Paper.** Lemma B.1 (p. 25, TeX 1709–1768); used in Lemma 4.5 (3)–(4) (TeX 440–442), the proof
of Proposition 4.4 (TeX 502–526), Lemma 7.3 (TeX ~989–1078, the bound `M_ρ < 1`).

**Depends on.** M00 (`Defs.lean`: `strip`).  Mathlib only otherwise.

**Provides** (README §5 names in bold; all in namespace `WL1`):

| name | content |
|---|---|
| `cos_ne_zero_of_abs_re_lt` | `|Re w| < π/2 → cos w ≠ 0` |
| **`arctan_tan_eq`** | `|Re w| < π/2 → arctan (tan w) = w` |
| `norm_cos_sq_sub_norm_sin_sq` | `‖cos w‖² − ‖sin w‖² = cos (2 Re w)` |
| **`norm_tan_lt_one`** | `|Re w| < π/4 → ‖tan w‖ < 1` |
| `one_sub_mul_I_ne_zero`, `re_cayley_pos`, `re_arctan` | the Cayley transform `(1 + zI)/(1 − zI)` |
| **`abs_re_arctan_lt`** | `‖z‖ < 1 → |Re arctan z| < π/4` |
| `differentiableAt_arctan`, **`differentiableOn_arctan_ball`** | `arctan` is holomorphic on `𝔻` |
| `tan_arctan_eq` | `‖z‖ < 1 → tan (arctan z) = z` |
| **`exists_abs_re_arctan_le`** | `ρ < 1 → ∃ M < π/4, ∀ z, ‖z‖ ≤ ρ → |Re arctan z| ≤ M` |
| `re_pi_mul_div_four`, `re_pi_div_four_mul`, `re_four_div_pi_mul` | real parts of real multiples |
| **`lemmaB_1`** | pinned main result |
| `tan_comp_of_abs_re_lt` | `H` holomorphic on `U`, `|Re H| < 1` ⇒ `tan(π/4 · H)` holomorphic, `‖·‖ < 1` |
| `arctan_comp_of_norm_lt` | `B` holomorphic on `U`, `‖B‖ < 1` ⇒ `(4/π) arctan B` holomorphic, `|Re| < 1`, and `tan(π/4 · (4/π) arctan B) = B` |

**Usage notes.**  Statements write `Complex.tan`, `Complex.arctan` explicitly (the file opens both
`Complex` and `Real`).  The pinned `lemmaB_1` uses the shape `↑π * w / 4`, while Lemma 7.3 and
the Herglotz module use `↑π / 4 * H z`; the two composition lemmas are stated in the latter
shape.  For `U = Metric.ball 0 1` they give `SchurClass (fun z => Complex.tan (↑π / 4 * H z))`
directly (`⟨h.1, fun z hz => (h.2 z hz).le⟩`).  For Proposition 4.4, `arctan_tan_eq` gives
`arctan (tan (π/4 · h z)) = π/4 · h z` near `0` (where `|Re(π/4 · h)| < π/2`).

## Overview

Mathlib (`Mathlib/Analysis/SpecialFunctions/Complex/Arctan.lean`) defines
`Complex.arctan z = -I / 2 * log ((1 + z * I) / (1 - z * I))` and proves
`Complex.tan_arctan (h₁ : z ≠ I) (h₂ : z ≠ -I) : tan (arctan z) = z` and
`Complex.arctan_tan (h₀ : z ≠ π / 2) (h₁ : -(π / 2) < z.re) (h₂ : z.re ≤ π / 2) :
arctan (tan z) = z`, but nothing on the derivative of `Complex.arctan`.  We prove:

* `‖tan w‖ < 1` for `|Re w| < π/4`, from the identity `‖cos w‖² − ‖sin w‖² = cos(2 Re w)` (the
  paper uses the equivalent `|tan(u+iv)|² = (cosh 2v − cos 2u)/(cosh 2v + cos 2u)`, TeX 1728);
* `Re arctan z = arg W / 2`, `W = (1 + zI)/(1 − zI)`, `Re W = (1 − ‖z‖²)/‖1 − zI‖² > 0` on `𝔻`, so
  `|Re arctan z| < π/4` (paper: TeX 1750–1762);
* holomorphy of `arctan` on `𝔻` via `DifferentiableAt.clog` (`W ∈ slitPlane` since `Re W > 0`);
* injectivity of `Φ(w) = tan(πw/4)` on the strip from `arctan ∘ tan = id` (instead of the
  periodicity argument of TeX 1764–1766);
* the uniform bound `exists_abs_re_arctan_le` by compactness of the closed disc.

## Detailed proofs

Conventions: `π` is `Real.pi`; `strip = {w | |w.re| < 1}` (`Defs.lean`), so
`w ∈ strip ↔ |w.re| < 1` is `Iff.rfl` (`Set.mem_setOf_eq`).  `mem_ball_zero_iff :
z ∈ ball 0 r ↔ ‖z‖ < r`.  `abs_lt : |a| < b ↔ -b < a ∧ a < b`.

### 1. `cos_ne_zero_of_abs_re_lt`

`Complex.cos_ne_zero_of_arctan_bounds (h₀ : w ≠ ↑π / 2) (h₁ : -(π / 2) < w.re) (h₂ : w.re ≤ π / 2)`
(Mathlib, same file as `arctan_tan`).  `h₁`, `h₂` from `abs_lt.mp hw` (`h₂` via `.le`).  `h₀`:
if `w = ↑π / 2` then `w.re = π / 2` (`congrArg Complex.re`, `simp`: `Complex.div_ofNat_re`,
`Complex.ofReal_re`), contradicting `w.re < π / 2`.

### 2. `arctan_tan_eq`

`Complex.arctan_tan h₀ h₁ h₂` with the same three facts as in §1.

### 3. `norm_cos_sq_sub_norm_sin_sq`

Let `a := w.re`, `b := w.im`.
1. `Complex.sin_eq w : sin w = sin ↑a * cosh ↑b + cos ↑a * sinh ↑b * I` and
   `Complex.cos_eq w : cos w = cos ↑a * cosh ↑b - sin ↑a * sinh ↑b * I`.  Rewrite the right sides
   with `← Complex.ofReal_sin`, `← Complex.ofReal_cos`, `← Complex.ofReal_cosh`,
   `← Complex.ofReal_sinh` and `push_cast` into the form `↑X + ↑Y * I` with real
   `X = Real.sin a * Real.cosh b`, `Y = Real.cos a * Real.sinh b` (for `cos`:
   `X = Real.cos a * Real.cosh b`, `Y = -(Real.sin a * Real.sinh b)`).
2. `Complex.sq_norm : ‖z‖ ^ 2 = normSq z` and `Complex.normSq_add_mul_I (x y : ℝ) :
   normSq (x + y * I) = x ^ 2 + y ^ 2`.
3. The difference is `(cos a cosh b)² + (sin a sinh b)² − (sin a cosh b)² − (cos a sinh b)² =
   (cos² a − sin² a)(cosh² b − sinh² b)`; with `Real.cos_two_mul' : cos (2x) = cos x ^ 2 −
   sin x ^ 2` and `Real.cosh_sq_sub_sinh_sq b : cosh b ^ 2 - sinh b ^ 2 = 1`:
   `rw [Real.cos_two_mul']; linear_combination (Real.cos a ^ 2 - Real.sin a ^ 2) *
   Real.cosh_sq_sub_sinh_sq b` (adjust the sign/factor if `linear_combination` complains; the
   identity is a polynomial identity given those two facts).

### 4. `norm_tan_lt_one`

1. `0 < Real.cos (2 * w.re)`: `Real.cos_pos_of_mem_Ioo ⟨_, _⟩`, since `|2 w.re| < π/2` from `hw`
   (`abs_lt`, `linarith`).
2. By §3, `‖sin w‖ ^ 2 < ‖cos w‖ ^ 2`, hence `‖sin w‖ < ‖cos w‖`
   (`lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h`), and `0 < ‖cos w‖`.
3. `Complex.tan_eq_sin_div_cos`, `norm_div`, `div_lt_one (hpos)`.

### 5. `one_sub_mul_I_ne_zero`

If `1 - z * I = 0` then `z * I = 1` (`sub_eq_zero`), so `‖z‖ = ‖z * I‖ = ‖(1 : ℂ)‖ = 1`
(`norm_mul`, `Complex.norm_I`, `mul_one`, `norm_one`), contradicting `hz`.

### 6. `re_cayley_pos`

Let `x := z.re`, `y := z.im`, `a := 1 + z * I`, `b := 1 - z * I`.
1. `a.re = 1 - y`, `a.im = x`, `b.re = 1 + y`, `b.im = -x` (`simp [Complex.mul_re,
   Complex.mul_im]`; `Complex.I_re = 0`, `Complex.I_im = 1`).
2. `Complex.div_re : (a / b).re = a.re * b.re / normSq b + a.im * b.im / normSq b`, so
   `(a / b).re = (1 - x ^ 2 - y ^ 2) / normSq b` (`← add_div`, `ring_nf`).
3. `0 < normSq b` (`Complex.normSq_pos.mpr (one_sub_mul_I_ne_zero hz)`).
4. `x ^ 2 + y ^ 2 = ‖z‖ ^ 2 < 1` (`Complex.sq_norm`, `Complex.normSq_apply : normSq z =
   z.re * z.re + z.im * z.im`; `hz` and `norm_nonneg` give `‖z‖ ^ 2 < 1` by `nlinarith` or
   `pow_lt_one₀`).  `div_pos`.

### 7. `re_arctan`

`unfold Complex.arctan` (or `rw [Complex.arctan]`); `Complex.mul_re`; `(-I / 2).re = 0`,
`(-I / 2).im = -1/2` (`simp`); `Complex.log_im : (log x).im = x.arg`.  Result
`0 * _ - (-1/2) * arg W = arg W / 2` (`ring`).

### 8. `abs_re_arctan_lt`

`rw [re_arctan, abs_div, abs_two]` (`|(2:ℝ)| = 2`); `Complex.abs_arg_lt_pi_div_two_iff :
|arg z| < π / 2 ↔ 0 < re z ∨ z = 0` with `Or.inl (re_cayley_pos hz)`; `linarith`.

### 9. `differentiableAt_arctan`

`have e : Complex.arctan = fun z => -I / 2 * Complex.log ((1 + z * I) / (1 - z * I)) :=
funext fun _ => rfl`; `rw [e]`.  Then
`((((differentiableAt_const _).add (differentiableAt_id.mul_const I)).div
((differentiableAt_const _).sub (differentiableAt_id.mul_const I)) (one_sub_mul_I_ne_zero hz)).clog
hslit).const_mul (-I / 2)`, where `hslit : (1 + z * I) / (1 - z * I) ∈ slitPlane :=
Complex.mem_slitPlane_iff.mpr (Or.inl (re_cayley_pos hz))`.  Lemmas: `DifferentiableAt.div
(hc) (hd) (hx : d x ≠ 0)`, `DifferentiableAt.clog (h₁ : DifferentiableAt ℂ f x)
(h₂ : f x ∈ slitPlane)`, `DifferentiableAt.const_mul`.  (`fun_prop` with a discharger may also
work; `id`-forms may need `show`.)

### 10. `differentiableOn_arctan_ball`

`fun z hz => (differentiableAt_arctan (mem_ball_zero_iff.mp hz)).differentiableWithinAt`.

### 11. `tan_arctan_eq`

`Complex.tan_arctan h₁ h₂`: if `z = I` then `‖z‖ = ‖I‖ = 1` (`Complex.norm_I`), contradiction;
if `z = -I` then `‖z‖ = 1` (`norm_neg`).

### 12. `exists_abs_re_arctan_le`

Case `ρ < 0`: take `M = 0` (`0 < π / 4` by `Real.pi_pos`); the hypothesis `‖z‖ ≤ ρ < 0` is
impossible (`norm_nonneg`).  Case `0 ≤ ρ`: let `K := closedBall (0 : ℂ) ρ`, `f z := |(arctan z).re|`.
* `K` compact (`isCompact_closedBall`), nonempty (`⟨0, mem_closedBall_self hρ0⟩`).
* `f` continuous on `K`: `(differentiableOn_arctan_ball.mono (closedBall_subset_ball hρ)).continuousOn`
  then `(Complex.continuous_re.comp_continuousOn _).abs` (`ContinuousOn.abs`).
* `IsCompact.exists_isMaxOn hK hne hf : ∃ z₀ ∈ K, IsMaxOn f K z₀`.  Take `M := f z₀`;
  `M < π / 4` by `abs_re_arctan_lt` (`‖z₀‖ ≤ ρ < 1`, `mem_closedBall_zero_iff`); for `‖z‖ ≤ ρ`,
  `f z ≤ M` by `hmax (mem_closedBall_zero_iff.mpr hz)` (`isMaxOn_iff`).

### 13. `re_pi_mul_div_four`, `re_pi_div_four_mul`, `re_four_div_pi_mul`

Write the real factor as a cast: `(↑π / 4 : ℂ) = ((π / 4 : ℝ) : ℂ)` and
`(4 / ↑π : ℂ) = ((4 / π : ℝ) : ℂ)` (`push_cast`), then `Complex.re_ofReal_mul : (↑r * z).re =
r * z.re`.  For `↑π * w / 4`: `Complex.div_ofNat_re` (or `mul_div_right_comm` to reduce to the
previous form) and `Complex.re_ofReal_mul`.  `simp` + `ring` should do all three.

### 14. `lemmaB_1` (pinned)

Auxiliary fact (inline `have`): for `w ∈ strip`, `|(↑π * w / 4).re| < π / 4`: by
`re_pi_mul_div_four`, `abs_div`, `abs_mul`, `abs_of_pos Real.pi_pos`, `abs_of_pos four_pos`:
`π |w.re| / 4 < π / 4` since `|w.re| < 1` and `π > 0` (`nlinarith` / `div_lt_div_of_pos_right`).
Also `π / 4 < π / 2`.  Then the four conjuncts:
1. *Holomorphy on the strip.*  For `w ∈ strip`: `hcos := cos_ne_zero_of_abs_re_lt (…)`;
   `(Complex.differentiableAt_tan.mpr hcos).comp w hin |>.differentiableWithinAt`, with
   `hin : DifferentiableAt ℂ (fun w => ↑π * w / 4) w` (`(differentiableAt_id.const_mul _).div_const
   4` or `fun_prop`).  (`Complex.differentiableAt_tan : DifferentiableAt ℂ tan x ↔ cos x ≠ 0`.)
2. *Bijectivity* (`Set.BijOn f s t` is `MapsTo f s t ∧ InjOn f s ∧ SurjOn f s t`):
   * `MapsTo`: `mem_ball_zero_iff.mpr (norm_tan_lt_one (aux w hw))`.
   * `InjOn`: from `hEq : tan (π w₁/4) = tan (π w₂/4)` apply `congrArg Complex.arctan` and
     `arctan_tan_eq` on both sides (`|Re| < π/4 < π/2`): `↑π * w₁ / 4 = ↑π * w₂ / 4`; cancel
     (`div_left_inj' four_ne_zero`, `mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
     Real.pi_ne_zero)`).
   * `SurjOn`: for `z ∈ ball 0 1`, the witness `4 / ↑π * arctan z` and conjunct 4.
3. *Holomorphy of the inverse*: `differentiableOn_arctan_ball.const_mul (4 / ↑π)`.
4. For `z ∈ ball 0 1` (`hz : ‖z‖ < 1`):
   * membership: `|(4 / ↑π * arctan z).re| = 4/π · |(arctan z).re| < 4/π · π/4 = 1`
     (`re_four_div_pi_mul`, `abs_mul`, `abs_of_pos`, `abs_re_arctan_lt hz`, `field_simp`/`nlinarith`);
   * identity: `↑π * (4 / ↑π * arctan z) / 4 = arctan z` (`field_simp` with
     `(↑π : ℂ) ≠ 0` from `Complex.ofReal_ne_zero.mpr Real.pi_ne_zero`), then `tan_arctan_eq hz`.

### 15. `tan_comp_of_abs_re_lt`

For `z ∈ U`: `|(↑π / 4 * H z).re| = π/4 · |(H z).re| < π/4` (`re_pi_div_four_mul`, `abs_mul`,
`abs_of_pos`), so `cos ≠ 0` (§1, `π/4 < π/2`).  Holomorphy:
`(Complex.differentiableAt_tan.mpr hcos).comp_differentiableWithinAt z ((hH z hz).const_mul _)`
(`DifferentiableAt.comp_differentiableWithinAt`, `DifferentiableWithinAt.const_mul`).
Bound: `norm_tan_lt_one`.

### 16. `arctan_comp_of_norm_lt`

For `z ∈ U` (`hn z hz : ‖B z‖ < 1`):
* holomorphy: `((differentiableAt_arctan (hn z hz)).comp_differentiableWithinAt z (hB z hz)).const_mul
  (4 / ↑π)`;
* `|Re| < 1`: as in §14.4 (membership);
* identity: `↑π / 4 * (4 / ↑π * a) = a` (`field_simp`), then `tan_arctan_eq (hn z hz)`.

## Lean statements

(Verbatim copy of `WeightedL1/Strip.lean` at the scaffold commit; proofs are `sorry`.)

```lean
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
```

## NOTEBOOK candidates

* **N05-1 (G), Lemma B.1, TeX 1745–1766 (p. 25–26).** *Printed:* "`Φ : A → 𝔻` is conformal with
  inverse `Φ⁻¹(z) = Ψ(z) = (4/π) arctan z`" (TeX 1766).  The proof shows analyticity of `Φ`,
  `Φ(A) ⊂ 𝔻`, surjectivity and injectivity, but never that `Ψ` is analytic on `𝔻` (which the
  statement "conformal … with inverse" and its use in Proposition 4.4, TeX 512–516, require).
  *Correct:* `Ψ(z) = (2/(πi)) log W(z)` with `W = (1 + iz)/(1 − iz)` analytic on `𝔻`
  (`1 − iz ≠ 0`) and `Re W > 0` there (TeX 1756), and the principal `log` is analytic on the
  right half-plane; so `Ψ` is analytic on `𝔻`.  *Why:* missing step (one line).  *Status:* M05
  (`differentiableAt_arctan`).
* **N05-2 (G), Lemma B.1 injectivity, TeX 1764–1765.** *Printed:* "`Φ(w₁)=Φ(w₂)`. This implies,
  `w₁ − w₂ = 4k` for `k ∈ ℤ`."  *Correct:* needs: if `cos a, cos b ≠ 0` and `tan a = tan b` then
  `sin(a − b) = sin a cos b − cos a sin b = 0`, hence `a − b ∈ πℤ` (the complex zeros of `sin` are
  real); with `a = πw₁/4`, `b = πw₂/4` this gives `w₁ − w₂ ∈ 4ℤ`.  *Why:* the step from equal
  tangents to `πℤ`-congruence is not stated (and uses that `sin` has only real zeros).
  *Status:* M05 (the formalization uses instead `arctan (tan w) = w` for `|Re w| < π/2`, Mathlib
  `Complex.arctan_tan`: classification S).
* **N05-3 (S), Lemma B.1, TeX 1725.** "The denominator vanishes when `w = 2 + 4k`" uses that all
  complex zeros of `cos` are real (`Complex.cos_eq_zero_iff`); correct but implicit.
  *Status:* M05 (`cos_ne_zero_of_abs_re_lt`).
* **N05-4 (S), `|Φ| < 1`, TeX 1727–1739.** The identity `|tan(u+iv)|² = (cosh 2v − cos 2u)/
  (cosh 2v + cos 2u)` is equivalent to `|cos w|² − |sin w|² = cos(2 Re w)` (with
  `|cos w|² + |sin w|² = cosh(2 Im w)`); the formalization uses the latter, which needs no
  division.  *Status:* M05.

## Requests

* None.  (Tau Ceti `v4.36.0` has no complex `arctan` derivative or strip lemma; its only complex
  arctan file, `TauCeti/Analysis/SpecialFunctions/Complex/Arctan.lean`, concerns real arguments.)

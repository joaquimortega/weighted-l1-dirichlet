# M02 — The weights `β_j(R)` (`WeightedL1/Weights.lean`)

**Owner:** blueprint author A.  **Paper:** definition (1.5) (p. 2, TeX 130–132); Appendix A
(pp. 24–25, TeX 1608–1679: Lemmas A.1, A.2, A.3 and the proofs of A.2, A.3; the December 7
version omits the proof of A.1, which was at TeX 1626–1655 of the November 30 version);
Lemma B.5 (p. 27, TeX 1837–1852).

**Depends on:**
* M00 (`Defs.lean`): `ph`, `l1Norm`, `beta`, `IsRefPoly`, `conjRecip`.
* M01 (`Fourier.lean`): `norm_exp_nat_mul`, `conj_exp_ofReal_mul_I`, `conj_exp_nat_mul`,
  `ph_conj`, `mul_conj_ph`, `norm_ph_le_one`, `ph_mul_of_norm_eq_one`, `measurable_ph`,
  `re_mul_conj_ph`, `intervalIntegrable_of_norm_le`, `integral_comp_two_pi_sub`, `eval_circle`,
  `eval_conj_of_im_coeff`, `ae_eval_circle_ne_zero`, `ofReal_l1Norm`,
  `intervalIntegrable_norm_eval_circle`, `conjRecip_eval_circle`,
  `natDegree_le_of_conjRecip_eq`, `conjRecip_eq_self`, `IsRefPoly.im_coeff`.

**Provides** (namespace `WL1`):
* main results (pinned, verbatim from `comparator/statements.lean`): `lemmaA_1_im`,
  `lemmaA_1_symm`, `lemmaA_1_norm_le`, `lemmaA_2`, `lemmaA_3`, `lemmaB_5`;
* for other modules: `beta_eq_ofReal_re` (`β_j = ↑(Re β_j)` for real coefficients),
  `IsRefPoly.im_beta`, `IsRefPoly.beta_symm`, `abs_re_beta_le_one`, `beta_tsub_eq_conj`
  (`β_{n-j} = conj β_j` for conjugate reciprocal `R`), `conj_beta`, `sum_coeff_mul_beta` (the
  pairing `∑_j a_j β_j(R) = (2π)⁻¹ ∫ p(e^{it}) conj(ph R(e^{it}))` for any `p` of degree `≤ n`),
  `intervalIntegrable_beta_integrand`, `measurable_beta_integrand`;
* helpers of Lemma A.3: `varQuot` (definition), `eval_circle_add_C_mul_X_pow`,
  `slope_l1Norm_eq`, `continuous_varQuot`, `abs_varQuot_le_one`, `tendsto_varQuot`,
  `integral_re_beta_integrand`; helpers of Lemma A.1: `beta_integrand_two_pi_sub`,
  `conj_beta_eq_self`, `conj_ph_eval_circle_of_conjRecip_eq`.

## 1. Overview

`beta R j = (2π : ℂ)⁻¹ ∫₀^{2π} e^{ijt} conj (ph (R(e^{it}))) dt` (Defs), with `ph 0 = 0`, so the
integrand is defined everywhere and bounded by `1`; it is measurable (`measurable_ph`), hence
interval integrable.

* **Lemma A.1.**  (1) *Reality* needs only real coefficients and holds for every `j`: the
  single substitution `t ↦ 2π - t` (no periodicity) maps the integrand of `conj β_j` to that of
  `β_j`, because `e^{i(2π - t)} = conj e^{it}`, `R(conj z) = conj R(z)` and
  `ph(conj w) = conj ph(w)`.  (2) *Symmetry* goes through `conjRecip n R = R` (a palindromic
  real `R` of degree `≤ n`), which gives `conj(ph R(e^{it})) = e^{-int} ph R(e^{it})`, hence
  `β_{n-j} = conj β_j`, and (1).  (3) `|β_j| ≤ 1` holds for every `R` and `j`
  (`norm_integral_le_of_norm_le_const`, no measurability).
* **Lemma A.2** holds for every `R` of degree `≤ n` (complex coefficients): it is the case
  `p = R` of the pairing identity `sum_coeff_mul_beta`, plus `R · conj(ph R) = |R|`.
* **Lemma B.5** via `HasDerivAt.norm_sq` and `HasDerivAt.sqrt` (proof tested, see §2.4).
* **Lemma A.3** holds for every nonzero `R` (complex coefficients) and every `j`, with derivative
  `Re β_j(R)` (pinned form).  Route: `hasDerivAt_iff_tendsto_slope`; the slope at `0` is
  `(2π)⁻¹ ∫ varQuot R j ε t dt` where `varQuot` is the pointwise difference quotient; dominated
  convergence for interval integrals along `𝓝[≠] 0` with the constant bound `1` (reverse
  triangle inequality); pointwise limit by Lemma B.5 at `ε = 0` off the set
  `{t | R(e^{it}) = 0}`, which is countable, hence null (`ae_eval_circle_ne_zero`).  The
  assembly is tested (§2.5); the instance `(𝓝[≠] (0 : ℝ)).IsCountablyGenerated` is found by
  `inferInstance` (`TopologicalSpace.isCountablyGenerated_nhdsWithin`).

No route change relative to the paper except the reflection `t ↦ 2π - t` in Lemma A.1(1)
(relative to the proof of the November 30 version; the December 7 version omits that proof)
(NOTEBOOK M02-1) and the generality (NOTEBOOK M02-2/3/4).

**Hints.**  With `open Complex Real`, write `Complex.exp_add`, `Complex.exp_neg`, … explicitly.
When rewriting with `Complex.exp_int_mul_two_pi_mul_I` the exponent must contain an explicit
integer cast `↑(n : ℤ)`: prove the decomposition in a `have` by `push_cast; ring` and rewrite
with it (see `beta_integrand_two_pi_sub`).  The core `if_pos` and `Set.mem_setOf_eq` are
deprecated in this toolchain (`Set.mem_ofPred_eq`).  **Avoid `congr` between two closed
integrals or sums** with concrete integrands (`∫ … = ∫ …`, `∑ … = ∑ …`): it tries `rfl`,
unfolds the Bochner integrals and can hit the heartbeat limit (a timeout does not mean the
step is false).  Use `congrArg ((2 * π : ℂ)⁻¹ * ·)`, `intervalIntegral.integral_congr fun t _ =>
_`, `Finset.sum_congr rfl fun j _ => _` instead; `congr` is harmless between two `exp`s.  When
`rw [← intervalIntegral.integral_finsetSum …]` cannot infer the summand family
("typeclass instance problem is stuck"), give it explicitly with `(f := fun j t => …)`.

## 2. Proofs

Notation: `e t = exp (↑t * I)`, `B t = exp (↑j * ↑t * I) * conj (ph (R.eval (e t)))` (the
integrand of `beta R j`), so `beta R j = (2π : ℂ)⁻¹ * ∫ t in 0..2π, B t`.

### 2.1 The integrand

**`measurable_beta_integrand R j`.**  `fun_prop` (tested: `measurable_ph` is `@[fun_prop]`,
`Polynomial.continuous`, `Complex.continuous_conj`).

**`intervalIntegrable_beta_integrand R j a b`.**  `intervalIntegrable_of_norm_le
(measurable_beta_integrand R j).aestronglyMeasurable (C := 1) (fun t => _) a b` with
`‖B t‖ = ‖e^{ijt}‖ * ‖conj (ph _)‖ = 1 * ‖ph _‖ ≤ 1` (`norm_mul`, `norm_exp_nat_mul`,
`Complex.norm_conj`, `norm_ph_le_one`).

**`conj_beta R j`.**  Unfold `beta`; `map_mul`; `conj (2π : ℂ)⁻¹ = (2π : ℂ)⁻¹` (`map_inv₀`,
`map_mul`, `map_ofNat`, `Complex.conj_ofReal`); `← intervalIntegral.intervalIntegral_conj` (no
hypotheses); pointwise `conj (B t) = exp (-(↑j * ↑t * I)) * ph (R.eval (e t))` (`map_mul`,
`conj_exp_nat_mul`, `Complex.conj_conj`).

### 2.2 Lemma A.1

**`beta_integrand_two_pi_sub (hR) j t`.**  Tested proof:
```
have e1 : exp (↑(2 * π - t) * I) = conj (exp (↑t * I)) := by
  rw [conj_exp_ofReal_mul_I]
  push_cast
  rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg]
have e2 : exp (-(↑j * ↑(2 * π - t) * I)) = exp (↑j * ↑t * I) := by
  have h : -(↑j * ↑(2 * π - t) * I) = ↑j * ↑t * I + ((-(j : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
rw [e1, e2, eval_conj_of_im_coeff hR, ph_conj]
```
(The point of `h` is to present the exponent with an explicit integer cast `↑(n : ℤ)`, the form
required by `Complex.exp_int_mul_two_pi_mul_I : exp (↑n * (2 * π * I)) = 1`.)

**`conj_beta_eq_self (hR) j`.**  `rw [conj_beta, ← integral_comp_two_pi_sub]`, then
`simp_rw [beta_integrand_two_pi_sub hR j]` (or `congr 1; congr 1; funext t; exact ...`), and the
result is `beta R j` by `rfl`/unfolding `beta`.  Here `integral_comp_two_pi_sub f :
∫ t in 0..2π, f (2π - t) = ∫ t in 0..2π, f t` is applied right-to-left to
`f t = exp (-(↑j * ↑t * I)) * ph (R.eval (e t))`.

**`lemmaA_1_im (hR) j`.**  `Complex.conj_eq_iff_im.mp (conj_beta_eq_self hR j)`.

**`beta_eq_ofReal_re (hR) j`.**  `Complex.ext (by simp) (by simp [lemmaA_1_im hR j])`.

**`conj_ph_eval_circle_of_conjRecip_eq (hc : conjRecip n R = R) t`.**  Let `w = R.eval (e t)`.
From `conjRecip_eval_circle (natDegree_le_of_conjRecip_eq hc) t` and `hc`:
`w = exp (↑n * ↑t * I) * conj w`.  Multiply by `exp (-(↑n * ↑t * I))`
(`← Complex.exp_add`, `neg_add_cancel`, `Complex.exp_zero`): `conj w = exp (-(↑n*↑t*I)) * w`.
Then `conj (ph w) = ph (conj w)` (`(ph_conj w).symm`) `= ph (exp (-(↑n*↑t*I)) * w)`
`= exp (-(↑n*↑t*I)) * ph w` (`ph_mul_of_norm_eq_one`, with `‖exp (-(↑n*↑t*I))‖ = 1` by
`Complex.norm_exp` and `simp`).

**`beta_tsub_eq_conj (hc) (hj : j ≤ n)`.**  Pointwise
`exp (↑(n - j) * ↑t * I) * conj (ph w) = exp (-(↑j * ↑t * I)) * ph w`: rewrite `conj (ph w)` by
the previous lemma, `Nat.cast_sub hj`, `← mul_assoc`, `← Complex.exp_add`, and
`(↑n - ↑j) * ↑t * I + -(↑n * ↑t * I) = -(↑j * ↑t * I)` (`ring`).  Tested proof (`congrArg` and
`integral_congr`, not `congr 1`, which times out here):
```
rw [conj_beta]; unfold beta
refine congrArg ((2 * π : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun t _ => ?_)
rw [conj_ph_eval_circle_of_conjRecip_eq hc, Nat.cast_sub hj, ← mul_assoc, ← Complex.exp_add]
congr 2; ring
```

**`lemmaA_1_symm (hdeg) (hR) (hsymm) (hj)`.**
`(beta_tsub_eq_conj (conjRecip_eq_self hdeg hR hsymm) hj).trans (conj_beta_eq_self hR j)`.
All four hypotheses are used (`hdeg`, `hR`, `hsymm` for `conjRecip n R = R`; `hR` again for
reality; `hj` for the natural subtraction).

**`lemmaA_1_norm_le R j`.**  Unfold `beta`; `norm_mul`; `‖(2π : ℂ)⁻¹‖ = (2π)⁻¹` (`norm_inv`,
`norm_mul`, `Complex.norm_ofNat`, `Complex.norm_real`, `Real.norm_of_nonneg pi_pos.le`);
`intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)` with the pointwise bound of
`intervalIntegrable_beta_integrand` gives `‖∫ B‖ ≤ 1 * |2π - 0|`; `abs_of_pos two_pi_pos`,
`one_mul`, `inv_mul_cancel₀ two_pi_pos.ne'`.  No hypothesis on `R`.

**`abs_re_beta_le_one R j`.**  `(Complex.abs_re_le_norm _).trans (lemmaA_1_norm_le R j)`.

**`IsRefPoly.im_beta (hR) j`.**  `lemmaA_1_im hR.im_coeff j`.

**`IsRefPoly.beta_symm (hR) (hj)`.**  `lemmaA_1_symm hR.natDegree_le hR.im_coeff
hR.coeff_symm hj`.

### 2.3 Lemma A.2

**`sum_coeff_mul_beta (hp : p.natDegree ≤ n) R`.**  Unfold `beta`.
1. `a_j * ((2π)⁻¹ * ∫ B_j) = (2π)⁻¹ * ∫ a_j * B_j t` (pointwise `have`, by
   `intervalIntegral.integral_const_mul` and `ring`), then `← Finset.mul_sum`.
2. `∑_j ∫ a_j B_j = ∫ ∑_j a_j B_j` (`← intervalIntegral.integral_finsetSum`, integrability of
   each term: `(intervalIntegrable_beta_integrand R j 0 (2π)).const_mul (p.coeff j)`; the
   summand family `f` must be given explicitly).
3. Pointwise `∑_j a_j (e^{ijt} conj ph) = (∑_j a_j e^{ijt}) conj ph = p(e^{it}) conj ph`
   (`eval_circle hp t`, `Finset.sum_mul`, `ring`).

Tested proof:
```
unfold beta
have h1 : ∀ j : ℕ, p.coeff j * ((2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
    exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))) = (2 * π : ℂ)⁻¹ *
    ∫ t in (0 : ℝ)..2 * π,
      p.coeff j * (exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))) :=
  fun j => by rw [intervalIntegral.integral_const_mul]; ring
simp_rw [h1, ← Finset.mul_sum]
refine congrArg ((2 * π : ℂ)⁻¹ * ·) ?_
rw [← intervalIntegral.integral_finsetSum (f := fun (j : ℕ) (t : ℝ) => p.coeff j *
  (exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I)))))) fun j _ =>
  (intervalIntegrable_beta_integrand R j 0 (2 * π)).const_mul (p.coeff j)]
refine intervalIntegral.integral_congr fun t _ => ?_
rw [eval_circle hp t, Finset.sum_mul]
refine Finset.sum_congr rfl fun j _ => ?_
ring
```

**`lemmaA_2 (hdeg)`.**  Tested proof: `rw [sum_coeff_mul_beta hdeg R, ofReal_l1Norm]` then
`simp_rw [mul_conj_ph]` (pointwise `R(e t) * conj (ph (R(e t))) = ↑‖R(e t)‖`).

### 2.4 Lemma B.5

**`lemmaB_5 (h : u + ε * v ≠ 0)`.**  Tested proof:
```
have hf : HasDerivAt (fun s : ℝ => u + (s : ℂ) * v) v ε := by
  simpa using ((hasDerivAt_id ε).ofReal_comp.mul_const v).const_add u
have h2 := hf.norm_sq
have h3 := h2.sqrt (by simpa using h)
have hfun : (fun s : ℝ => √(‖u + (s : ℂ) * v‖ ^ 2)) = fun s : ℝ => ‖u + s * v‖ := by
  funext s; exact Real.sqrt_sq (norm_nonneg _)
rw [hfun] at h3
convert h3 using 1
rw [Real.sqrt_sq (norm_nonneg _), Complex.inner]
have : (v * conj (u + ↑ε * v)).re = (v * conj u).re + ε * ‖v‖ ^ 2 := by
  simp only [map_add, map_mul, Complex.conj_ofReal, mul_add]
  rw [Complex.add_re]
  congr 1
  rw [show v * (↑ε * conj v) = ↑ε * (v * conj v) by ring, Complex.mul_conj']
  norm_cast
rw [this]; field_simp
```
Ingredients: `HasDerivAt.ofReal_comp` (`Mathlib/Analysis/Complex/RealDeriv.lean`),
`HasDerivAt.norm_sq : HasDerivAt f f' x → HasDerivAt (‖f ·‖ ^ 2) (2 * ⟪f x, f'⟫_ℝ) x`
(`Mathlib/Analysis/InnerProductSpace/Calculus.lean`), `HasDerivAt.sqrt (hf) (hx : f x ≠ 0) :
HasDerivAt (fun y => √(f y)) (f' / (2 * √(f x))) x`, `Real.sqrt_sq`,
`Complex.inner w z : ⟪w, z⟫_ℝ = (z * conj w).re`, `Complex.mul_conj' : z * conj z = ↑‖z‖ ^ 2`.
Mathematically: `|u + sv|² = |u|² + 2s Re(v ū) + s²|v|²`, whose derivative at `ε` is
`2(Re(v ū) + ε|v|²)`, divided by `2|u + εv|`.

### 2.5 Lemma A.3

**`varQuot R j ε t`** (definition) `= ε⁻¹ * (‖R(e t) + ↑ε * e^{ijt}‖ - ‖R(e t)‖)`; at `ε = 0`
it is `0` (`inv_zero`, `zero_mul`), matching `slope f 0 0 = 0`.

**`eval_circle_add_C_mul_X_pow R j ε t`.**  `simp [eval_add, eval_mul, eval_C, eval_pow,
eval_X]`, then `exp (↑t * I) ^ j = exp (↑j * ↑t * I)` (`← Complex.exp_nat_mul`, `mul_assoc`).

**`slope_l1Norm_eq R j ε`.**  `slope_def_field f a b : slope f a b = (f b - f a) / (b - a)`;
`f 0 = l1Norm R`.  Unfold `l1Norm`, rewrite the evaluation with `eval_circle_add_C_mul_X_pow`;
`(2π)⁻¹ A - (2π)⁻¹ B = (2π)⁻¹ (A - B)`, `A - B = ∫ (… - …)` (`intervalIntegral.integral_sub`;
the first integrand is continuous, the second is `intervalIntegrable_norm_eval_circle`), and the
division by `ε` moves inside.  Tested proof (from the referee's test, re-run here):
```
rw [slope_def_field]
simp only [Complex.ofReal_zero, map_zero, zero_mul, add_zero, sub_zero]
unfold l1Norm varQuot
simp_rw [eval_circle_add_C_mul_X_pow R j (_ : ℂ)]
rw [← mul_sub, ← intervalIntegral.integral_sub (by
    apply Continuous.intervalIntegrable; fun_prop) (intervalIntegrable_norm_eval_circle R _ _),
  div_eq_inv_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
  ← intervalIntegral.integral_const_mul]
congr 1; funext t; ring
```

**`continuous_varQuot R j ε`.**  `unfold varQuot; fun_prop` (tested in this exact form).

**`abs_varQuot_le_one R j ε t`.**  If `ε = 0`: `varQuot = 0` (`simp [varQuot]`).  Otherwise
`|ε⁻¹ * x| = |ε|⁻¹ * |x|` (`abs_mul`, `abs_inv`) and, with `u = R(e t)`, `v = e^{ijt}`,
`|‖u + εv‖ - ‖u‖| ≤ ‖(u + εv) - u‖ = ‖εv‖ = |ε|` (`abs_norm_sub_norm_le`, `add_sub_cancel_left`,
`norm_mul`, `Complex.norm_real`, `Real.norm_eq_abs`, `norm_exp_nat_mul`, `mul_one`); hence
`≤ |ε|⁻¹ * |ε| = 1` (`inv_mul_cancel₀ (abs_ne_zero.mpr hε)`, `mul_le_mul_of_nonneg_left`).

**`tendsto_varQuot (ht : R.eval (e t) ≠ 0)`.**  Apply `lemmaB_5 (u := R.eval (e t))
(v := exp (↑j * ↑t * I)) (ε := 0)` with hypothesis `by simpa using ht`; its value simplifies
(`Complex.ofReal_zero`, `zero_mul`, `add_zero`) to `(v * conj u).re / ‖u‖`, which equals
`(v * conj (ph u)).re` by `(re_mul_conj_ph v u).symm`.  `hasDerivAt_iff_tendsto_slope.mp`
gives `Tendsto (slope g 0) (𝓝[≠] 0) (𝓝 _)` for `g s = ‖u + ↑s * v‖`, and
`slope g 0 = fun ε => varQuot R j ε t` (`funext`, `slope_def_field`, `sub_zero`,
`div_eq_inv_mul`, `Complex.ofReal_zero`, `zero_mul`, `add_zero`).

**`integral_re_beta_integrand R j`.**  `intervalIntegral.intervalIntegral_re
(intervalIntegrable_beta_integrand R j 0 (2π))` gives `∫ RCLike.re (B t) = RCLike.re (∫ B)`
(`RCLike.re_to_complex` to see `Complex.re`).  Then `(beta R j).re = ((2π : ℂ)⁻¹ * ∫ B).re =
(2π)⁻¹ * (∫ B).re` (`(2π : ℂ)⁻¹ = ↑((2π)⁻¹)` by `push_cast`, `Complex.re_ofReal_mul`).

**`lemmaA_3 (hR : R ≠ 0) j`.**  Tested proof (compiles against the scaffold):
```
rw [hasDerivAt_iff_tendsto_slope, funext (slope_l1Norm_eq R j), ← integral_re_beta_integrand]
refine Tendsto.const_mul _ ?_
refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  (Eventually.of_forall fun ε => (continuous_varQuot R j ε).aestronglyMeasurable)
  (Eventually.of_forall fun ε => ae_of_all _ fun t _ => ?_) intervalIntegrable_const ?_
· rw [Real.norm_eq_abs]; exact abs_varQuot_le_one R j ε t
· filter_upwards [ae_eval_circle_ne_zero hR] with t ht _ using tendsto_varQuot ht
```
(`intervalIntegral.tendsto_integral_filter_of_dominated_convergence {l} [l.IsCountablyGenerated]
(bound) (hF_meas : ∀ᶠ n in l, AEStronglyMeasurable (F n) (μ.restrict (Ι a b)))
(h_bound : ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ Ι a b → ‖F n x‖ ≤ bound x)
(bound_integrable : IntervalIntegrable bound μ a b)
(h_lim : ∀ᵐ x ∂μ, x ∈ Ι a b → Tendsto (fun n => F n x) l (𝓝 (f x)))`.)  The hypothesis `hR`
is used only for the a.e. convergence; it is necessary (for `R = 0` the function is `|ε|`).

## 3. Lean statements

Generated from the final Lean files by `scripts/sync_blueprint_statements.py`; proofs are elided (`:= …`).

### `WeightedL1/Weights.lean`

```lean
/-- The integrand `t ↦ e^{ijt} conj (ph (R(e^{it})))` of `β_j(R)` is measurable. -/
theorem measurable_beta_integrand (R : ℂ[X]) (j : ℕ) :
    Measurable fun t : ℝ => exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I)))) := …

/-- The integrand of `β_j(R)` is interval integrable (it is measurable and bounded by `1`). -/
theorem intervalIntegrable_beta_integrand (R : ℂ[X]) (j : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I)))))
      volume a b := …

/-- `conj β_j(R) = (2π)⁻¹ ∫₀^{2π} e^{-ijt} ph (R(e^{it})) dt`. -/
theorem conj_beta (R : ℂ[X]) (j : ℕ) :
    conj (beta R j) =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, exp (-(↑j * ↑t * I)) * ph (R.eval (exp (↑t * I))) := …

/-- The reflection `t ↦ 2π - t` turns the integrand of `conj β_j(R)` into that of `β_j(R)` when
`R` has real coefficients. -/
theorem beta_integrand_two_pi_sub {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) (t : ℝ) :
    exp (-(↑j * ↑(2 * π - t) * I)) * ph (R.eval (exp (↑(2 * π - t) * I))) =
      exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I)))) := …

/-- `conj β_j(R) = β_j(R)` when `R` has real coefficients. -/
theorem conj_beta_eq_self {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) :
    conj (beta R j) = beta R j := …

/-- **Lemma A.1 (1)** (p. 24): the weights of a polynomial with real coefficients are real. -/
theorem lemmaA_1_im {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) :
    (beta R j).im = 0 := …

/-- The weights of a polynomial with real coefficients, as real numbers. -/
theorem beta_eq_ofReal_re {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) :
    beta R j = ((beta R j).re : ℂ) := …

/-- For a conjugate reciprocal `R`, `conj (ph (R(e^{it}))) = e^{-int} ph (R(e^{it}))`. -/
theorem conj_ph_eval_circle_of_conjRecip_eq {n : ℕ} {R : ℂ[X]} (hc : conjRecip n R = R)
    (t : ℝ) :
    conj (ph (R.eval (exp (↑t * I)))) = exp (-(↑n * ↑t * I)) * ph (R.eval (exp (↑t * I))) := …

/-- For a conjugate reciprocal `R`, `β_{n-j}(R) = conj β_j(R)`. -/
theorem beta_tsub_eq_conj {n : ℕ} {R : ℂ[X]} (hc : conjRecip n R = R) {j : ℕ} (hj : j ≤ n) :
    beta R (n - j) = conj (beta R j) := …

/-- **Lemma A.1 (2)** (p. 24): symmetry `β_{n-j}(R) = β_j(R)` for a palindromic polynomial of
degree at most `n` with real coefficients. -/
theorem lemmaA_1_symm {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {j : ℕ}
    (hj : j ≤ n) :
    beta R (n - j) = beta R j := …

/-- **Lemma A.1 (3)** (p. 24): `|β_j(R)| ≤ 1`, so that `β_j(R) ∈ [-1, 1]` by Lemma A.1 (1). -/
theorem lemmaA_1_norm_le (R : ℂ[X]) (j : ℕ) : ‖beta R j‖ ≤ 1 := …

/-- `|Re β_j(R)| ≤ 1`. -/
theorem abs_re_beta_le_one (R : ℂ[X]) (j : ℕ) : |(beta R j).re| ≤ 1 := …

/-- The weights of a reference polynomial are real. -/
theorem IsRefPoly.im_beta {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) (j : ℕ) :
    (beta R j).im = 0 := …

/-- The weights of a reference polynomial are symmetric: `β_{n-j}(R) = β_j(R)`. -/
theorem IsRefPoly.beta_symm {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) {j : ℕ} (hj : j ≤ n) :
    beta R (n - j) = beta R j := …

/-- The pairing identity: for `p` of degree at most `n`,
`∑_{j=0}^n a_j β_j(R) = (2π)⁻¹ ∫₀^{2π} p(e^{it}) conj (ph (R(e^{it}))) dt`. -/
theorem sum_coeff_mul_beta {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (R : ℂ[X]) :
    ∑ j ∈ Finset.range (n + 1), p.coeff j * beta R j =
      (2 * π : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..2 * π, p.eval (exp (↑t * I)) * conj (ph (R.eval (exp (↑t * I)))) := …

/-- **Lemma A.2** (p. 24): `‖R‖_{L¹} = ∑_{j=0}^n b_j β_j(R)`. -/
theorem lemmaA_2 {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n) :
    (l1Norm R : ℂ) = ∑ j ∈ Finset.range (n + 1), R.coeff j * beta R j := …

/-- **Lemma B.5** (p. 27): for `u + εv ≠ 0`,
`d/dε |u + εv| = (Re(v conj u) + ε|v|²) / |u + εv|`. -/
theorem lemmaB_5 {u v : ℂ} {ε : ℝ} (h : u + ε * v ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖u + s * v‖) (((v * conj u).re + ε * ‖v‖ ^ 2) / ‖u + ε * v‖) ε := …

/-- The difference quotient `(|R(e^{it}) + ε e^{ijt}| - |R(e^{it})|) / ε` of Lemma A.3
(equal to `0` at `ε = 0`). -/
def varQuot (R : ℂ[X]) (j : ℕ) (ε t : ℝ) : ℝ :=
  ε⁻¹ * (‖R.eval (exp (↑t * I)) + (ε : ℂ) * exp (↑j * ↑t * I)‖ - ‖R.eval (exp (↑t * I))‖)

/-- `(R + ε z^j)(e^{it}) = R(e^{it}) + ε e^{ijt}`. -/
theorem eval_circle_add_C_mul_X_pow (R : ℂ[X]) (j : ℕ) (ε : ℂ) (t : ℝ) :
    (R + C ε * X ^ j).eval (exp ((t : ℂ) * I)) = R.eval (exp (↑t * I)) + ε * exp (↑j * ↑t * I) := …

/-- The slope of `ε ↦ ‖R + ε z^j‖_{L¹}` at `0` is the mean of the difference quotients. -/
theorem slope_l1Norm_eq (R : ℂ[X]) (j : ℕ) (ε : ℝ) :
    slope (fun ε : ℝ => l1Norm (R + C (ε : ℂ) * X ^ j)) 0 ε =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, varQuot R j ε t := …

/-- The difference quotient `t ↦ varQuot R j ε t` is continuous. -/
theorem continuous_varQuot (R : ℂ[X]) (j : ℕ) (ε : ℝ) : Continuous (varQuot R j ε) := …

/-- The difference quotients are bounded by `1` (reverse triangle inequality). -/
theorem abs_varQuot_le_one (R : ℂ[X]) (j : ℕ) (ε t : ℝ) : |varQuot R j ε t| ≤ 1 := …

/-- Pointwise limit of the difference quotients where `R(e^{it}) ≠ 0` (Lemma B.5 at `ε = 0`). -/
theorem tendsto_varQuot {R : ℂ[X]} {j : ℕ} {t : ℝ} (ht : R.eval (exp (↑t * I)) ≠ 0) :
    Tendsto (fun ε => varQuot R j ε t) (𝓝[≠] 0)
      (𝓝 ((exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))).re)) := …

/-- The mean of the real part of the integrand of `β_j(R)` is `Re β_j(R)`. -/
theorem integral_re_beta_integrand (R : ℂ[X]) (j : ℕ) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))).re =
      (beta R j).re := …

/-- **Lemma A.3** (p. 24): `β_j(R)` is the first variation of the `L¹` norm in the direction
`z^j`: `d/dε ‖R + ε z^j‖_{L¹} = β_j(R)` at `ε = 0` (the real part, `β_j(R)` being real when `R`
has real coefficients). -/
theorem lemmaA_3 {R : ℂ[X]} (hR : R ≠ 0) (j : ℕ) :
    HasDerivAt (fun ε : ℝ => l1Norm (R + C (ε : ℂ) * X ^ j)) (beta R j).re 0 := …
```

## 4. NOTEBOOK candidates

- **M02-1 (S).** Lemma A.1(1), proof in the November 30 version (TeX 1626–1634 of that file,
  p. 24; the December 7 version omits the proof, TeX 1611): "By a change of variables and
  periodicity" (`t ↦ -t`, then periodicity to return to `[0, 2π]`).  A single substitution
  `t ↦ 2π - t` suffices (`e^{i(2π - t)} = conj e^{it}`, `e^{-ij(2π - t)} = e^{ijt}`); no
  periodicity is needed (`integral_comp_two_pi_sub`).
- **M02-2 (S).** Lemma A.1 (TeX 1613–1620, p. 24) is stated "for `0 ≤ j ≤ n`" for a reference
  polynomial `R`.  (1) holds for all `j ≥ 0` and every `R` with real coefficients; (3) holds for
  every `R` (complex, even `R = 0` with `ph 0 = 0`) and every `j`; (2) needs only real
  coefficients, `deg R ≤ n` and `b_j = b_{n-j}` (not `b_j ≥ 0`, not `R ≠ 0`).  The pinned
  statements `lemmaA_1_im`, `lemmaA_1_norm_le`, `lemmaA_1_symm` have these minimal hypotheses.
- **M02-3 (S).** Lemma A.2 (TeX 1623–1628, p. 24; proof TeX 1630–1639) holds for every polynomial
  `R` of degree `≤ n` with complex coefficients; more generally
  `∑_{j ≤ n} a_j β_j(R) = (2π)⁻¹ ∫ p(e^{it}) conj(R/|R|)` for every `p` of degree `≤ n`
  (`sum_coeff_mul_beta`).  The proof also interchanges a finite sum with the integral, which
  needs integrability of `e^{ijt} conj(R/|R|)` (measurable, bounded by `1`): routine, not
  mentioned.
- **M02-4 (S).** Lemma A.3 (TeX 1642–1647, p. 24; proof TeX 1649–1679): for every nonzero `R` with
  complex coefficients and every `j ≥ 0`, `d/dε ‖R + εz^j‖_{L¹}|_{ε=0} = Re β_j(R)`; reality of
  `β_j` (used in the last step, TeX 1676–1677) is only needed to drop `Re`.  In Theorem 1.3
  (2) ⇒ (1) (TeX 862–870) only the right derivative at `0` is used.
- **M02-5 (T).** Lemma A.3 (TeX 181 of the November 30 version): "For `0 ≤ j ≤ n` and `ε ∈ ℝ`,
  `d/dε … |_{ε=0}`" — the
  quantifier "`ε ∈ ℝ`" is a dangling bound variable (the claim is about the derivative at
  `ε = 0`).  The December 7 version rephrases the statement ("the derivative with respect to the
  real variable `ε` at `ε = 0` exists", TeX 1643).
- **M02-6 (G, minor).** Lemma A.3, proof (TeX 1671–1676): dominated convergence is applied to
  the family `g_ε`, `ε → 0` (a continuous parameter); this is legitimate (sequential
  characterization, or the filter version for the countably generated filter `𝓝[≠] 0`) but not
  said in the November 30 version (the December 7 version adds "applied along an arbitrary
  sequence `ε_k → 0`", TeX 1673).  The domination `|g_ε| ≤ 1` (TeX 1661–1667) uses `|e^{ijt}| = 1`.

(M02-7 of the first version was rejected by the referee (rv1) and withdrawn: for `R ≠ 0` the
integrand at TeX 1651–1654 of the November 30 version (proof of Lemma A.1 (3), omitted in the
December 7 version) has modulus `1` off a finite set, so the integral is exactly `1`.)

## 5. Requests

- None to `Defs.lean`.
- E (M09/M10), F (M11/M13): the convenience lemmas `IsRefPoly.im_beta`, `IsRefPoly.beta_symm`,
  `beta_eq_ofReal_re`, `abs_re_beta_le_one`, `beta_tsub_eq_conj` and the pairing
  `sum_coeff_mul_beta` are available; e.g. `theorem1_3_eq` follows from `lemmaA_2`,
  `beta_eq_ofReal_re` (with `(R.coeff j).im = 0` from `0 ≤ R.coeff j`, `Complex.nonneg_iff`)
  and `‖b_j‖ = b_j`.
- Tau Ceti: **none** needed for M02.

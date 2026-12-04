# M01 — Circle integrals and polynomials on the circle (`WeightedL1/Fourier.lean`)

**Owner:** blueprint author A.  **Paper:** no single statement; the tools used in §1 (p. 1–2,
TeX 66–80: normalized `L¹` norm, Fourier coefficients), §3 (p. 4, TeX 187–245: (3.1)–(3.3),
the orthogonality computation TeX 227–233), Corollary 4.7 (p. 8–9, TeX 532–585: (4.17) at
TeX 566–579), §5–6 (p. 9–12, TeX 607–790: `‖V‖ = ‖p‖` TeX 663–667, `β_j = σ̂_n(n - 2j)`
TeX 676–683, `p*` on the circle TeX 737), Lemma 7.1 (p. 13–14, TeX 902–966: integrals
of `e^{iqt}` with half-integer `q`), Lemmas 7.5/7.7 (p. 17–21, TeX 1176–1488: shifts
`σ(t + θ)`, "Fourier orthogonality"), proof of Corollary 1.2 (p. 22–23, TeX 1494–1616: `‖p*‖ = ‖p‖` and
continuity of `θ ↦ ‖Q_θ‖` TeX 1538–1550, rotation invariance TeX 1603).

**Depends on:** M00 (`Defs.lean`: `ph`, `l1Norm`, `IsRefPoly`, `conjRecip`, `fourierCoeffR`,
`realTrig`).  Nothing else.

**Provides** (all in namespace `WL1`; README §5 names marked ★):

| group | names |
|---|---|
| exponentials | ★`integral_exp_int_mul`, `integral_exp_nat_mul`, `integral_exp_mul_exp_neg`, `integral_exp_ofReal_mul`, `periodic_exp_ofReal_mul_I`, `periodic_exp_int_mul`, `norm_exp_nat_mul`, `norm_exp_int_mul`, `conj_exp_ofReal_mul_I`, `conj_exp_nat_mul`, `conj_exp_int_mul` |
| phase | `ph_zero`, `norm_ph_le_one`, `norm_ph`, `ph_conj`, `mul_conj_ph`, `norm_mul_ph`, `ph_mul_of_norm_eq_one`, `ph_ofReal`, `measurable_ph` (`@[fun_prop]`), `re_mul_conj_ph` |
| integrals | ★`intervalIntegrable_of_norm_le`, ★`intervalIntegrable_of_abs_le`, ★`intervalIntegrable_ofReal_mul`, `integral_re_const_mul`, ★`abs_integral_mul_le` (the README's "`abs_…_le_l1`"), `integral_comp_add_of_periodic`, `integral_comp_two_pi_sub`, `integral_comp_two_mul_of_periodic` |
| polynomials | ★`eval_circle`, `continuous_eval_circle`, `periodic_eval_circle`, `eval_conj_of_im_coeff`, `coeff_eq_integral`, `countable_setOf_exp_mul_I_eq`, `countable_setOf_eval_circle_eq_zero`, `ae_eval_circle_ne_zero`, ★`eval_comp_rotate` |
| `L¹` norm | `ofReal_l1Norm`, `intervalIntegrable_norm_eval_circle`, ★`l1Norm_nonneg`, `l1Norm_zero`, ★`norm_coeff_le_l1Norm`, ★`l1Norm_pos`, ★`l1Norm_C_mul`, ★`l1Norm_neg`, ★`l1Norm_add_le`, ★`l1Norm_sub_le`, `l1Norm_congr`, ★`l1Norm_comp_rotate`, `l1Norm_eq_of_eval_eq` |
| `conjRecip` | ★`coeff_conjRecip`, ★`natDegree_conjRecip_le`, ★`conjRecip_conjRecip`, `conjRecip_add`, `conjRecip_C_mul`, ★`conjRecip_eval_circle`, ★`l1Norm_conjRecip`, `natDegree_le_of_conjRecip_eq`, `coeff_reflect_of_conjRecip_eq`, `conjRecip_eq_self`, `IsRefPoly.im_coeff`, `IsRefPoly.conjRecip_eq` |
| Fourier coefficients | `fourierCoeffR_zero`, `conj_fourierCoeffR`, ★`fourierCoeffR_neg`, ★`norm_fourierCoeffR_le`, ★`fourierCoeffR_shift`, `fourierCoeffR_const`, `fourierCoeffR_congr_ae`, `fourierCoeffR_neg_fun` |
| `realTrig` | `continuous_realTrig`, `periodic_realTrig`, `ofReal_realTrig`, `realTrig_mul_eq`, ★`integral_realTrig_mul`, `integral_abs_realTrig_pos` |

The coefficient of a rotated polynomial is already in Mathlib:
`Polynomial.comp_C_mul_X_coeff : (p.comp (C r * X)).coeff n = p.coeff n * r ^ n` (simp lemma);
no `WL1` copy is provided.

## 1. Overview

Everything here is elementary Fourier analysis on `[0, 2π]` with the conventions of README §2:
the circle is `t ↦ exp (↑t * I)`, integrals are `∫ t in (0 : ℝ)..2 * π`, normalized by
`(2 * π)⁻¹` (real) or `(2 * π : ℂ)⁻¹` (complex, as in `beta` and `fourierCoeffR`).  The
normal forms of exponentials are those of `Defs.lean`: `exp (↑k * ↑t * I)` and
`exp (-(↑k * ↑t * I))` (with `k : ℕ` or `k : ℤ`), so that users can `rw` with these lemmas.

Design choices (no route changes relative to the paper; the paper uses these facts silently):

* **Minimal hypotheses.**  `fourierCoeffR_neg`, `fourierCoeffR_shift`, `norm_fourierCoeffR_le`,
  `abs_integral_mul_le` need no measurability: the Mathlib lemmas used
  (`intervalIntegral.intervalIntegral_conj`, `intervalIntegral.integral_comp_add_right`,
  `Function.Periodic.intervalIntegral_add_eq`, `intervalIntegral.norm_integral_le_of_norm_le_const`,
  `intervalIntegral.norm_integral_le_of_norm_le`) hold for arbitrary functions (a non-integrable
  function has integral `0`).
* **Orthogonality** (`integral_realTrig_mul`) is stated for an arbitrary
  `IntervalIntegrable σ volume 0 (2 * π)`, so that M08 can apply it to the continuous `U_r` and
  M09/M12/M13 to sign functions (`intervalIntegrable_of_abs_le` converts `Measurable` + bound).
* **Phase API.**  README §5 assigns `ph` lemmas to nobody; M02 needs them and D/E/F will too, so
  they live here.
* **Real frequencies.**  Lemma 7.1 integrates `e^{iqt}`, `q ∈ ½ℤ`, over subintervals
  `[2πk/N, 2π(k+1)/N]`; `integral_exp_ofReal_mul` gives the antiderivative on any interval.

**General hints for implementers.**  With `open Complex Real`, unqualified `exp_add`, `exp_neg`,
`exp_sub` are ambiguous: write `Complex.exp_add` etc.  Casts: `((k : ℕ) : ℤ) : ℂ` is normalized
by `Int.cast_natCast`; `push_cast` turns `↑(a * b)` into `↑a * ↑b`.  `‖exp z‖ = Real.exp z.re`
is `Complex.norm_exp`; after it `simp` computes `re (↑j * ↑t * I) = 0`.  The core `if_pos` is
deprecated in this toolchain: close `ite` goals with `simp [h]`, `split_ifs` or `ite_eq_left`;
likewise `Set.mem_setOf_eq` is deprecated (use `Set.mem_ofPred_eq`, or `simp only` with the
set-builder unfolded), which matters in the two countability lemmas.  **Avoid `congr` between
two closed integrals or sums** (`∫ … = ∫ …`, `∑ … = ∑ …` with concrete integrands): it tries
`rfl`, unfolds the Bochner integrals and can hit the heartbeat limit (a timeout there does
*not* mean the step is false).  Use `congrArg` with an explicit function,
`intervalIntegral.integral_congr fun t _ => _` or `Finset.sum_congr rfl fun k _ => _`
instead; `congr` is fine when the integrands contain free function variables or between two
`exp`s.  The orthogonality lemmas have a **complex** `ite` on the right
(`if k = 0 then (2 * π : ℂ) else 0`), so `mul_ite`, `Finset.sum_ite_eq'` apply directly.
`IntervalIntegrable` is a conjunction of two `IntegrableOn`: the real part of an interval
integrable complex `f` is `⟨hf.1.re, hf.2.re⟩` (`MeasureTheory.Integrable.re`).  Most
measurability/continuity side goals close by `fun_prop` (`measurable_ph` is tagged).

## 2. Proofs

Throughout, `two_pi_pos : 0 < 2 * π` (`Real.two_pi_pos`), and `(2 * π : ℂ)⁻¹ = ↑((2 * π)⁻¹ : ℝ)`
by `push_cast`.  A recurring fact is `‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹`: `norm_inv`, `norm_mul`,
`Complex.norm_ofNat`, `Complex.norm_real`, `Real.norm_of_nonneg pi_pos.le` (tested).

### 2.1 Exponentials

**`periodic_exp_ofReal_mul_I`.**  `exp (↑(t + 2π) * I) = exp (↑t * I + 2π I)`
(`push_cast; ring_nf`) `= exp (↑t * I)` by `Complex.exp_periodic` (`Periodic exp (2 * π * I)`)
or `Complex.exp_add` + `Complex.exp_two_pi_mul_I`.

**`periodic_exp_int_mul k`.**  `↑k * ↑(t + 2π) * I = ↑k * ↑t * I + ↑k * (2 * π * I)`
(`push_cast; ring`), then `Complex.exp_add` and `Complex.exp_int_mul_two_pi_mul_I k`
(`exp (↑n * (2 * π * I)) = 1`, `n : ℤ`).  The exponent must contain an explicit integer cast:
state the decomposition as `have h : _ = _ + ((k : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring`
and `rw [h, …]` (pattern tested in M02 `beta_integrand_two_pi_sub`); do not `push_cast` the
goal itself, which destroys the `↑(n : ℤ)` form.

**`norm_exp_nat_mul`, `norm_exp_int_mul`.**  `rw [Complex.norm_exp]; simp` (the real part of
`↑j * ↑t * I` is `0`).  Alternatively rewrite `↑j * ↑t = ↑((j : ℝ) * t)` and use
`Complex.norm_exp_ofReal_mul_I`.

**`conj_exp_ofReal_mul_I`, `conj_exp_nat_mul`, `conj_exp_int_mul`.**
`← Complex.exp_conj`, `map_neg`, `map_mul`, `Complex.conj_ofReal`, `Complex.conj_I`,
`Complex.conj_natCast` / `map_intCast`, then
`ring_nf`/`neg_mul` to match `-(↑j * ↑t * I)`.  `simp [← Complex.exp_conj]` usually closes it.

**`integral_exp_ofReal_mul (hq : q ≠ 0) a b`.**  Put `c = ↑q * I ≠ 0`
(`mul_ne_zero (Complex.ofReal_ne_zero.mpr hq) I_ne_zero`).  Mathlib's
`integral_exp_mul_complex (hc : c ≠ 0) : ∫ x in a..b, exp (c * ↑x) = (exp (c * ↑b) - exp (c * ↑a)) / c`
gives the result after `↑q * ↑t * I = (↑q * I) * ↑t` (`ring`, inside the integral via
`intervalIntegral.integral_congr` or `simp_rw [mul_right_comm]`).

**`integral_exp_int_mul k`** (right side `if k = 0 then (2 * π : ℂ) else 0`, a complex
`ite`).  Case `k = 0`: the integrand is `exp 0 = 1` and `intervalIntegral.integral_const` gives
`(2π - 0) • 1 = 2π` (`simp`).  Case `k ≠ 0`: `c = ↑k * I ≠ 0`, `integral_exp_mul_complex` gives
`(exp (c * ↑(2π)) - exp (c * 0)) / c`; `c * ↑(2π) = ↑k * (2 * π * I)`, so the first exponential
is `1` by `Complex.exp_int_mul_two_pi_mul_I`, the second is `exp 0 = 1`, difference `0`.  Tested
proof:
```
split_ifs with hk
· subst hk; simp
· have hc : ((k : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
  have := integral_exp_mul_complex (a := 0) (b := 2 * π) hc
  simp_rw [mul_right_comm _ _ I] at this ⊢
  rw [this]
  have h1 : (k : ℂ) * I * ↑(2 * π) = ((k : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
  rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  simp
```

**`integral_exp_nat_mul k`.**  Tested proof:
```
have := integral_exp_int_mul (k : ℤ)
push_cast at this
simpa using this
```

**`integral_exp_mul_exp_neg j k`.**  Tested proof:
```
have h : ∀ t : ℝ, exp (↑j * ↑t * I) * exp (-(↑k * ↑t * I)) = exp (↑(j - k) * ↑t * I) :=
  fun t => by rw [← Complex.exp_add]; push_cast; ring_nf
simp_rw [h, integral_exp_int_mul, sub_eq_zero]
```

### 2.2 The phase

`ph z = z / ↑‖z‖` (Defs).  Facts: `Complex.norm_div`, `Complex.norm_real`, `norm_norm`,
`div_self`, `Complex.ofReal_ne_zero`, `norm_ne_zero_iff`.

* **`ph_zero`**: `simp [ph]`.
* **`norm_ph_le_one z`**: if `z = 0`, `‖ph 0‖ = 0 ≤ 1`; otherwise `norm_ph`.
* **`norm_ph (hz : z ≠ 0)`**: `‖z / ↑‖z‖‖ = ‖z‖ / ‖z‖ = 1` (`div_self (norm_ne_zero_iff.mpr hz)`).
* **`ph_conj z`**: `conj (z / ↑‖z‖) = conj z / ↑‖z‖` (`map_div₀`, `Complex.conj_ofReal`) and
  `‖conj z‖ = ‖z‖` (`Complex.norm_conj`).
* **`mul_conj_ph z`**: `z * conj (z / ↑‖z‖) = (z * conj z) / ↑‖z‖ = ↑‖z‖ ^ 2 / ↑‖z‖ = ↑‖z‖`
  (`Complex.mul_conj'`: `z * conj z = ↑‖z‖ ^ 2`); case `z = 0` separately (`simp`).
* **`norm_mul_ph z`**: `↑‖z‖ * (z / ↑‖z‖) = z` for `z ≠ 0` (`mul_div_cancel₀`); `z = 0` by `simp`.
* **`ph_mul_of_norm_eq_one (hc : ‖c‖ = 1) z`**: `‖c * z‖ = ‖z‖` (`norm_mul`, `hc`, `one_mul`), so
  `c * z / ↑‖z‖ = c * (z / ↑‖z‖)` (`mul_div_assoc`).
* **`ph_ofReal x`**: `‖(x : ℂ)‖ = |x|` (`Complex.norm_real`, `Real.norm_eq_abs`).  Three cases
  (`lt_trichotomy x 0`): `x < 0`: `x / |x| = -1` (`abs_of_neg`, `div_neg_self`-style, or
  `field_simp`), `Real.sign_of_neg`; `x = 0`: both `0` (`Real.sign_zero`); `x > 0`:
  `x / x = 1`, `Real.sign_of_pos`.  Push casts with `push_cast`/`Complex.ofReal_div`.
* **`measurable_ph`** (`@[fun_prop]`): `unfold ph; fun_prop` (tested; uses
  `Measurable.div`, `Complex.measurable_ofReal`, `measurable_norm`).
* **`re_mul_conj_ph v u`**: `conj (ph u) = conj u / ↑‖u‖` (as in `ph_conj`), so
  `v * conj (ph u) = (v * conj u) / ↑‖u‖`, and `Complex.div_ofReal_re` (or `re_ofReal_mul` with
  `↑‖u‖⁻¹`) gives `(v * conj u).re / ‖u‖`.  At `u = 0` both sides are `0`; the algebra is
  uniform because `x / 0 = 0`.

### 2.3 Integrability, bounds and periodic integrals

**`intervalIntegrable_of_norm_le (hf : AEStronglyMeasurable f volume) (h : ∀ t, ‖f t‖ ≤ C) a b`.**
`IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const
(hf.restrict) (ae_of_all _ h)` (`mono_fun' : IntervalIntegrable g μ a b →
AEStronglyMeasurable f (μ.restrict (Ι a b)) → (fun x => ‖f x‖) ≤ᵐ[μ.restrict (Ι a b)] g →
IntervalIntegrable f μ a b`; `AEStronglyMeasurable.restrict` / `.mono_measure
Measure.restrict_le_self`).

**`intervalIntegrable_of_abs_le (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ C) a b`.**  The previous
lemma with `hσm.aestronglyMeasurable` and `Real.norm_eq_abs`.

**`intervalIntegrable_ofReal_mul (hσ : IntervalIntegrable σ volume a b) (hg : Continuous g)`.**
Tested proof (term mode; dot notation `(⟨…⟩ : IntervalIntegrable …).mul_continuousOn` does *not*
work, because the anonymous constructor has type `_ ∧ _`):
```
IntervalIntegrable.mul_continuousOn
  (⟨hσ.1.ofReal, hσ.2.ofReal⟩ : IntervalIntegrable (fun t => (σ t : ℂ)) volume a b)
  hg.continuousOn
```
(`MeasureTheory.Integrable.ofReal`; `IntervalIntegrable.mul_continuousOn :
IntervalIntegrable f μ a b → ContinuousOn g [[a, b]] → IntervalIntegrable (fun x => f x * g x) μ a b`.)

**`integral_re_const_mul (hf) c`.**  `intervalIntegral.intervalIntegral_re (hf.const_mul c)`
gives `∫ RCLike.re (c * f t) = RCLike.re (∫ c * f t)`; `RCLike.re_to_complex` turns `RCLike.re`
into `Complex.re`; then `intervalIntegral.integral_const_mul`.  (`IntervalIntegrable.const_mul`
exists.)

**`abs_integral_mul_le (hab : a ≤ b) (hT) (hσ : ∀ t, |σ t| ≤ M)`.**  Tested proof:
```
rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun t _ => ?_)
  (hT.abs.const_mul M)
rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
exact mul_le_mul_of_nonneg_right (hσ t) (abs_nonneg _)
```
(`intervalIntegral.norm_integral_le_of_norm_le (hab : a ≤ b) (h : ∀ᵐ t ∂μ, t ∈ Ioc a b →
‖f t‖ ≤ g t) (hbound : IntervalIntegrable g μ a b)` needs integrability only of the bound.)
Used with `M = 1` (§3 sketch, Corollary 4.7) and `M = M_ρ < 1` (Lemma 7.3).

**`integral_comp_add_of_periodic (hf : Periodic f (2π)) θ`.**
`intervalIntegral.integral_comp_add_right f θ : ∫ x in 0..2π, f (x + θ) = ∫ x in 0 + θ..2π + θ, f x`;
rewrite `0 + θ = θ`, `2π + θ = θ + 2π` (`add_comm`), then
`hf.intervalIntegral_add_eq θ 0 : ∫ x in θ..θ + 2π, f x = ∫ x in 0..0 + 2π, f x` and `zero_add`.

**`integral_comp_two_pi_sub f`.**  `intervalIntegral.integral_comp_sub_left f (2π) :
∫ x in 0..2π, f (2π - x) = ∫ x in 2π - 2π..2π - 0, f x`; `sub_self`, `sub_zero`.

**`integral_comp_two_mul_of_periodic (hf) (hfi)`.**  Tested proof:
```
rw [intervalIntegral.integral_comp_mul_left f two_ne_zero, mul_zero]
have h := hf.intervalIntegral_add_zsmul_eq 2 0 (hf.intervalIntegrable₀ (by positivity) hfi)
simp only [zero_add] at h
rw [show (2 : ℝ) * (2 * π) = (2 : ℤ) • (2 * π) by simp, h, two_zsmul, ← two_smul ℝ, smul_smul]
norm_num
```
(`Function.Periodic.intervalIntegrable₀ (hT : T ≠ 0) (h : IntervalIntegrable f volume 0 T) a₁ a₂`
gives integrability on every interval, as required by `intervalIntegral_add_zsmul_eq`.)  Used by
M09 for `‖V‖_{L¹} = ‖p‖_{L¹}` (TeX 663–667) and `β_j(R) = σ̂_n(n - 2j)` (TeX 676–683).

### 2.4 Polynomials on the circle

**`eval_circle (hp : p.natDegree ≤ n) t`.**  `Polynomial.eval_eq_sum_range' (hn : p.natDegree < n')
x : p.eval x = ∑ i ∈ range n', p.coeff i * x ^ i` with `n' = n + 1` (`Nat.lt_succ_of_le hp`);
then `exp (↑t * I) ^ j = exp (↑j * (↑t * I))` (`← Complex.exp_nat_mul`) and `mul_assoc`.

**`continuous_eval_circle p`.**  `fun_prop` (`Polynomial.continuous` is tagged).

**`periodic_eval_circle p`.**  `fun t => congrArg p.eval (periodic_exp_ofReal_mul_I t)`.

**`eval_conj_of_im_coeff (hR : ∀ j, (R.coeff j).im = 0) z`.**  `eval_circle`-free: expand with
`Polynomial.eval_eq_sum_range` (both sides, same `natDegree`), `map_sum`, `map_mul`, `map_pow`,
and `conj (R.coeff i) = R.coeff i` (`Complex.conj_eq_iff_im.mpr (hR i)`).

**`coeff_eq_integral p j`.**  Let `N = max p.natDegree j`.  By `eval_circle (le_max_left ..)`,
the integrand is `∑_{i ≤ N} a_i e^{iit} e^{-ijt}`; integrate termwise
(`intervalIntegral.integral_finsetSum`, each term continuous) and use
`integral_exp_mul_exp_neg (i : ℤ) (j : ℤ)`: the sum becomes `∑_{i ≤ N} a_i (if i = j then 2π
else 0) = a_j 2π` (`Finset.sum_ite_eq'`, `j ∈ range (N + 1)`), and `(2π)⁻¹ (a_j 2π) = a_j`.
Tested proof (warning-free; note `mul_assoc (p.coeff _)`: a bare `simp_rw [mul_assoc]` would also
re-associate the exponents `↑i * ↑t * I` and break the match with `integral_exp_mul_exp_neg`):
```
set N := max p.natDegree j
have hN : p.natDegree ≤ N := le_max_left _ _
simp_rw [eval_circle hN, Finset.sum_mul]
rw [intervalIntegral.integral_finsetSum (fun i _ => by
  apply Continuous.intervalIntegrable; fun_prop)]
simp_rw [mul_assoc (p.coeff _), intervalIntegral.integral_const_mul]
have key : ∀ i : ℕ, ∫ t in (0 : ℝ)..2 * π, exp (↑i * ↑t * I) * exp (-(↑j * ↑t * I)) =
    if i = j then (2 * π : ℂ) else 0 := by
  intro i
  have := integral_exp_mul_exp_neg (i : ℤ) (j : ℤ)
  push_cast at this
  simpa [Nat.cast_inj] using this
simp_rw [key, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
have hjN : j < N + 1 := Nat.lt_succ_of_le (le_max_right _ _)
simp only [hjN, ↓reduceIte]
field_simp
```

**`countable_setOf_exp_mul_I_eq z`.**  If the set is empty, `Set.countable_empty`.  Otherwise
pick `s` with `exp (↑s * I) = z`; the set is contained in `Set.range (fun n : ℤ => s + n * (2π))`
(`Set.countable_range`, `Set.Countable.mono`): from `exp (↑t * I) = exp (↑s * I)`,
`Complex.exp_eq_exp_iff_exists_int` gives `↑t * I = ↑s * I + ↑n * (2 * π * I)`; taking
imaginary parts (`congrArg Complex.im`, `simp`) gives `t = s + n * (2π)`.

**`countable_setOf_eval_circle_eq_zero (hp : p ≠ 0)`.**  The set is contained in
`⋃ z ∈ (p.roots.toFinset : Set ℂ), {t | exp (↑t * I) = z}`: if `p.eval (exp (↑t * I)) = 0` then
`exp (↑t * I) ∈ p.roots` (`Polynomial.mem_roots hp`, `IsRoot.def`), so in `p.roots.toFinset`
(`Multiset.mem_toFinset`).  Countability: `Set.Countable.biUnion (Finset.countable_toSet _)
fun z _ => countable_setOf_exp_mul_I_eq z` (`Set.Countable.biUnion` is an alias in
`Mathlib/Data/Set/Countable.lean`), then `.mono`.

**`ae_eval_circle_ne_zero (hp : p ≠ 0)`.**  Tested proof:
```
have := (countable_setOf_eval_circle_eq_zero hp).ae_notMem volume
filter_upwards [this] with t ht
exact ht
```
(`Set.Countable.ae_notMem (h : s.Countable) (μ) [NullSingletonClass μ] : ∀ᵐ x ∂μ, x ∉ s`.)

**`eval_comp_rotate p τ z`.**  `simp [Polynomial.eval_comp]` (`eval_mul`, `eval_C`, `eval_X`).

### 2.5 The `L¹` norm

Common facts: `t ↦ ‖p.eval (exp (↑t * I))‖` is continuous (`(continuous_eval_circle p).norm`),
so it is interval integrable on every interval (`Continuous.intervalIntegrable`) — this is
**`intervalIntegrable_norm_eval_circle`**.

* **`ofReal_l1Norm p`**: unfold `l1Norm`; `Complex.ofReal_mul`, `Complex.ofReal_inv`,
  `← intervalIntegral.integral_ofReal` (`∫ x in a..b, (f x : ℂ) ∂μ = ↑(∫ x in a..b, f x ∂μ)`);
  `push_cast`.
* **`l1Norm_nonneg p`**: `mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
  (intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => norm_nonneg _)`.
* **`l1Norm_zero`**: `simp [l1Norm]`.
* **`norm_coeff_le_l1Norm p j`**: tested proof:
  ```
  rw [coeff_eq_integral p j, norm_mul, l1Norm]
  have h2 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
  rw [h2]
  gcongr
  refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans_eq ?_
  congr 1; funext t
  rw [norm_mul, Complex.norm_exp]
  simp
  ```
* **`l1Norm_pos (hp : p ≠ 0)`**: `p.leadingCoeff ≠ 0` (`Polynomial.leadingCoeff_ne_zero.mpr hp`),
  so `0 < ‖p.coeff p.natDegree‖` (`norm_pos_iff`; `leadingCoeff` is `coeff natDegree`), and
  `norm_coeff_le_l1Norm`.  No measure-theoretic positivity is needed.
* **`l1Norm_C_mul c p`**: `eval_mul`, `eval_C`, `norm_mul` pointwise;
  `intervalIntegral.integral_const_mul`; `mul_left_comm`.
* **`l1Norm_neg p`**: `eval_neg`, `norm_neg`.
* **`l1Norm_add_le p q`**: pointwise `‖(p + q)(e)‖ ≤ ‖p(e)‖ + ‖q(e)‖` (`eval_add`, `norm_add_le`);
  `intervalIntegral.integral_mono_on two_pi_pos.le` (integrability of both sides: continuity),
  `intervalIntegral.integral_add`, then multiply by `(2π)⁻¹ ≥ 0` (`mul_le_mul_of_nonneg_left`,
  `mul_add`).
* **`l1Norm_sub_le p q`**: `abs_sub_le_iff.mpr ⟨_, _⟩`.  First: `p = (p - q) + q`
  (`sub_add_cancel`) and `l1Norm_add_le`.  Second: `q = (q - p) + p`, `l1Norm_add_le`, and
  `l1Norm (q - p) = l1Norm (-(p - q)) = l1Norm (p - q)` (`neg_sub`, `l1Norm_neg`).
* **`l1Norm_congr (h)`**: unfold `l1Norm`; `funext h` / `simp_rw [h]`.
* **`l1Norm_comp_rotate p τ`**: by `eval_comp_rotate` and `← Complex.exp_add`,
  `(p.comp (C (exp (↑τ * I)) * X)).eval (exp (↑t * I)) = p.eval (exp (↑(t + τ) * I))`, so the
  integrand is `f (t + τ)` with `f t = ‖p.eval (exp (↑t * I))‖`, which is `2π`-periodic
  (`(periodic_eval_circle p).comp _`); conclude with `integral_comp_add_of_periodic`.  The
  pointwise identity must be stated with `f` as an explicit lambda.  Tested proof:
  ```
  unfold l1Norm; congr 1
  have h : ∀ t : ℝ, ‖(p.comp (C (exp (↑τ * I)) * X)).eval (exp (↑t * I))‖ =
      (fun t : ℝ => ‖p.eval (exp (↑t * I))‖) (t + τ) := by
    intro t; simp only [eval_comp_rotate, ← Complex.exp_add]; congr 3; push_cast; ring
  simp_rw [h]
  exact integral_comp_add_of_periodic ((periodic_eval_circle p).comp _) τ
  ```
* **`l1Norm_eq_of_eval_eq (h : ∀ z, p.eval z = c * q.eval (exp (↑τ * I) * z))`**:
  `p = C c * q.comp (C (exp (↑τ * I)) * X)` by `Polynomial.funext` (`ℂ` is infinite) and
  `eval_mul`, `eval_C`, `eval_comp_rotate`; then `l1Norm_C_mul` and `l1Norm_comp_rotate`.
  Used by M13 for the converse of Corollary 1.2 (TeX 1601–1605).

### 2.6 Conjugate reciprocals

`conjRecip n p = ∑ j ∈ range (n + 1), C (conj (p.coeff (n - j))) * X ^ j` (Defs).

* **`coeff_conjRecip n p j`**: unfold; `Polynomial.finsetSum_coeff`,
  `Polynomial.coeff_C_mul_X_pow` (`coeff (C x * X ^ k) n = if n = k then x else 0`),
  `Finset.sum_ite_eq` (`∑ k ∈ s, if j = k then f k else 0 = if j ∈ s then f j else 0`),
  `Finset.mem_range`, `Nat.lt_succ_iff`.
* **`natDegree_conjRecip_le n p`**: `Polynomial.natDegree_sum_le_of_forall_le` with, for
  `j ∈ range (n + 1)`, `(natDegree_C_mul_X_pow_le _ j).trans (Nat.lt_succ_iff.mp ..)`.
* **`conjRecip_conjRecip (hp)`**: `Polynomial.ext fun j => _`; `coeff_conjRecip` twice.  If
  `j ≤ n`: inner condition `n - j ≤ n` holds (`Nat.sub_le`), `n - (n - j) = j`
  (`Nat.sub_sub_self hj`), `conj (conj a) = a` (`Complex.conj_conj`).  If `j > n`: `0 = p.coeff j`
  by `Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (not_le.mp hj))`.
* **`conjRecip_add`, `conjRecip_C_mul`**: `Polynomial.ext`; `coeff_add`, `coeff_C_mul`,
  `coeff_conjRecip`; `split_ifs`; `map_add`, `map_mul`; `simp`.
* **`conjRecip_eval_circle (hp) t`**: tested proof:
  ```
  rw [eval_circle (natDegree_conjRecip_le n p), eval_circle hp, map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, coeff_conjRecip]
  simp only [Nat.sub_le, ite_true, Nat.sub_sub_self hj', map_mul, conj_exp_nat_mul,
    Nat.cast_sub hj']
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring
  ```
  (`Finset.sum_range_reflect : ∑ j ∈ range n', f (n' - 1 - j) = ∑ j ∈ range n', f j`; the
  reflected index `n + 1 - 1 - j` is simplified by `Nat.add_sub_cancel`.)  Mathematically:
  `e^{int} conj p(e^{it}) = ∑_{i ≤ n} conj(a_i) e^{i(n-i)t}` and `j = n - i`.
* **`l1Norm_conjRecip (hp)`**: `l1Norm_congr` with `conjRecip_eval_circle`, `norm_mul`,
  `Complex.norm_conj`, `norm_exp_nat_mul`, `one_mul`.
* **`natDegree_le_of_conjRecip_eq (hpc)`**: `hpc ▸ natDegree_conjRecip_le n p`.
* **`coeff_reflect_of_conjRecip_eq (hpc) (hj : j ≤ n)`**: `congrArg (·.coeff (n - j)) hpc`
  rewritten with `coeff_conjRecip`, `Nat.sub_le`, `Nat.sub_sub_self hj` gives
  `conj (p.coeff j) = p.coeff (n - j)`; take `.symm`.
* **`conjRecip_eq_self (hdeg) (hR) (hsymm)`**: `Polynomial.ext`; `coeff_conjRecip`.  If
  `j ≤ n`: `conj (R.coeff (n - j)) = R.coeff (n - j)` (`Complex.conj_eq_iff_im.mpr (hR _)`)
  `= R.coeff j` (`hsymm j hj`).  Else `R.coeff j = 0` (`coeff_eq_zero_of_natDegree_lt`).
* **`IsRefPoly.im_coeff (hR) j`**: `(Complex.nonneg_iff.mp (hR.coeff_nonneg j)).2.symm`
  (`Complex.nonneg_iff : 0 ≤ z ↔ 0 ≤ z.re ∧ 0 = z.im`).
* **`IsRefPoly.conjRecip_eq (hR)`**: `conjRecip_eq_self hR.natDegree_le hR.im_coeff
  hR.coeff_symm`.

### 2.7 Fourier coefficients

`fourierCoeffR σ k = (2 * π : ℂ)⁻¹ * ∫ t in 0..2π, (σ t : ℂ) * exp (-(↑k * ↑t * I))` (Defs).

* **`fourierCoeffR_zero σ`**: `Int.cast_zero`, `zero_mul`, `neg_zero`, `Complex.exp_zero`,
  `mul_one`, `intervalIntegral.integral_ofReal`, `push_cast`.
* **`conj_fourierCoeffR σ k`**: `map_mul`; `conj (2 * π : ℂ)⁻¹ = (2 * π : ℂ)⁻¹` (`map_inv₀`,
  `map_mul`, `Complex.conj_ofReal`, `map_ofNat`); `← intervalIntegral.intervalIntegral_conj`
  (`∫ conj (f x) = conj (∫ f x)`, no hypotheses); pointwise `conj (↑(σ t) * exp (-(↑k*↑t*I))) =
  ↑(σ t) * exp (↑k * ↑t * I)` (`Complex.conj_ofReal`, `← Complex.exp_conj`, `map_neg`,
  `conj_exp_int_mul`-style computation, `neg_neg`).
* **`fourierCoeffR_neg σ k`**: `rw [conj_fourierCoeffR]`; unfold the left side; pointwise
  `-(↑(-k) * ↑t * I) = ↑k * ↑t * I` (`Int.cast_neg`, `neg_mul`, `neg_neg`).
* **`norm_fourierCoeffR_le (hσ) k`**: `norm_mul`, `‖(2π : ℂ)⁻¹‖ = (2π)⁻¹`;
  `intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)` with
  `‖↑(σ t) * exp (-(↑k * ↑t * I))‖ = |σ t| * 1 ≤ 1` (`norm_mul`, `Complex.norm_real`,
  `Real.norm_eq_abs`, `Complex.norm_exp` + `simp`); the bound is `1 * |2π - 0| = 2π`
  (`abs_of_pos two_pi_pos`), and `(2π)⁻¹ * 2π = 1`.
* **`fourierCoeffR_shift (hσ) θ k`**: tested proof:
  ```
  unfold fourierCoeffR
  have hg : Function.Periodic (fun u : ℝ => (σ u : ℂ) * exp (-(↑k * ↑u * I))) (2 * π) := by
    intro u
    simp only [hσ u]
    congr 1
    have := periodic_exp_int_mul (-k) u
    push_cast at this ⊢
    simpa [neg_mul] using this
  have key : ∀ t : ℝ, (σ (t + θ) : ℂ) * exp (-(↑k * ↑t * I)) =
      exp (↑k * ↑θ * I) * ((σ (t + θ) : ℂ) * exp (-(↑k * ↑(t + θ) * I))) := by
    intro t
    push_cast
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  simp_rw [key, intervalIntegral.integral_const_mul, integral_comp_add_of_periodic hg θ]
  ring
  ```
  (Mathematically: `∫₀^{2π} σ(t+θ) e^{-ikt} dt = e^{ikθ} ∫₀^{2π} g(t+θ) dt = e^{ikθ} ∫₀^{2π} g`,
  `g(u) = σ(u) e^{-iku}` being `2π`-periodic.)
* **`fourierCoeffR_const c k`**: tested proof:
  ```
  unfold fourierCoeffR
  rw [intervalIntegral.integral_const_mul]
  have h : ∀ t : ℝ, exp (-(↑k * ↑t * I)) = exp (↑(-k) * ↑t * I) := fun t => by
    push_cast; ring_nf
  simp_rw [h, integral_exp_int_mul (-k), neg_eq_zero]
  split_ifs with hk
  · field_simp
  · simp
  ```
* **`fourierCoeffR_neg_fun σ k`** (`fourierCoeffR (fun t => -σ t) k = -fourierCoeffR σ k`; the
  name `fourierCoeffR_neg` is the `k ↦ -k` lemma): tested proof:
  ```
  unfold fourierCoeffR
  simp only [Complex.ofReal_neg, neg_mul, intervalIntegral.integral_neg, mul_neg]
  ```
  (M09 currently proves the same fact as a private `fourierCoeffR_fun_neg`; it can use this.)
* **`fourierCoeffR_congr_ae (h : σ =ᵐ[volume.restrict (Ioc 0 (2π))] τ) k`**: `congr 1`;
  `intervalIntegral.integral_congr_ae (h : ∀ᵐ x ∂μ, x ∈ Ι a b → f x = g x)`; convert `h` with
  `Set.uIoc_of_le two_pi_pos.le` and `ae_restrict_iff' measurableSet_Ioc` (`filter_upwards`,
  then `rw [h t]`).  Used by M08 (case `σ̂(0) = 1`: `σ = 1` a.e. on `(0, 2π]`, obtained from
  `intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae` applied to `1 - σ ≥ 0`).

### 2.8 Real trigonometric polynomials

`realTrig d ξ₀ ξ t = ξ₀ + 2 * (∑ k ∈ Icc 1 d, ξ k * exp (↑k * ↑t * I)).re` (Defs).

* **`continuous_realTrig`**: `unfold realTrig; fun_prop` (tested).
* **`periodic_realTrig`**: tested proof (`congrArg`, not `congr`: see the hints):
  ```
  intro t; unfold realTrig
  refine congrArg (fun S : ℂ => ξ₀ + 2 * S.re) (Finset.sum_congr rfl fun k _ => ?_)
  have := periodic_exp_int_mul k t
  push_cast at this ⊢
  rw [this]
  ```
* **`ofReal_realTrig d ξ₀ ξ t`**: `Complex.add_conj : z + conj z = ↑(2 * z.re)`, used before any
  `push_cast` (which would split `↑(2 * S.re)` into `2 * ↑S.re`).  Tested proof:
  ```
  unfold realTrig
  have h2 : ∀ S : ℂ, ((ξ₀ + 2 * S.re : ℝ) : ℂ) = ξ₀ + (S + conj S) := fun S => by
    rw [Complex.add_conj]; push_cast; ring
  rw [h2, map_sum, ← Finset.sum_add_distrib]
  simp only [map_mul, conj_exp_nat_mul]
  ```
* **`realTrig_mul_eq d ξ₀ ξ σ t`**: `(S.re) * σ t = (S * ↑(σ t)).re` (`Complex.re_mul_ofReal`),
  `Finset.sum_mul` (with explicit `s`, `f`), `Complex.re_sum`.  Tested proof:
  ```
  unfold realTrig
  rw [add_mul, mul_assoc, ← Complex.re_mul_ofReal,
    Finset.sum_mul (s := Finset.Icc 1 d) (f := fun k => ξ k * exp (↑k * ↑t * I)),
    Complex.re_sum]
  refine congrArg (fun S : ℝ => ξ₀ * σ t + 2 * S) (Finset.sum_congr rfl fun k _ => ?_)
  ring_nf
  ```
* **`integral_realTrig_mul d ξ₀ ξ (hσ)`**: tested proof (this exact text compiles against the
  scaffold):
  ```
  have hk : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ => (σ t : ℂ) * exp (↑k * ↑t * I))
      volume 0 (2 * π) := fun k => intervalIntegrable_ofReal_mul hσ (by fun_prop)
  have hre : ∀ k : ℕ, IntervalIntegrable
      (fun t : ℝ => (ξ k * ((σ t : ℂ) * exp (↑k * ↑t * I))).re) volume 0 (2 * π) :=
    fun k => ⟨((hk k).const_mul (ξ k)).1.re, ((hk k).const_mul (ξ k)).2.re⟩
  have hsum : IntervalIntegrable
      (fun t : ℝ => 2 * ∑ k ∈ Finset.Icc 1 d, (ξ k * ((σ t : ℂ) * exp (↑k * ↑t * I))).re)
      volume 0 (2 * π) := by
    have := IntervalIntegrable.sum (Finset.Icc 1 d) (fun k _ => hre k)
    rw [Finset.sum_fn] at this
    exact this.const_mul 2
  simp_rw [realTrig_mul_eq]
  rw [intervalIntegral.integral_add (hσ.const_mul ξ₀) hsum,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun k _ => hre k]
  simp_rw [integral_re_const_mul (hk _), conj_fourierCoeffR, fourierCoeffR_zero,
    Complex.ofReal_re, Int.cast_natCast]
  have h2 : ((2 * π : ℂ))⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  simp_rw [h2, mul_left_comm (ξ _) (((2 * π)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul,
    ← Finset.mul_sum]
  ring
  ```
  (`Int.cast_natCast` is essential: without it the last goal differs by `((k : ℤ) : ℂ)` vs
  `(k : ℂ)`.)
  Mathematically: `T σ = ξ₀ σ + 2 ∑ Re(ξ_k σ e^{ikt})`, integrate termwise, and
  `(2π)⁻¹ ∫ σ e^{ikt} = conj σ̂(k)`, `(2π)⁻¹ ∫ σ = Re σ̂(0)`.
* **`integral_abs_realTrig_pos (h : ∃ t, realTrig d ξ₀ ξ t ≠ 0)`**: obtain `t₀`; by
  `(periodic_realTrig d ξ₀ ξ).exists_mem_Ico₀ two_pi_pos t₀` get `y ∈ Ico 0 (2π)` with
  `T t₀ = T y`, so `T y ≠ 0`.  Apply `intervalIntegral.integral_pos two_pi_pos
  (hfc : ContinuousOn f (Icc a b)) (hle : ∀ x ∈ Ioc a b, 0 ≤ f x) (hlt : ∃ c ∈ Icc a b, 0 < f c)`
  with `f = |T|` (`(continuous_realTrig ..).abs.continuousOn`, `abs_nonneg`,
  `⟨y, Ico_subset_Icc_self hy, abs_pos.mpr ..⟩`).  Used by M12 (Lemma 7.3: `‖T‖_{L¹} > 0`).

## 3. Lean statements

Verbatim copy of `WeightedL1/Fourier.lean` (between `namespace WL1` and `end WL1`; the file
opens `Complex Polynomial Metric Real Filter Topology MeasureTheory` and the scoped
`ComplexConjugate ComplexOrder`).

```lean
namespace WL1

/-! ### Exponentials on the circle -/

/-- The circle parametrization `t ↦ e^{it}` is `2π`-periodic. -/
theorem periodic_exp_ofReal_mul_I : Function.Periodic (fun t : ℝ => exp (↑t * I)) (2 * π) := by
  sorry

/-- `t ↦ e^{ikt}` is `2π`-periodic for an integer frequency `k`. -/
theorem periodic_exp_int_mul (k : ℤ) :
    Function.Periodic (fun t : ℝ => exp (↑k * ↑t * I)) (2 * π) := by
  sorry

/-- `|e^{ijt}| = 1`. -/
theorem norm_exp_nat_mul (j : ℕ) (t : ℝ) : ‖exp (↑j * ↑t * I)‖ = 1 := by
  sorry

/-- `|e^{ikt}| = 1`. -/
theorem norm_exp_int_mul (k : ℤ) (t : ℝ) : ‖exp (↑k * ↑t * I)‖ = 1 := by
  sorry

/-- `conj (e^{ix}) = e^{-ix}` for real `x`. -/
theorem conj_exp_ofReal_mul_I (x : ℝ) : conj (exp (↑x * I)) = exp (-(↑x * I)) := by
  sorry

/-- `conj (e^{ijt}) = e^{-ijt}`. -/
theorem conj_exp_nat_mul (j : ℕ) (t : ℝ) : conj (exp (↑j * ↑t * I)) = exp (-(↑j * ↑t * I)) := by
  sorry

/-- `conj (e^{ikt}) = e^{-ikt}`. -/
theorem conj_exp_int_mul (k : ℤ) (t : ℝ) : conj (exp (↑k * ↑t * I)) = exp (-(↑k * ↑t * I)) := by
  sorry

/-- `∫_a^b e^{iqt} dt = (e^{iqb} - e^{iqa}) / (iq)` for a real frequency `q ≠ 0`. -/
theorem integral_exp_ofReal_mul {q : ℝ} (hq : q ≠ 0) (a b : ℝ) :
    ∫ t in a..b, exp (↑q * ↑t * I) = (exp (↑q * ↑b * I) - exp (↑q * ↑a * I)) / (↑q * I) := by
  sorry

/-- Orthogonality: `∫₀^{2π} e^{ikt} dt = 2π` if `k = 0` and `0` otherwise. -/
theorem integral_exp_int_mul (k : ℤ) :
    ∫ t in (0 : ℝ)..2 * π, exp (↑k * ↑t * I) = if k = 0 then (2 * π : ℂ) else 0 := by
  sorry

/-- `integral_exp_int_mul` for a natural frequency. -/
theorem integral_exp_nat_mul (k : ℕ) :
    ∫ t in (0 : ℝ)..2 * π, exp (↑k * ↑t * I) = if k = 0 then (2 * π : ℂ) else 0 := by
  sorry

/-- Orthogonality: `∫₀^{2π} e^{ijt} e^{-ikt} dt = 2π` if `j = k` and `0` otherwise. -/
theorem integral_exp_mul_exp_neg (j k : ℤ) :
    ∫ t in (0 : ℝ)..2 * π, exp (↑j * ↑t * I) * exp (-(↑k * ↑t * I)) =
      if j = k then (2 * π : ℂ) else 0 := by
  sorry

/-! ### The phase `ph z = z / |z|` -/

/-- `ph 0 = 0`. -/
@[simp]
theorem ph_zero : ph 0 = 0 := by
  sorry

/-- `|ph z| ≤ 1` (it is `0` at `z = 0`). -/
theorem norm_ph_le_one (z : ℂ) : ‖ph z‖ ≤ 1 := by
  sorry

/-- `|ph z| = 1` for `z ≠ 0`. -/
theorem norm_ph {z : ℂ} (hz : z ≠ 0) : ‖ph z‖ = 1 := by
  sorry

/-- `ph (conj z) = conj (ph z)`. -/
theorem ph_conj (z : ℂ) : ph (conj z) = conj (ph z) := by
  sorry

/-- `z · conj (ph z) = |z|`. -/
theorem mul_conj_ph (z : ℂ) : z * conj (ph z) = ‖z‖ := by
  sorry

/-- `|z| · ph z = z`. -/
theorem norm_mul_ph (z : ℂ) : (‖z‖ : ℂ) * ph z = z := by
  sorry

/-- `ph (c z) = c ph z` for `|c| = 1`. -/
theorem ph_mul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) : ph (c * z) = c * ph z := by
  sorry

/-- The phase of a real number is its sign. -/
theorem ph_ofReal (x : ℝ) : ph x = (Real.sign x : ℂ) := by
  sorry

/-- The phase is measurable (it is continuous off `0`). -/
@[fun_prop]
theorem measurable_ph : Measurable ph := by
  sorry

/-- `Re (v · conj (ph u)) = Re (v · conj u) / |u|` (both sides vanish at `u = 0`). -/
theorem re_mul_conj_ph (v u : ℂ) : (v * conj (ph u)).re = (v * conj u).re / ‖u‖ := by
  sorry

/-! ### Integrability and integrals over `[0, 2π]` -/

/-- A measurable function bounded by a constant is interval integrable. -/
theorem intervalIntegrable_of_norm_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {C : ℝ}
    (hf : AEStronglyMeasurable f volume) (h : ∀ t, ‖f t‖ ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  sorry

/-- A measurable real function bounded by a constant is interval integrable. -/
theorem intervalIntegrable_of_abs_le {σ : ℝ → ℝ} {C : ℝ} (hσm : Measurable σ)
    (hσ : ∀ t, |σ t| ≤ C) (a b : ℝ) : IntervalIntegrable σ volume a b := by
  sorry

/-- An interval integrable real function times a continuous complex function is interval
integrable. -/
theorem intervalIntegrable_ofReal_mul {σ : ℝ → ℝ} {g : ℝ → ℂ} {a b : ℝ}
    (hσ : IntervalIntegrable σ volume a b) (hg : Continuous g) :
    IntervalIntegrable (fun t => (σ t : ℂ) * g t) volume a b := by
  sorry

/-- `∫ Re (c f) = Re (c ∫ f)` for an interval integrable complex function `f`. -/
theorem integral_re_const_mul {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (c : ℂ) : ∫ t in a..b, (c * f t).re = (c * ∫ t in a..b, f t).re := by
  sorry

/-- `|∫_a^b T σ| ≤ M ∫_a^b |T|` when `|σ| ≤ M` (no measurability of `σ` is needed: a
non-integrable product has integral `0`). -/
theorem abs_integral_mul_le {T σ : ℝ → ℝ} {M a b : ℝ} (hab : a ≤ b)
    (hT : IntervalIntegrable T volume a b) (hσ : ∀ t, |σ t| ≤ M) :
    |∫ t in a..b, T t * σ t| ≤ M * ∫ t in a..b, |T t| := by
  sorry

/-- The integral over a period of a `2π`-periodic function is invariant under translation. -/
theorem integral_comp_add_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f (2 * π)) (θ : ℝ) :
    ∫ t in (0 : ℝ)..2 * π, f (t + θ) = ∫ t in (0 : ℝ)..2 * π, f t := by
  sorry

/-- The reflection `t ↦ 2π - t` preserves integrals over `[0, 2π]`. -/
theorem integral_comp_two_pi_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ t in (0 : ℝ)..2 * π, f (2 * π - t) = ∫ t in (0 : ℝ)..2 * π, f t := by
  sorry

/-- `∫₀^{2π} f(2t) dt = ∫₀^{2π} f(t) dt` for an integrable `2π`-periodic `f`. -/
theorem integral_comp_two_mul_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f (2 * π)) (hfi : IntervalIntegrable f volume 0 (2 * π)) :
    ∫ t in (0 : ℝ)..2 * π, f (2 * t) = ∫ t in (0 : ℝ)..2 * π, f t := by
  sorry

/-! ### Polynomials on the circle -/

/-- A polynomial of degree at most `n` on the circle: `p(e^{it}) = ∑_{j=0}^n a_j e^{ijt}`. -/
theorem eval_circle {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (t : ℝ) :
    p.eval (exp (↑t * I)) = ∑ j ∈ Finset.range (n + 1), p.coeff j * exp (↑j * ↑t * I) := by
  sorry

/-- `t ↦ p(e^{it})` is continuous. -/
theorem continuous_eval_circle (p : ℂ[X]) : Continuous fun t : ℝ => p.eval (exp (↑t * I)) := by
  sorry

/-- `t ↦ p(e^{it})` is `2π`-periodic. -/
theorem periodic_eval_circle (p : ℂ[X]) :
    Function.Periodic (fun t : ℝ => p.eval (exp (↑t * I))) (2 * π) := by
  sorry

/-- A polynomial with real coefficients commutes with conjugation. -/
theorem eval_conj_of_im_coeff {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (z : ℂ) :
    R.eval (conj z) = conj (R.eval z) := by
  sorry

/-- The coefficients are the Fourier coefficients on the circle:
`a_j = (2π)⁻¹ ∫₀^{2π} p(e^{it}) e^{-ijt} dt`. -/
theorem coeff_eq_integral (p : ℂ[X]) (j : ℕ) :
    p.coeff j =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, p.eval (exp (↑t * I)) * exp (-(↑j * ↑t * I)) := by
  sorry

/-- Each fiber of `t ↦ e^{it}` is countable (a coset of `2πℤ`, or empty). -/
theorem countable_setOf_exp_mul_I_eq (z : ℂ) : {t : ℝ | exp (↑t * I) = z}.Countable := by
  sorry

/-- A nonzero polynomial vanishes at countably many points `e^{it}`, `t ∈ ℝ`. -/
theorem countable_setOf_eval_circle_eq_zero {p : ℂ[X]} (hp : p ≠ 0) :
    {t : ℝ | p.eval (exp (↑t * I)) = 0}.Countable := by
  sorry

/-- A nonzero polynomial does not vanish at `e^{it}` for almost every `t`. -/
theorem ae_eval_circle_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᵐ t : ℝ, p.eval (exp (↑t * I)) ≠ 0 := by
  sorry

/-- The rotated polynomial `p(e^{iτ} z)`. -/
theorem eval_comp_rotate (p : ℂ[X]) (τ : ℝ) (z : ℂ) :
    (p.comp (C (exp (↑τ * I)) * X)).eval z = p.eval (exp (↑τ * I) * z) := by
  sorry

/-! ### The `L¹` norm -/

/-- The `L¹` norm as a complex number. -/
theorem ofReal_l1Norm (p : ℂ[X]) :
    (l1Norm p : ℂ) = (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (‖p.eval (exp (↑t * I))‖ : ℂ) := by
  sorry

/-- `t ↦ |p(e^{it})|` is interval integrable (it is continuous). -/
theorem intervalIntegrable_norm_eval_circle (p : ℂ[X]) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖p.eval (exp (↑t * I))‖) volume a b := by
  sorry

/-- `‖p‖_{L¹} ≥ 0`. -/
theorem l1Norm_nonneg (p : ℂ[X]) : 0 ≤ l1Norm p := by
  sorry

/-- `‖0‖_{L¹} = 0`. -/
@[simp]
theorem l1Norm_zero : l1Norm 0 = 0 := by
  sorry

/-- `|a_j| ≤ ‖p‖_{L¹}`. -/
theorem norm_coeff_le_l1Norm (p : ℂ[X]) (j : ℕ) : ‖p.coeff j‖ ≤ l1Norm p := by
  sorry

/-- `‖p‖_{L¹} > 0` for `p ≠ 0`. -/
theorem l1Norm_pos {p : ℂ[X]} (hp : p ≠ 0) : 0 < l1Norm p := by
  sorry

/-- `‖c p‖_{L¹} = |c| ‖p‖_{L¹}`. -/
theorem l1Norm_C_mul (c : ℂ) (p : ℂ[X]) : l1Norm (C c * p) = ‖c‖ * l1Norm p := by
  sorry

/-- `‖-p‖_{L¹} = ‖p‖_{L¹}`. -/
@[simp]
theorem l1Norm_neg (p : ℂ[X]) : l1Norm (-p) = l1Norm p := by
  sorry

/-- The triangle inequality `‖p + q‖_{L¹} ≤ ‖p‖_{L¹} + ‖q‖_{L¹}`. -/
theorem l1Norm_add_le (p q : ℂ[X]) : l1Norm (p + q) ≤ l1Norm p + l1Norm q := by
  sorry

/-- The reverse triangle inequality `|‖p‖ - ‖q‖| ≤ ‖p - q‖`. -/
theorem l1Norm_sub_le (p q : ℂ[X]) : |l1Norm p - l1Norm q| ≤ l1Norm (p - q) := by
  sorry

/-- Two polynomials with the same modulus on the circle have the same `L¹` norm. -/
theorem l1Norm_congr {p q : ℂ[X]}
    (h : ∀ t : ℝ, ‖p.eval (exp (↑t * I))‖ = ‖q.eval (exp (↑t * I))‖) : l1Norm p = l1Norm q := by
  sorry

/-- Rotation invariance: `‖p(e^{iτ} ·)‖_{L¹} = ‖p‖_{L¹}`. -/
theorem l1Norm_comp_rotate (p : ℂ[X]) (τ : ℝ) :
    l1Norm (p.comp (C (exp (↑τ * I)) * X)) = l1Norm p := by
  sorry

/-- If `p(z) = c q(e^{iτ} z)` for all `z`, then `‖p‖_{L¹} = |c| ‖q‖_{L¹}`. -/
theorem l1Norm_eq_of_eval_eq {p q : ℂ[X]} {c : ℂ} {τ : ℝ}
    (h : ∀ z, p.eval z = c * q.eval (exp (↑τ * I) * z)) : l1Norm p = ‖c‖ * l1Norm q := by
  sorry

/-! ### Conjugate reciprocal polynomials -/

/-- The coefficients of `p*`: `conj a_{n-j}` for `j ≤ n`, `0` for `j > n`. -/
theorem coeff_conjRecip (n : ℕ) (p : ℂ[X]) (j : ℕ) :
    (conjRecip n p).coeff j = if j ≤ n then conj (p.coeff (n - j)) else 0 := by
  sorry

/-- `deg p* ≤ n`. -/
theorem natDegree_conjRecip_le (n : ℕ) (p : ℂ[X]) : (conjRecip n p).natDegree ≤ n := by
  sorry

/-- `p** = p` for `deg p ≤ n`. -/
theorem conjRecip_conjRecip {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    conjRecip n (conjRecip n p) = p := by
  sorry

/-- `(p + q)* = p* + q*`. -/
theorem conjRecip_add (n : ℕ) (p q : ℂ[X]) :
    conjRecip n (p + q) = conjRecip n p + conjRecip n q := by
  sorry

/-- `(c p)* = conj c · p*`. -/
theorem conjRecip_C_mul (n : ℕ) (c : ℂ) (p : ℂ[X]) :
    conjRecip n (C c * p) = C (conj c) * conjRecip n p := by
  sorry

/-- On the circle, `p*(e^{it}) = e^{int} conj (p(e^{it}))`. -/
theorem conjRecip_eval_circle {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (t : ℝ) :
    (conjRecip n p).eval (exp (↑t * I)) = exp (↑n * ↑t * I) * conj (p.eval (exp (↑t * I))) := by
  sorry

/-- `‖p*‖_{L¹} = ‖p‖_{L¹}`. -/
theorem l1Norm_conjRecip {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    l1Norm (conjRecip n p) = l1Norm p := by
  sorry

/-- A conjugate reciprocal polynomial relative to `n` has degree at most `n`. -/
theorem natDegree_le_of_conjRecip_eq {n : ℕ} {p : ℂ[X]} (hpc : conjRecip n p = p) :
    p.natDegree ≤ n := by
  sorry

/-- The coefficients of a conjugate reciprocal polynomial satisfy `a_{n-j} = conj a_j`. -/
theorem coeff_reflect_of_conjRecip_eq {n : ℕ} {p : ℂ[X]} (hpc : conjRecip n p = p) {j : ℕ}
    (hj : j ≤ n) : p.coeff (n - j) = conj (p.coeff j) := by
  sorry

/-- A palindromic polynomial with real coefficients is conjugate reciprocal. -/
theorem conjRecip_eq_self {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) :
    conjRecip n R = R := by
  sorry

/-- A reference polynomial has real coefficients. -/
theorem IsRefPoly.im_coeff {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) (j : ℕ) :
    (R.coeff j).im = 0 := by
  sorry

/-- A reference polynomial is conjugate reciprocal. -/
theorem IsRefPoly.conjRecip_eq {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) : conjRecip n R = R := by
  sorry

/-! ### Fourier coefficients of real functions -/

/-- `σ̂(0)` is the (real) mean of `σ`. -/
theorem fourierCoeffR_zero (σ : ℝ → ℝ) :
    fourierCoeffR σ 0 = (((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, σ t : ℝ) : ℂ) := by
  sorry

/-- `conj σ̂(k) = (2π)⁻¹ ∫₀^{2π} σ(t) e^{ikt} dt`. -/
theorem conj_fourierCoeffR (σ : ℝ → ℝ) (k : ℤ) :
    conj (fourierCoeffR σ k) =
      (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (σ t : ℂ) * exp (↑k * ↑t * I) := by
  sorry

/-- `σ̂(-k) = conj σ̂(k)` for real `σ`. -/
theorem fourierCoeffR_neg (σ : ℝ → ℝ) (k : ℤ) :
    fourierCoeffR σ (-k) = conj (fourierCoeffR σ k) := by
  sorry

/-- The Fourier coefficients of `-σ` are `-σ̂`. -/
theorem fourierCoeffR_neg_fun (σ : ℝ → ℝ) (k : ℤ) :
    fourierCoeffR (fun t => -σ t) k = -fourierCoeffR σ k := by
  sorry

/-- `|σ̂(k)| ≤ 1` when `|σ| ≤ 1`. -/
theorem norm_fourierCoeffR_le {σ : ℝ → ℝ} (hσ : ∀ t, |σ t| ≤ 1) (k : ℤ) :
    ‖fourierCoeffR σ k‖ ≤ 1 := by
  sorry

/-- The shift formula: for `2π`-periodic `σ`, the Fourier coefficients of `σ(· + θ)` are
`e^{ikθ} σ̂(k)`. -/
theorem fourierCoeffR_shift {σ : ℝ → ℝ} (hσ : Function.Periodic σ (2 * π)) (θ : ℝ) (k : ℤ) :
    fourierCoeffR (fun t => σ (t + θ)) k = exp (↑k * ↑θ * I) * fourierCoeffR σ k := by
  sorry

/-- The Fourier coefficients of a constant. -/
theorem fourierCoeffR_const (c : ℝ) (k : ℤ) :
    fourierCoeffR (fun _ => c) k = if k = 0 then (c : ℂ) else 0 := by
  sorry

/-- Fourier coefficients only depend on the a.e. class on `(0, 2π]`. -/
theorem fourierCoeffR_congr_ae {σ τ : ℝ → ℝ}
    (h : σ =ᵐ[volume.restrict (Set.Ioc 0 (2 * π))] τ) (k : ℤ) :
    fourierCoeffR σ k = fourierCoeffR τ k := by
  sorry

/-! ### Real trigonometric polynomials -/

/-- A real trigonometric polynomial is continuous. -/
theorem continuous_realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) : Continuous (realTrig d ξ₀ ξ) := by
  sorry

/-- A real trigonometric polynomial is `2π`-periodic. -/
theorem periodic_realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) :
    Function.Periodic (realTrig d ξ₀ ξ) (2 * π) := by
  sorry

/-- `T(t) = ξ₀ + ∑_{k=1}^d (ξ_k e^{ikt} + conj ξ_k e^{-ikt})`. -/
theorem ofReal_realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) (t : ℝ) :
    (realTrig d ξ₀ ξ t : ℂ) =
      ξ₀ + ∑ k ∈ Finset.Icc 1 d,
        (ξ k * exp (↑k * ↑t * I) + conj (ξ k) * exp (-(↑k * ↑t * I))) := by
  sorry

/-- Pointwise expansion of `T σ` used in the orthogonality computation. -/
theorem realTrig_mul_eq (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) (σ : ℝ → ℝ) (t : ℝ) :
    realTrig d ξ₀ ξ t * σ t =
      ξ₀ * σ t + 2 * ∑ k ∈ Finset.Icc 1 d, (ξ k * ((σ t : ℂ) * exp (↑k * ↑t * I))).re := by
  sorry

/-- Fourier orthogonality against an integrable real function:
`(2π)⁻¹ ∫₀^{2π} T σ = ξ₀ Re σ̂(0) + 2 ∑_{k=1}^d Re (ξ_k conj σ̂(k))`. -/
theorem integral_realTrig_mul (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) {σ : ℝ → ℝ}
    (hσ : IntervalIntegrable σ volume 0 (2 * π)) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * σ t =
      ξ₀ * (fourierCoeffR σ 0).re +
        2 * ∑ k ∈ Finset.Icc 1 d, (ξ k * conj (fourierCoeffR σ k)).re := by
  sorry

/-- A real trigonometric polynomial that is not identically zero has positive `L¹` norm. -/
theorem integral_abs_realTrig_pos {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    (h : ∃ t, realTrig d ξ₀ ξ t ≠ 0) : 0 < ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  sorry

end WL1
```

## 4. NOTEBOOK candidates

- **M01-1 (G; route S).** Corollary 4.7, (4.17) (TeX 566–579, p. 9): "By orthogonality, …"
  integrates the product of `T` with the *infinite* series `Re ∑_{k ≥ d+1} δ_k r^k e^{ikt}` term
  by term ("Any term with … vanishes", TeX 576); this needs uniform convergence on
  `|z| = r < 1`, which is not mentioned.  The formalization proves the orthogonality once for an
  arbitrary integrable real `σ`
  (`integral_realTrig_mul`: `(2π)⁻¹ ∫ T σ = ξ₀ Re σ̂(0) + 2 ∑_{k ≤ d} Re(ξ_k conj σ̂(k))`), so only
  the Fourier coefficients `Û_r(k)`, `0 ≤ k ≤ d`, of `U_r = Re H(re^{it})` are needed (M08,
  `circleCoeff_eq_taylorCoeff`); the tail never appears.  The same lemma covers the §3 sketch
  (TeX 227–233), (7.2) in Lemma 7.3 (TeX 1057–1060) and (7.9), (7.15) in Lemmas 7.5, 7.7
  (TeX 1238–1247, 1459–1462).
- **M01-2 (G, minor).** Lemma 7.5 (TeX 1234–1237, p. 18) and Lemma 7.7 (TeX 1455–1458, p. 21):
  "By a change of variables `u = t + θ`, `ĝ(k) = e^{ikθ} σ̂_*(k)`" also uses the
  `2π`-periodicity of `σ_*` (resp. `σ_n`) to move `[θ, 2π + θ]` back to `[0, 2π]`; true
  because these are functions of `e^{it}` (resp. `e^{2it}` and `e^{-int}` with `n` integer).
  Moreover (7.9) (TeX 1241–1242) also uses the case `k = 0`, `(2π)⁻¹ ∫ g = σ̂_*(0) = β_m(D_{2m})`,
  while the shift formula is stated only for `1 ≤ k ≤ m` (TeX 1234–1236); the same periodicity
  argument applies.  `fourierCoeffR_shift` has the periodicity hypothesis and covers every
  `k : ℤ`, including `k = 0`.
- **M01-4 (D).** `ph 0 = 0` is used everywhere (Defs); the identities `z · conj(ph z) = |z|` and
  `|z| ph z = z` hold for all `z`, so integrands such as `R conj(R)/|R|` (Lemma 2.2,
  TeX 1663) are defined and equal to `|R|` everywhere, not only off the zero set of `R`.

(M01-3 and M01-5 of the first version were rejected by the referee (rv1) and withdrawn: the
positivity `‖T‖_{L¹} > 0` at TeX 1073 is standard (formalized by `integral_abs_realTrig_pos`;
the coefficient argument remains a remark for `l1Norm_pos`), and `deg p ≤ n` is part of
Definition 3.1, TeX 192–198.)

## 5. Requests

- None to `Defs.lean`.
- Coordinator: please add the non-README names above (in particular `abs_integral_mul_le`,
  `integral_comp_two_mul_of_periodic`, `integral_comp_add_of_periodic`,
  `integral_comp_two_pi_sub`, `fourierCoeffR_congr_ae`, `fourierCoeffR_const`,
  `integral_abs_realTrig_pos`, `ofReal_realTrig`, `l1Norm_eq_of_eval_eq`, the phase API,
  `ae_eval_circle_ne_zero`, `coeff_reflect_of_conjRecip_eq`, `IsRefPoly.conjRecip_eq`,
  `conjRecip_add`, `conjRecip_C_mul`, `fourierCoeffR_neg_fun`) to README §5, so that E (M09/M10), D (M08/M12) and F
  (M11/M13) use them instead of re-proving them; if their parallel docs introduced duplicates
  (likely candidates: the doubling formula `∫₀^{2π} f(2t) = ∫₀^{2π} f`, the shift of `σ`, the
  phase lemmas), keep the M01 versions.
- Tau Ceti: checked `TauCeti/Analysis/Complex/PowerSeries/FourierCoeff.lean` (v4.36.0); its
  content (circle integrals of analytic functions, `coeff_cauchyPowerSeries`) concerns M08, not
  M01.  **None** needed here.

## Implementation notes

All 77 declarations of `Fourier.lean` are proved; no helpers were needed.  Deviations from the
recipes above (all minor):

* `Polynomial.ext` / `Polynomial.ext_iff` / `Polynomial.coeff_injective` are deprecated in this
  Mathlib; coefficient-wise equalities of polynomials use the tactic `ext j`
  (`conjRecip_conjRecip`, `conjRecip_add`, `conjRecip_C_mul`, `conjRecip_eq_self`).
* `periodic_exp_int_mul`: the goal is first changed with `change` (not `show`, which the
  `show` linter flags).
* `norm_fourierCoeffR_le`: after `norm_integral_le_of_norm_le_const` rewrite with
  `sub_zero, abs_of_pos` (the bound is `1 * |2π - 0|`).
* `fourierCoeffR_congr_ae`: the integral equality is stated explicitly (`hint`) before
  `integral_congr_ae`, otherwise `congr` leaves a stuck `NormedSpace ℝ ?m` instance.
* `countable_setOf_exp_mul_I_eq`: `simpa using` on the imaginary-part equation avoids the
  flexible-`simp` linter.

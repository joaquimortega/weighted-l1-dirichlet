# M11 — The Dirichlet kernel (`WeightedL1/Dirichlet.lean`)

Blueprint owner: F.  Paper §7.1 "Minimum `L¹` norm", pp. 13–14, TeX lines 876–982 (Lemma 7.1:
lines 883–965; Corollary 7.2: lines 968–982); the explicit signs of `σ_*`, `σ_n` for `R = D_n`
used in §7.2 (TeX lines 1249–1256 and 1465–1476).

**Depends on.**
* M00 `Defs.lean`: `dirichlet`, `beta`, `ph`, `l1Norm`, `IsRefPoly`.
* M01/M02 (owner A): `ph_ofReal`, `ph_mul_of_norm_eq_one` (in `ph_dirichlet_eval_circle`),
  `IsRefPoly.im_beta` (in `ofReal_re_beta_dirichlet`).  Forms checked on `main` (`7a45335`; first
  seen on `bp/bp-A` at `e2f4676`): `ph_ofReal (x : ℝ) : ph x = (Real.sign x : ℂ)`,
  `ph_mul_of_norm_eq_one {c} (hc : ‖c‖ = 1) (z) : ph (c * z) = c * ph z`,
  `IsRefPoly.im_beta (hR : IsRefPoly n R) (j) : (beta R j).im = 0`.
* M09 (owner E): the definitions `sigmaEven`, `sigmaOdd` only (no lemma).
* M10 (owner E, pinned): `theorem1_1_weighted` (in `sum_beta_dirichlet_mul_le`), `theorem1_1_eq`
  (in `l1Norm_dirichlet_eq_sum`).
* Nothing else: the circle computations are done here from Mathlib.

**Provides** (README §5 names in bold).
* **`dirichlet_eval_circle`**, `dirichlet_eval_circle_mul_sin`, `ph_dirichlet_eval_circle`.
* **`sigmaEven_dirichlet`**, **`sigmaOdd_dirichlet`** (explicit signs), the interval forms
  `sigmaEven_dirichlet_of_mem`, `sigmaOdd_dirichlet_of_mem`, and the sign changes in the exact
  form of the hypotheses of M13's `realTrig_eq_zero_of_jump`: `sigmaEven_dirichlet_jump`,
  `sigmaOdd_dirichlet_jump`.
* **`lemma7_1`**, **`lemma7_1_pos`**, **`corollary7_2`** (pinned).
* Polynomial API used by M13: `coeff_dirichlet`, `natDegree_dirichlet_le`, `dirichlet_ne_zero`,
  `isRefPoly_dirichlet`, `eval_dirichlet`, `eval_dirichlet_mul_sub_one`, `eval_dirichlet_zero`,
  `eval_dirichlet_one`, `coeff_dirichlet_comp`, `natDegree_dirichlet_comp_le`,
  `dirichlet_eval_exp_two_pi`, `injective_exp_two_pi_mul_div`, `ofReal_re_beta_dirichlet`,
  `re_beta_dirichlet_pos`, `l1Norm_dirichlet_eq_sum`, `sum_beta_dirichlet_mul_le`.
* Pieces of the proof of Lemma 7.1: `beta_dirichlet_eq_integral`,
  `integral_exp_mul_sign_sin_piece`, `intervalIntegrable_exp_mul_sign_sin_piece`,
  `integral_exp_mul_sign_sin_eq_sum`, `integral_exp_mul_I_piece`, `sum_neg_one_pow_mul_exp`,
  `neg_exp_pow_eq_neg_one`, `integral_exp_mul_sign_sin_of_ne`, `integral_exp_mul_sign_sin_of_eq`.

Private helpers (local generic facts): `exp_mul_I_sub_one_eq`, `one_add_exp_mul_I_eq`,
`exp_mul_I_sub_one_div_one_add`, `sign_div_of_pos`, `sign_sin_of_mem_Ioo`,
`sum_range_neg_one_pow_of_odd`.  Note: `private` does **not** prevent a clash with a public name
of an imported module (Lean reports "a non-private declaration … has already been declared");
all names of this file were checked against the committed branches `bp/bp-A`…`bp/bp-E` and the
merged tree builds (see the final report).

## 1. Overview

With `N = n + 1`, `D_n(e^{it}) = e^{int/2} sin(Nt/2)/sin(t/2)` on `(0, 2π)`, so
`ph(D_n(e^{it})) = e^{int/2} sgn(sin(Nt/2))` there and
`β_j(D_n) = (2π)⁻¹ ∫₀^{2π} e^{iqt} sgn(sin(Nt/2)) dt` with `q = j - n/2`.  Splitting `[0, 2π]` at
`2πk/N` (`intervalIntegral.sum_integral_adjacent_intervals`), the sign is `(-1)^k` on the `k`-th
piece, each piece integrates to `e^{ikx}(e^{ix} - 1)/(iq)` (`x = 2πq/N`), and the alternating
geometric sum with ratio `-e^{ix}` (`(-e^{ix})^N = -1`) gives `2/(1 + e^{ix})`; finally
`(e^{ix} - 1)/(e^{ix} + 1) = i tan(x/2)`.  For `q = 0` (`2j = n`) the pieces have length `2π/N`
and `∑_{k<N} (-1)^k = 1` (`N` odd).  Positivity: `tan y / y > 0` for `0 < |y| < π/2`.
Corollary 7.2 is Theorem 1.1 (weighted form, M10) plus Lemma 2.2/Theorem 1.1 `p = R` (M10).

Route as in the paper (TeX lines 898–982).  Differences:
* `β_j(D_n)` is an interval integral; the a.e. identity (7.2) is an identity on the open
  interval `(0, 2π)` used with `intervalIntegral.integral_congr_Ioo_of_le`.
* Integrability of the sign function is never needed as a measurability statement: on each piece
  the integrand agrees on the open interval with a continuous function
  (`IntervalIntegrable.congr_uIoo`).
* The hypothesis `j ≤ n` of `lemma7_1` is used (and only needed) to see `cos(x/2) ≠ 0`, i.e.
  `1 + e^{ix} ≠ 0`, through `|x/2| < π/2`.

Casts: all real quantities inside `exp` are written `((r : ℝ) : ℂ) * I`; `n`, `j`, `k : ℕ` are cast
to `ℝ`; `((2 * m : ℕ) : ℝ)` is rewritten with `push_cast`.

**Mathlib version notes** (checked against the pinned Mathlib): `if_pos`/`if_neg` are
deprecated — use `ite_eq_left h`/`ite_eq_right h`, `simp [h]` or `split_ifs`;
`Fin.lt_iff_val_lt_val` is deprecated (`Fin.lt_def`); the finite-sum continuity lemma is
`continuous_finsetSum`; `Finset.sum_*` lemmas are the `to_additive` versions of
`Finset.prod_*`.  Every other Mathlib name cited below was checked with `#check`.

## 2. Polynomial API

### 2.1 `coeff_dirichlet` (`(dirichlet n).coeff j = if j ≤ n then 1 else 0`)
`simp only [dirichlet, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]`; the summand is
`if j = i then 1 else 0`, so `rw [Finset.sum_ite_eq]` (unprimed; `sum_ite_eq'` fails) and `simp`
(tested, §7).  (A bare `simp [dirichlet, Polynomial.finsetSum_coeff, …]` also closes it but
trips the `unusedSimpArgs` linter.)

### 2.2 `natDegree_dirichlet_le`
`Polynomial.natDegree_sum_le_of_forall_le` with `Polynomial.natDegree_X_pow_le` and
`Finset.mem_range` (`i < n + 1 → i ≤ n`).  Alternatively `Polynomial.natDegree_le_iff_coeff_eq_zero`
and `coeff_dirichlet`.

### 2.3 `dirichlet_ne_zero`
If `dirichlet n = 0` then `(dirichlet n).coeff 0 = 0`, but `coeff_dirichlet n 0 = 1` (`0 ≤ n`).

### 2.4 `isRefPoly_dirichlet`
Fields: `ne_zero := dirichlet_ne_zero n`; `natDegree_le := natDegree_dirichlet_le n`;
`coeff_nonneg j`: rewrite with `coeff_dirichlet`, `split_ifs`, both `0 ≤ 1` and `0 ≤ 0` hold in
`ComplexOrder` (`zero_le_one`, `le_rfl`); `coeff_symm j hj`: both sides are `1` since
`n - j ≤ n` and `j ≤ n`.

### 2.5 `eval_dirichlet`, `eval_dirichlet_mul_sub_one`, `eval_dirichlet_zero`, `eval_dirichlet_one`
* `eval_dirichlet`: `Polynomial.eval_geom_sum` (simp lemma) after unfolding `dirichlet`.
* `eval_dirichlet_mul_sub_one`: `eval_dirichlet` and `geom_sum_mul`
  (`(∑ i ∈ range n, x ^ i) * (x - 1) = x ^ n - 1`).
* `eval_dirichlet_zero`: `← Polynomial.coeff_zero_eq_eval_zero`, `coeff_dirichlet` (`0 ≤ n`).
* `eval_dirichlet_one`: `eval_dirichlet`, `one_pow`, `Finset.sum_const`, `Finset.card_range`,
  `nsmul_eq_mul`, `push_cast`.

### 2.6 `coeff_dirichlet_comp`, `natDegree_dirichlet_comp_le`
`(dirichlet n).comp (C w * X) = ∑_{j ≤ n} C (w ^ j) * X ^ j`: unfold `dirichlet`,
`Polynomial.sum_comp`, `Polynomial.X_pow_comp` (`(X ^ k).comp p = p ^ k`), `mul_pow`,
`← Polynomial.C_pow`.  Then `Polynomial.finsetSum_coeff`, `Polynomial.coeff_C_mul_X_pow`
(`coeff (C x * X ^ k) n = if n = k then x else 0`), then `rw [Finset.sum_ite_eq]` (unprimed) and
`simp` (tested, §7).  For the degree: `Polynomial.natDegree_le_iff_coeff_eq_zero` and
`coeff_dirichlet_comp` (`ite_eq_right` for `n < j`).

### 2.7 `dirichlet_eval_exp_two_pi` (`1 ≤ j ≤ n ⇒ D_n(e^{2πij/(n+1)}) = 0`)
Let `w = exp (((2 * π * j / (n + 1) : ℝ) : ℂ) * I)`.
1. `w ^ (n + 1) = 1`: `← Complex.exp_nat_mul`; the exponent is
   `(n + 1 : ℂ) * (2πj/(n+1) * I) = j * (2 * π * I)` (`push_cast; field_simp; ring`, using
   `(n : ℂ) + 1 ≠ 0`), then `Complex.exp_nat_mul_two_pi_mul_I j`.
2. `w ≠ 1`: rewrite `w = exp (2 * π * I * j / (n + 1 : ℕ))` (`congr 1; push_cast; ring`) and use
   `Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (hN : n + 1 ≠ 0) : … = 1 ↔ (n + 1) ∣ j`; a
   divisor `n + 1 ∣ j` with `0 < j < n + 1` is impossible (`Nat.eq_zero_of_dvd_of_lt`, `omega`).
3. `eval_dirichlet_mul_sub_one`: `D_n(w) (w - 1) = w^{n+1} - 1 = 0`, `w - 1 ≠ 0`
   (`sub_ne_zero.mpr`), so `D_n(w) = 0` (`mul_eq_zero`, `resolve_right`).

### 2.8 `injective_exp_two_pi_mul_div`
`f j = exp (((2πj/(n+1) - θ : ℝ) : ℂ) * I)`, `j : Fin (n + 1)`.  Assume `f i = f j`.
`Complex.exp_eq_exp_iff_exists_int` gives `k : ℤ` with `↑(a_i - θ) * I = ↑(a_j - θ) * I + k * (2πI)`,
`a_i = 2πi/(n+1)`.  Cancel `I` (rewrite the right side as `(↑(a_j - θ) + k * 2π) * I`, then
`mul_right_cancel₀ Complex.I_ne_zero`) and take real parts (`Complex.ofReal_injective` after
`push_cast`): `2πi/(n+1) = 2πj/(n+1) + 2πk`, i.e. `(i : ℝ) - j = k (n + 1)` (`field_simp`,
`Real.pi_ne_zero`).  Cast to `ℤ` (`exact_mod_cast`): `(n + 1 : ℤ) ∣ (i - j : ℤ)` with
`|i - j| ≤ n < n + 1`, so `i - j = 0` (`Int.eq_zero_of_abs_lt_dvd`, `abs_lt`, `omega` for the
bound), hence `i = j` (`Fin.ext`, `omega`).

## 3. The kernel on the circle

### 3.1 Private trigonometric identities
Let `e = exp (((x / 2 : ℝ) : ℂ) * I)`.  Facts: `exp ((x : ℂ) * I) = e ^ 2` (`← Complex.exp_nat_mul`
or `← Complex.exp_add`, `push_cast; ring_nf`), `exp (-(((x / 2 : ℝ) : ℂ) * I)) = e⁻¹`
(`Complex.exp_neg`), `e ≠ 0` (`Complex.exp_ne_zero`), and the definitions
`Complex.sin z = (exp (-z * I) - exp (z * I)) * I / 2`, `Complex.cos z = (exp (z * I) + exp (-z * I)) / 2`
with `Complex.ofReal_sin`, `Complex.ofReal_cos`.
* `exp_mul_I_sub_one_eq`: `2 I e ((e⁻¹ - e) I / 2) = -(1 - e²) = e² - 1` (`field_simp`,
  `Complex.I_sq`, `ring`).
* `one_add_exp_mul_I_eq`: `2 e (e + e⁻¹)/2 = e² + 1`.
* `exp_mul_I_sub_one_div_one_add` (`cos(x/2) ≠ 0`): by the two identities,
  `(2 I e s)/(2 e c) = I (s/c)` with `s = sin(x/2)`, `c = cos(x/2)` (cast `c ≠ 0` with
  `Complex.ofReal_ne_zero`), and `Real.tan_eq_sin_div_cos`, `Complex.ofReal_div`.

### 3.2 `dirichlet_eval_circle_mul_sin` (all `t`)
`z = exp (t * I)`.  By `eval_dirichlet_mul_sub_one`, `D_n(z) (z - 1) = z^{n+1} - 1`;
`z ^ (n + 1) = exp ((((n + 1) * t : ℝ) : ℂ) * I)` (`← Complex.exp_nat_mul`, `push_cast`, `ring_nf`).
Rewrite `z - 1` and `z^{n+1} - 1` with `exp_mul_I_sub_one_eq` (at `t` and at `(n+1)t`):
`D_n(z) · 2I e_{t/2} sin(t/2) = 2I e_{(n+1)t/2} sin((n+1)t/2)`.  Cancel `2 I e_{t/2} ≠ 0`
(`mul_left_cancel₀`; rearrange with `ring_nf` or `mul_comm`) and use
`e_{(n+1)t/2} = e_{t/2} e_{nt/2}` (`← Complex.exp_add`, `push_cast`, `ring_nf`).  No division by
`sin(t/2)` occurs, so the identity holds for every `t`.

### 3.3 `dirichlet_eval_circle` (`sin(t/2) ≠ 0`)
From 3.2: `D_n(z) = (D_n(z) sin(t/2)) / sin(t/2)` (`eq_div_iff`, cast `≠ 0` by
`Complex.ofReal_ne_zero`), then `mul_div_assoc` and `Complex.ofReal_div`.

### 3.4 Private sign helpers (and M01's `ph` API)
* M01 provides `ph_ofReal` (`ph ↑x = ↑(Real.sign x)`) and `ph_mul_of_norm_eq_one`.
* `sign_div_of_pos`: `rcases lt_trichotomy a 0`; `div_neg_of_neg_of_pos`, `div_pos`, `zero_div`
  with `Real.sign_of_neg`, `Real.sign_of_pos`, `Real.sign_zero`.
* `sign_sin_of_mem_Ioo` (`y ∈ (kπ, (k+1)π)`): `y = (y - kπ) + kπ`, `Real.sin_add_nat_mul_pi`
  (`sin (x + n * π) = (-1) ^ n * sin x`) and `s = sin (y - kπ) > 0`
  (`Real.sin_pos_of_pos_of_lt_pi`, from `hy` by `linarith`).  `rcases Nat.even_or_odd k`:
  `Even.neg_one_pow` gives `sign s = 1 = (-1)^k`; `Odd.neg_one_pow` gives `sign (-s) = -1`.

### 3.5 `ph_dirichlet_eval_circle` (`0 < t < 2π`)
`0 < t/2 < π` so `sin(t/2) > 0` (`Real.sin_pos_of_pos_of_lt_pi`).  Rewrite with
`dirichlet_eval_circle` (`ne_of_gt`), apply M01's `ph_mul_of_norm_eq_one`
(`Complex.norm_exp_ofReal_mul_I`), M01's `ph_ofReal`, and `sign_div_of_pos _ (sin(t/2) > 0)`.

## 4. The signs `σ_*`, `σ_n` for `R = D_n`

### 4.1 `sigmaEven_dirichlet` (`0 < t < 2π`)
Unfold `sigmaEven`: `Real.sign (exp (-(m t I)) * D_{2m}(e^{it})).re`.  Rewrite `D_{2m}(e^{it})`
with `dirichlet_eval_circle` (`sin(t/2) > 0`), with `n = 2m`:
`exp (((↑(2m) * t / 2 : ℝ) : ℂ) * I) * ↑r`, `r = sin((↑(2m)+1)t/2)/sin(t/2)`.  The two exponentials
cancel: `exp (-(m t I)) * exp (((↑(2m) t/2 : ℝ) : ℂ) I) = 1` (`← Complex.exp_add`, `push_cast`,
`ring_nf`, `Complex.exp_zero`).  So the real part is `r` (`one_mul`, `Complex.ofReal_re`) and
`sign r = sign (sin((2m+1)t/2))` by `sign_div_of_pos`; the cast `((2 * m : ℕ) : ℝ) + 1 = 2 * m + 1`
by `push_cast`.

### 4.2 `sigmaEven_dirichlet_of_mem` (`k ≤ 2m`, `t ∈ (2πk/(2m+1), 2π(k+1)/(2m+1))`)
`t > 0` (the left end is `≥ 0`) and `t < 2π` (the right end is `≤ 2π` because `k + 1 ≤ 2m + 1`:
`div_le_iff₀`, `exact_mod_cast`).  By 4.1 it remains `sign (sin ((2m+1)t/2)) = (-1)^k`:
`y = (2m+1)t/2 ∈ (kπ, (k+1)π)` (multiply the bounds by `(2m+1)/2 > 0`: `lt_div_iff₀`,
`div_lt_iff₀`, `nlinarith`/`field_simp; linarith`), then `sign_sin_of_mem_Ioo`.

### 4.3 `sigmaOdd_dirichlet` (`0 < t < π`)
Unfold `sigmaOdd`: `Real.sign (exp (-(n t I)) * D_n(exp (2 t I))).re`.  Write
`exp (2 * t * I) = exp (((2 * t : ℝ) : ℂ) * I)` (`push_cast`) and apply `dirichlet_eval_circle` at
`2t` (`sin(2t/2) = sin t > 0`, `Real.sin_pos_of_pos_of_lt_pi`).  Simplify the real arguments:
`n (2t)/2 = n t`, `(n+1)(2t)/2 = (n+1)t`, `2t/2 = t` (`ring_nf` inside, or
`rw [show (n : ℝ) * (2 * t) / 2 = n * t by ring]` etc.).  The exponentials cancel as in 4.1 and
`sign_div_of_pos` concludes.

### 4.4 `sigmaOdd_dirichlet_of_mem` (`k ≤ n`, `t ∈ (πk/(n+1), π(k+1)/(n+1))`)
As 4.2: `0 < t < π` (`k + 1 ≤ n + 1`) and `(n+1)t ∈ (kπ, (k+1)π)`; `sign_sin_of_mem_Ioo`.

### 4.5 `sigmaEven_dirichlet_jump` (`i < 2m`), `sigmaOdd_dirichlet_jump` (`i < n`)
Even: `s = 2π(i+1)/(2m+1)`, `δ = 2π/(2m+1)`.  `s - δ = 2πi/(2m+1)` and
`s + δ = 2π(i+2)/(2m+1)` (`field_simp; ring`).  Left: `sigmaEven_dirichlet_of_mem (k := i)
(by omega)` after rewriting the interval (`Set.mem_Ioo`, the two identities; cast
`((i + 1 : ℕ) : ℝ) = i + 1` is already in the statement's form).  Right:
`sigmaEven_dirichlet_of_mem (k := i + 1) (by omega)` (`i + 1 ≤ 2m`), then
`pow_succ`, `mul_neg_one`.  Odd: the same with `s = π(i+1)/(n+1)`, `δ = π/(n+1)` and
`sigmaOdd_dirichlet_of_mem` (`i ≤ n`, `i + 1 ≤ n`).  The conclusion has exactly the shape of the
hypotheses `hleft`, `hright` (with `ε = (-1)^i`) of `realTrig_eq_zero_of_jump` (M13): this was
checked by compiling the M13 assembly against these statements.

## 5. Lemma 7.1

### 5.1 `beta_dirichlet_eq_integral` (all `j`)
Unfold `beta`; the prefactor `(2 * π : ℂ)⁻¹` is the same.  Apply
`intervalIntegral.integral_congr_Ioo_of_le (by positivity : (0 : ℝ) ≤ 2 * π)` with, for
`t ∈ Ioo 0 (2π)`: `ph_dirichlet_eval_circle` gives `conj (ph D_n) = conj (e_{nt/2}) · sgn`
(`map_mul`, `Complex.conj_ofReal`), `conj (exp (x I)) = exp (-(x I))` (`← Complex.exp_conj`,
`map_mul`, `Complex.conj_ofReal`, `Complex.conj_I`, `mul_neg`), and
`exp (j t I) exp (-(n t/2) I) = exp (((j - n/2) t : ℝ) I)` (`← Complex.exp_add`, `push_cast`,
`ring_nf`).

### 5.2 `integral_exp_mul_sign_sin_piece`, `intervalIntegrable_exp_mul_sign_sin_piece`,
### `integral_exp_mul_sign_sin_eq_sum`
Let `a k = 2π k/(n+1)` (`ℝ`), `f t = exp (q t I) · ↑(sgn(sin((n+1)t/2)))`, `g t = exp (q t I)`.
* **Piece identity** (all `k`): on `Ioo (a k) (a (k+1))`, `(n+1)t/2 ∈ (kπ, (k+1)π)`
  (multiply the bounds by `(n+1)/2 > 0`), so `f t = (-1)^k g t` (`sign_sin_of_mem_Ioo`; cast
  `(((-1 : ℝ) ^ k : ℝ) : ℂ) = (-1 : ℂ) ^ k` by `push_cast`).
* `integral_exp_mul_sign_sin_piece`: `intervalIntegral.integral_congr_Ioo_of_le (a k ≤ a (k+1))`
  with the piece identity, then `intervalIntegral.integral_const_mul`.
* `intervalIntegrable_exp_mul_sign_sin_piece`: `(fun t => (-1 : ℂ)^k * g t)` is continuous, hence
  `IntervalIntegrable` (`Continuous.intervalIntegrable`), and `IntervalIntegrable.congr_uIoo`
  transfers it to `f` (`Set.uIoo_of_le`, piece identity read backwards).  (No measurability of
  `Real.sign` is needed.)
* `integral_exp_mul_sign_sin_eq_sum`: `a 0 = 0`, `a (n + 1) = 2π` (`push_cast; field_simp`),
  `a (k + 1) = 2π(k+1)/(n+1)` (`push_cast`).  `intervalIntegral.sum_integral_adjacent_intervals`
  (with `a`, `n + 1`, integrability from the previous item) gives
  `∑_{k<n+1} ∫_{a k}^{a(k+1)} f = ∫_{a 0}^{a(n+1)} f = ∫_0^{2π} f`; rewrite each term with
  `integral_exp_mul_sign_sin_piece` (`Finset.sum_congr`).

### 5.3 `integral_exp_mul_I_piece` (`q ≠ 0`)
`c = (q : ℂ) * I ≠ 0` (`mul_ne_zero`, `Complex.ofReal_ne_zero`, `Complex.I_ne_zero`).  Rewrite the
integrand `exp (((q t : ℝ) : ℂ) I) = exp (c * t)` (`push_cast; ring_nf`, under
`intervalIntegral.integral_congr` or `simp_rw`) and apply `integral_exp_mul_complex hc`
(`∫ x in a..b, exp (c * x) = (exp (c * b) - exp (c * a)) / c`).  With `x = 2πq/(n+1)`:
`c * a(k+1) = ((k+1) x) I`, `c * a k = (k x) I` (`push_cast; ring`), and
`exp ((k+1) x I) - exp (k x I) = exp (k x I) (exp (x I) - 1)` (`← Complex.exp_add`, `ring`).

### 5.4 `sum_neg_one_pow_mul_exp`
`r = -exp (x I)`.  Termwise `(-1)^k exp ((k x) I) = r^k`: `exp ((k x) I) = exp (x I) ^ k`
(`← Complex.exp_nat_mul`, `push_cast`, `ring_nf`) and `neg_pow` (`(-a)^k = (-1)^k a^k`).
`r ≠ 1` since `r = 1 ⇒ 1 + exp (x I) = 0` (contradicts `hx`).  `geom_sum_eq hr N`:
`∑ r^k = (r^N - 1)/(r - 1) = (-2)/(-(1 + exp (x I)))` (`hN`), `= 2/(1 + exp (x I))`
(`neg_div_neg_eq`, `ring_nf`).

### 5.5 `neg_exp_pow_eq_neg_one`
`x = 2π(j - n/2)/(n+1)`.  `(-e)^{n+1} = (-1)^{n+1} e^{n+1}` (`neg_pow`) and
`e^{n+1} = exp (((2πj - πn : ℝ) : ℂ) I)` (`← Complex.exp_nat_mul`, `push_cast`, `field_simp`,
`ring_nf`).  Now `exp ((2πj - πn) I) · exp (πn I) = exp (2πj I) = 1`
(`← Complex.exp_add`, `Complex.exp_nat_mul_two_pi_mul_I`) and `exp (πn I) = (-1)^n`
(`Complex.exp_nat_mul`, `Complex.exp_pi_mul_I`), so `exp ((2πj - πn) I) = (-1)^n`
(multiply by `(-1)^n`, `← pow_add`, `← two_mul`, `pow_mul`, `neg_one_sq`).  Finally
`(-1)^{n+1} (-1)^n = (-1)^{2n+1} = -1` (`← pow_add`, `pow_succ`, `pow_mul`, `neg_one_sq`).

### 5.6 `integral_exp_mul_sign_sin_of_ne` (`j ≤ n`, `2j ≠ n`)
`q = j - n/2`; `q ≠ 0` (else `2j = n` as reals, `exact_mod_cast`).  `x = 2πq/(n+1)`.
* **Uses `hj`:** `|q| ≤ n/2` (`abs_le`, `0 ≤ j ≤ n`), so
  `|x/2| = π|q|/(n+1) ≤ π n/(2(n+1)) < π/2`, hence `Real.cos (x/2) > 0`
  (`Real.cos_pos_of_mem_Ioo`), and `1 + exp (x I) ≠ 0` by `one_add_exp_mul_I_eq`
  (`2 e c`, `e ≠ 0`, `c ≠ 0`).
* `integral_exp_mul_sign_sin_eq_sum`, then `integral_exp_mul_I_piece hq` in each term, then
  factor `(exp (x I) - 1)/(q I)` out of the sum (`Finset.sum_mul`, `mul_div_assoc`, `ring_nf`
  termwise via `Finset.sum_congr`), then `sum_neg_one_pow_mul_exp` with
  `hN = neg_exp_pow_eq_neg_one n j` (`x` matches syntactically after `ring_nf`/`congr`), giving
  `2/(1 + e^{ix}) · (e^{ix} - 1)/(qI) = 2 · ((e^{ix} - 1)/(1 + e^{ix}))/(qI)`, and
  `exp_mul_I_sub_one_div_one_add` (`cos(x/2) ≠ 0`): `= 2 I tan(x/2)/(q I) = 2 tan(x/2)/q`
  (`field_simp` with `Complex.I_ne_zero`, `q ≠ 0`).  `x/2 = π q/(n+1)` (`ring`), and the result
  is cast with `push_cast`.

### 5.7 `integral_exp_mul_sign_sin_of_eq` (`2j = n`)
`(j : ℝ) - n/2 = 0` (cast of `hjn`), so the integrand is `↑(sgn(sin((n+1)t/2)))`
(`zero_mul`, `Complex.ofReal_zero`, `zero_mul`, `Complex.exp_zero`, `one_mul`).  Apply
`integral_exp_mul_sign_sin_eq_sum n 0`: each piece is `∫ 1 = 2π/(n+1)`
(`intervalIntegral.integral_const`, `smul_eq_mul`, `ring`), and
`∑_{k<n+1} (-1)^k = 1` by `sum_range_neg_one_pow_of_odd` (`n + 1` odd since `n = 2j`).
`sum_range_neg_one_pow_of_odd`: write `N = 2a + 1` and induct on `a` with
`Finset.sum_range_succ` twice (`(-1)^{2a+1} + (-1)^{2a+2} = 0`: `pow_succ`, `pow_mul`,
`neg_one_sq`).

### 5.8 `lemma7_1` (pinned)
`rw [beta_dirichlet_eq_integral]`, `split_ifs with h`:
* `2j = n`: `integral_exp_mul_sign_sin_of_eq h`; `(2π)⁻¹ · 2π/(n+1) = (n+1)⁻¹` (`push_cast`,
  `field_simp`).
* else: `integral_exp_mul_sign_sin_of_ne hj h`; `(2π)⁻¹ · 2 tan(y)/q = tan(y)/(πq)`
  (`push_cast`, `field_simp`, `ring`), `y = π(j - n/2)/(n+1)`.

### 5.9 `lemma7_1_pos` (pinned)
`rw [lemma7_1 hj]`, `Complex.zero_lt_real.mpr`, `split_ifs`: `(n+1)⁻¹ > 0` (`positivity`).
Otherwise `q = j - n/2 ≠ 0`, `|q| ≤ n/2`, `y = πq/(n+1)`, `|y| < π/2`:
`q > 0`: `0 < y < π/2`, `Real.tan_pos_of_pos_of_lt_pi_div_two`, `πq > 0`, `div_pos`;
`q < 0`: `-(π/2) < y < 0`, `Real.tan_neg_of_neg_of_pi_div_two_lt`, `πq < 0`,
`div_pos_of_neg_of_neg`.

### 5.10 `ofReal_re_beta_dirichlet`, `re_beta_dirichlet_pos`
* `(isRefPoly_dirichlet n).im_beta j` (M02's `IsRefPoly.im_beta`; or `lemma2_1_im` with
  `hR : ∀ j, ((dirichlet n).coeff j).im = 0` from `coeff_dirichlet`) gives
  `(beta (dirichlet n) j).im = 0`; conclude with `Complex.ext` (`Complex.ofReal_re`,
  `Complex.ofReal_im`).
* `(Complex.pos_iff.mp (lemma7_1_pos hj)).1`.

## 6. Corollary 7.2

### 6.1 `l1Norm_dirichlet_eq_sum`
`theorem1_1_eq (natDegree_dirichlet_le n) (isRefPoly_dirichlet n).coeff_nonneg` (M10, pinned):
`l1Norm D_n = ∑ (β_j).re ‖D_n.coeff j‖`; for `j ∈ range (n+1)`, `‖D_n.coeff j‖ = 1`
(`coeff_dirichlet`, `ite_eq_left`, `norm_one`), `mul_one` (`Finset.sum_congr rfl`).

### 6.2 `sum_beta_dirichlet_mul_le`
`theorem1_1_weighted (isRefPoly_dirichlet n) (fun j hj => (lemma7_1_pos hj).le) hp` (M10, pinned).

### 6.3 `corollary7_2` (pinned)
`l1Norm D_n = ∑ (β_j).re ≤ ∑ (β_j).re ‖a_j‖ ≤ l1Norm p`: `l1Norm_dirichlet_eq_sum`,
`Finset.sum_le_sum` with `le_mul_of_one_le_right (re_beta_dirichlet_pos hj).le (ha j hj)`
(`j ∈ range (n+1) ↔ j ≤ n`: `Finset.mem_range`, `Nat.lt_succ_iff`), and
`sum_beta_dirichlet_mul_le hp`.

## 7. Tested recipes

The following proofs (from the referee report `reviews/rv6_M11-M13.md`, Appendix B.6) compile with
no warning and no `sorry` in this tree, in a test file with the header `module` /
`public import WeightedL1` / `@[expose] public section` / `open Complex Polynomial Real Metric` /
`open scoped ComplexConjugate ComplexOrder` / `namespace WL1`: `coeff_dirichlet` (§2.1),
`coeff_dirichlet_comp` (§2.6), `neg_exp_pow_eq_neg_one` (§5.5), `sum_neg_one_pow_mul_exp`
(§5.4), `sign_sin_of_mem_Ioo` (§3.4), `sigmaEven_dirichlet_jump` from
`sigmaEven_dirichlet_of_mem` (§4.5; the odd jump is identical with `π/(n+1)`).

```lean
example (n j : ℕ) : (dirichlet n).coeff j = if j ≤ n then 1 else 0 := by
  simp only [dirichlet, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]; simp

example (n j : ℕ) (w : ℂ) :
    ((dirichlet n).comp (C w * X)).coeff j = if j ≤ n then w ^ j else 0 := by
  simp only [dirichlet, Polynomial.sum_comp, Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp

example (n j : ℕ) :
    (-exp (((2 * π * (j - n / 2) / (n + 1) : ℝ) : ℂ) * I)) ^ (n + 1) = -1 := by
  rw [neg_pow, ← Complex.exp_nat_mul]
  have h1 : ((n + 1 : ℕ) : ℂ) * (((2 * π * (j - n / 2) / (n + 1) : ℝ) : ℂ) * I) =
      j * (2 * π * I) - n * (π * I) := by
    have : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast; field_simp
  rw [h1, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]
  have : ((-1 : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [pow_succ]; field_simp

example {N : ℕ} {x : ℝ} (hx : 1 + exp ((x : ℂ) * I) ≠ 0)
    (hN : (-exp ((x : ℂ) * I)) ^ N = -1) :
    ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * exp (((k * x : ℝ) : ℂ) * I) =
      2 / (1 + exp ((x : ℂ) * I)) := by
  have hterm : ∀ k : ℕ, (-1 : ℂ) ^ k * exp (((k * x : ℝ) : ℂ) * I) = (-exp ((x : ℂ) * I)) ^ k :=
    fun k => by
      rw [neg_pow (cexp ((x : ℂ) * I)), ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hr : -exp ((x : ℂ) * I) ≠ 1 := fun h => hx (by linear_combination -h)
  simp_rw [hterm]
  rw [geom_sum_eq hr N, hN]
  have : -exp ((x : ℂ) * I) - 1 = -(1 + exp ((x : ℂ) * I)) := by ring
  rw [this]; field_simp; ring

example {k : ℕ} {y : ℝ} (hy : y ∈ Set.Ioo (k * π) ((k + 1) * π)) :
    Real.sign (Real.sin y) = (-1) ^ k := by
  obtain ⟨h1, h2⟩ := hy
  have hs : 0 < Real.sin (y - k * π) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hy' : Real.sin y = (-1) ^ k * Real.sin (y - k * π) := by
    rw [← Real.sin_add_nat_mul_pi]; ring_nf
  rw [hy']
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, one_mul, Real.sign_of_pos hs]
  · rw [ho.neg_one_pow, neg_one_mul, Real.sign_of_neg (by linarith)]

example {m i : ℕ} (hi : i < 2 * m) :
    (∀ t ∈ Set.Ioo (2 * π * (i + 1) / (2 * m + 1) - 2 * π / (2 * m + 1))
        (2 * π * (i + 1) / (2 * m + 1)), sigmaEven m (dirichlet (2 * m)) t = (-1) ^ i) ∧
      ∀ t ∈ Set.Ioo (2 * π * (i + 1) / (2 * m + 1))
        (2 * π * (i + 1) / (2 * m + 1) + 2 * π / (2 * m + 1)),
        sigmaEven m (dirichlet (2 * m)) t = -(-1) ^ i := by
  constructor
  · intro t ht
    apply sigmaEven_dirichlet_of_mem (k := i) (by omega)
    have : 2 * π * (i + 1) / (2 * m + 1) - 2 * π / (2 * m + 1) = 2 * π * i / (2 * m + 1) := by
      ring
    rwa [this] at ht
  · intro t ht
    rw [sigmaEven_dirichlet_of_mem (k := i + 1) (by omega), pow_succ]
    · ring
    · have : 2 * π * (i + 1) / (2 * m + 1) + 2 * π / (2 * m + 1) =
          2 * π * ((i + 1 : ℕ) + 1) / (2 * m + 1) := by push_cast; ring
      rw [this] at ht; push_cast at ht ⊢; exact ht
```

## 8. NOTEBOOK candidates

* **N11-1 (G).** TeX lines 928–933.  *Printed:* "since `(-e^{ix})^N = -1`,
  `(e^{ix}-1)/(iq) ∑_{k=0}^{N-1} (-e^{ix})^k = (e^{ix}-1)/(iq) · 2/(1+e^{ix})`".  *Correct:* two
  facts are used silently: (a) `(-e^{ix})^N = (-1)^N e^{2πiq} = (-1)^{n+1} (-1)^n = -1` because
  `2q = 2j - n ≡ n (mod 2)`; (b) the geometric sum formula needs `-e^{ix} ≠ 1`, i.e.
  `1 + e^{ix} ≠ 0`, which holds because `|x| = 2π|j - n/2|/(n+1) < π` for `0 ≤ j ≤ n` (this is
  where `0 ≤ j ≤ n` is used; the same bound gives `cos(x/2) ≠ 0` in the last step, line 934).
  *Why:* `neg_exp_pow_eq_neg_one`, `integral_exp_mul_sign_sin_of_ne`.
* **N11-2 (D, optional; not a paper issue).** TeX lines 905–911.  The formalization uses the
  division-free identity `D_n(e^{it}) sin(t/2) = e^{int/2} sin(Nt/2)`, valid for all `t`
  (`dirichlet_eval_circle_mul_sin`), instead of `(e^{iNt}-1)/(e^{it}-1)` on `(0, 2π)`.  A route
  choice; the referee (`rv6`) recommends not filing it as a NOTEBOOK entry.
* **N11-3 (S).** TeX lines 883–895.  *Remark:* the closed formula of Lemma 7.1 holds for every
  `j ∈ ℕ` (not only `j ≤ n`): `1 + e^{ix} ≠ 0` and `cos(x/2) ≠ 0` also hold for `j > n` because
  `2j - n` and `(n+1)(2k+1)` have different parities.  Not needed; the pinned statement keeps
  `j ≤ n` and the proof uses it for these two non-vanishing facts.  (Low priority; may be
  dropped.)
* **N11-4 (D).** The a.e. identity (7.2) `s_n(e^{it}) = e^{int/2} sgn(sin(Nt/2))` is used on the
  open interval `(0, 2π)`, with `ph 0 = 0` matching `sgn 0 = 0` at the interior zeros, so it is an
  everywhere identity there (`ph_dirichlet_eval_circle`).

## 9. Requests

* **M01/M02 (A):** `ph_ofReal`, `ph_mul_of_norm_eq_one`, `IsRefPoly.im_beta` — all present on
  `bp/bp-A` with the forms quoted above.
* **M10 (E):** `theorem1_1_weighted`, `theorem1_1_eq` as pinned.
* No other requests.  No change to `Defs.lean`.
* **Tau Ceti:** searched `TauCeti/Analysis/Polynomial/*`, `…/Trigonometric/*`, `…/Fourier/*`
  at `v4.36.0`; nothing replaces a substantial part of this module (`Polynomial.l1Norm` there is
  the coefficient norm; no Dirichlet kernel identities).  No vendoring requested.

## 10. Lean statements

Verbatim copy of `WeightedL1/Dirichlet.lean` (statements with `sorry`).

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Arbitrary

/-!
# M11. The Dirichlet kernel

The Dirichlet kernel on the circle, Lemma 7.1 and Corollary 7.2 (blueprint M11).

## Main results

* `dirichlet_eval_circle`: `D_n(e^{it}) = e^{int/2} sin((n+1)t/2) / sin(t/2)`.
* `sigmaEven_dirichlet`, `sigmaOdd_dirichlet`: the explicit signs `σ_*` and `σ_n` for `R = D_n`,
  and `sigmaEven_dirichlet_of_mem`, `sigmaOdd_dirichlet_of_mem`: their constant values between
  consecutive zeros (used for the sign changes in Lemmas 7.5 and 7.7).
* `lemma7_1`, `lemma7_1_pos`: the weights `β_j(D_n)` and their positivity.
* `corollary7_2`: the inequality (1.4) of Corollary 1.2.
* Polynomial API used by M13: `coeff_dirichlet`, `isRefPoly_dirichlet`,
  `coeff_dirichlet_comp`, `dirichlet_eval_exp_two_pi`, `injective_exp_two_pi_mul_div`.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The Dirichlet kernel as a polynomial -/

/-- The coefficients of `D_n = ∑_{j=0}^n z^j`: `1` for `j ≤ n` and `0` otherwise. -/
theorem coeff_dirichlet (n j : ℕ) : (dirichlet n).coeff j = if j ≤ n then 1 else 0 := by
  sorry

/-- `D_n` has degree at most `n`. -/
theorem natDegree_dirichlet_le (n : ℕ) : (dirichlet n).natDegree ≤ n := by
  sorry

/-- `D_n ≠ 0`. -/
theorem dirichlet_ne_zero (n : ℕ) : dirichlet n ≠ 0 := by
  sorry

/-- `D_n` is a reference polynomial (1.1) of degree at most `n`. -/
theorem isRefPoly_dirichlet (n : ℕ) : IsRefPoly n (dirichlet n) := by
  sorry

/-- Evaluation of `D_n` as a geometric sum. -/
theorem eval_dirichlet (n : ℕ) (z : ℂ) :
    (dirichlet n).eval z = ∑ j ∈ Finset.range (n + 1), z ^ j := by
  sorry

/-- `D_n(z) (z - 1) = z^{n+1} - 1`. -/
theorem eval_dirichlet_mul_sub_one (n : ℕ) (z : ℂ) :
    (dirichlet n).eval z * (z - 1) = z ^ (n + 1) - 1 := by
  sorry

/-- `D_n(0) = 1`. -/
theorem eval_dirichlet_zero (n : ℕ) : (dirichlet n).eval 0 = 1 := by
  sorry

/-- `D_n(1) = n + 1`. -/
theorem eval_dirichlet_one (n : ℕ) : (dirichlet n).eval 1 = (n : ℂ) + 1 := by
  sorry

/-- The rotated kernel `D_n(w z)` has the coefficients `w^j`, `j ≤ n`. -/
theorem coeff_dirichlet_comp (n j : ℕ) (w : ℂ) :
    ((dirichlet n).comp (C w * X)).coeff j = if j ≤ n then w ^ j else 0 := by
  sorry

/-- The rotated kernel `D_n(w z)` has degree at most `n`. -/
theorem natDegree_dirichlet_comp_le (n : ℕ) (w : ℂ) :
    ((dirichlet n).comp (C w * X)).natDegree ≤ n := by
  sorry

/-- `D_n` vanishes at the nontrivial `(n+1)`-th roots of unity `e^{2πij/(n+1)}`, `1 ≤ j ≤ n`. -/
theorem dirichlet_eval_exp_two_pi {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (dirichlet n).eval (exp (((2 * π * j / (n + 1) : ℝ) : ℂ) * I)) = 0 := by
  sorry

/-- The points `e^{i(2πj/(n+1) - θ)}`, `0 ≤ j ≤ n`, are pairwise distinct. -/
theorem injective_exp_two_pi_mul_div (n : ℕ) (θ : ℝ) :
    Function.Injective fun j : Fin (n + 1) =>
      exp (((2 * π * ((j : ℕ) : ℝ) / (n + 1) - θ : ℝ) : ℂ) * I) := by
  sorry

/-! ### The Dirichlet kernel on the circle -/

/-- `e^{ix} - 1 = 2i e^{ix/2} sin(x/2)`. -/
private theorem exp_mul_I_sub_one_eq (x : ℝ) :
    exp ((x : ℂ) * I) - 1 = 2 * I * exp (((x / 2 : ℝ) : ℂ) * I) * ((Real.sin (x / 2) : ℝ) : ℂ) := by
  sorry

/-- `1 + e^{ix} = 2 e^{ix/2} cos(x/2)`. -/
private theorem one_add_exp_mul_I_eq (x : ℝ) :
    1 + exp ((x : ℂ) * I) = 2 * exp (((x / 2 : ℝ) : ℂ) * I) * ((Real.cos (x / 2) : ℝ) : ℂ) := by
  sorry

/-- `(e^{ix} - 1) / (1 + e^{ix}) = i tan(x/2)` when `cos(x/2) ≠ 0`. -/
private theorem exp_mul_I_sub_one_div_one_add {x : ℝ} (hx : Real.cos (x / 2) ≠ 0) :
    (exp ((x : ℂ) * I) - 1) / (1 + exp ((x : ℂ) * I)) = I * ((Real.tan (x / 2) : ℝ) : ℂ) := by
  sorry

/-- The closed form of `D_n` on the circle, valid for every `t`:
`D_n(e^{it}) sin(t/2) = e^{int/2} sin((n+1)t/2)`. -/
theorem dirichlet_eval_circle_mul_sin (n : ℕ) (t : ℝ) :
    (dirichlet n).eval (exp ((t : ℂ) * I)) * ((Real.sin (t / 2) : ℝ) : ℂ) =
      exp (((n * t / 2 : ℝ) : ℂ) * I) * ((Real.sin ((n + 1) * t / 2) : ℝ) : ℂ) := by
  sorry

/-- `D_n(e^{it}) = e^{int/2} sin((n+1)t/2) / sin(t/2)` when `sin(t/2) ≠ 0` (proof of Lemma 7.1,
TeX line 905). -/
theorem dirichlet_eval_circle {n : ℕ} {t : ℝ} (ht : Real.sin (t / 2) ≠ 0) :
    (dirichlet n).eval (exp ((t : ℂ) * I)) =
      exp (((n * t / 2 : ℝ) : ℂ) * I) *
        ((Real.sin ((n + 1) * t / 2) / Real.sin (t / 2) : ℝ) : ℂ) := by
  sorry

/-- `sign (a / b) = sign a` for `b > 0`. -/
private theorem sign_div_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Real.sign (a / b) = Real.sign a := by
  sorry

/-- The sign of `sin` on `(kπ, (k+1)π)` is `(-1)^k`. -/
private theorem sign_sin_of_mem_Ioo {k : ℕ} {y : ℝ} (hy : y ∈ Set.Ioo (k * π) ((k + 1) * π)) :
    Real.sign (Real.sin y) = (-1) ^ k := by
  sorry

/-- The phase of `D_n` on the circle (TeX line 909): for `0 < t < 2π`,
`ph(D_n(e^{it})) = e^{int/2} sgn(sin((n+1)t/2))`. -/
theorem ph_dirichlet_eval_circle {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht : t < 2 * π) :
    ph ((dirichlet n).eval (exp ((t : ℂ) * I))) =
      exp (((n * t / 2 : ℝ) : ℂ) * I) * ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) := by
  sorry

/-! ### The signs `σ_*` and `σ_n` of the Dirichlet kernel -/

/-- `σ_*` of (4.2) for `R = D_{2m}`: `σ_*(t) = sgn(sin((2m+1)t/2))` for `0 < t < 2π`. -/
theorem sigmaEven_dirichlet {m : ℕ} {t : ℝ} (ht0 : 0 < t) (ht : t < 2 * π) :
    sigmaEven m (dirichlet (2 * m)) t = Real.sign (Real.sin ((2 * m + 1) * t / 2)) := by
  sorry

/-- `σ_*` for `R = D_{2m}` equals `(-1)^k` between the consecutive zeros `2πk/(2m+1)` and
`2π(k+1)/(2m+1)`, `0 ≤ k ≤ 2m` (TeX lines 1249–1256). -/
theorem sigmaEven_dirichlet_of_mem {m k : ℕ} (hk : k ≤ 2 * m) {t : ℝ}
    (ht : t ∈ Set.Ioo (2 * π * k / (2 * m + 1)) (2 * π * (k + 1) / (2 * m + 1))) :
    sigmaEven m (dirichlet (2 * m)) t = (-1) ^ k := by
  sorry

/-- `σ_n` of (5.4) for `R = D_n`: `σ_n(t) = sgn(sin((n+1)t))` for `0 < t < π`. -/
theorem sigmaOdd_dirichlet {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht : t < π) :
    sigmaOdd n (dirichlet n) t = Real.sign (Real.sin ((n + 1) * t)) := by
  sorry

/-- `σ_n` for `R = D_n` equals `(-1)^k` between the consecutive zeros `πk/(n+1)` and
`π(k+1)/(n+1)`, `0 ≤ k ≤ n` (TeX lines 1465–1476, restricted to `(0, π)`). -/
theorem sigmaOdd_dirichlet_of_mem {n k : ℕ} (hk : k ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo (π * k / (n + 1)) (π * (k + 1) / (n + 1))) :
    sigmaOdd n (dirichlet n) t = (-1) ^ k := by
  sorry

/-- The sign change of `σ_*` (`R = D_{2m}`) at `s = 2π(i+1)/(2m+1)`, `i < 2m`: `(-1)^i` on
`(s - 2π/(2m+1), s)` and `-(-1)^i` on `(s, s + 2π/(2m+1))` (TeX lines 1249–1256; the form of
the hypotheses of `realTrig_eq_zero_of_jump`, M13). -/
theorem sigmaEven_dirichlet_jump {m i : ℕ} (hi : i < 2 * m) :
    (∀ t ∈ Set.Ioo (2 * π * (i + 1) / (2 * m + 1) - 2 * π / (2 * m + 1))
        (2 * π * (i + 1) / (2 * m + 1)), sigmaEven m (dirichlet (2 * m)) t = (-1) ^ i) ∧
      ∀ t ∈ Set.Ioo (2 * π * (i + 1) / (2 * m + 1))
        (2 * π * (i + 1) / (2 * m + 1) + 2 * π / (2 * m + 1)),
        sigmaEven m (dirichlet (2 * m)) t = -(-1) ^ i := by
  sorry

/-- The sign change of `σ_n` (`R = D_n`) at `s = π(i+1)/(n+1)`, `i < n`: `(-1)^i` on
`(s - π/(n+1), s)` and `-(-1)^i` on `(s, s + π/(n+1))` (TeX lines 1465–1476). -/
theorem sigmaOdd_dirichlet_jump {n i : ℕ} (hi : i < n) :
    (∀ t ∈ Set.Ioo (π * (i + 1) / (n + 1) - π / (n + 1)) (π * (i + 1) / (n + 1)),
        sigmaOdd n (dirichlet n) t = (-1) ^ i) ∧
      ∀ t ∈ Set.Ioo (π * (i + 1) / (n + 1)) (π * (i + 1) / (n + 1) + π / (n + 1)),
        sigmaOdd n (dirichlet n) t = -(-1) ^ i := by
  sorry

/-! ### Lemma 7.1 -/

/-- `β_j(D_n) = (2π)⁻¹ ∫₀^{2π} e^{i(j - n/2)t} sgn(sin((n+1)t/2)) dt` (TeX line 914). -/
theorem beta_dirichlet_eq_integral (n j : ℕ) :
    beta (dirichlet n) j = (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      exp ((((j - n / 2 : ℝ) * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) := by
  sorry

/-- On the `k`-th interval `(2πk/(n+1), 2π(k+1)/(n+1))`, `sgn(sin((n+1)t/2)) = (-1)^k`, so the
integral of `e^{iqt} sgn(sin((n+1)t/2))` over it is `(-1)^k ∫ e^{iqt}`. -/
theorem integral_exp_mul_sign_sin_piece (n k : ℕ) (q : ℝ) :
    ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
        exp (((q * t : ℝ) : ℂ) * I) * ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      (-1 : ℂ) ^ k * ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
        exp (((q * t : ℝ) : ℂ) * I) := by
  sorry

/-- The integrand of (7.3) is interval integrable on the `k`-th interval. -/
theorem intervalIntegrable_exp_mul_sign_sin_piece (n k : ℕ) (q : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => exp (((q * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ))
      MeasureTheory.volume (2 * π * k / (n + 1)) (2 * π * (k + 1) / (n + 1)) := by
  sorry

/-- Splitting the integral of (7.3) into the `n + 1` intervals `(2πk/(n+1), 2π(k+1)/(n+1))` on
which `sgn(sin((n+1)t/2)) = (-1)^k` (TeX lines 921–927). -/
theorem integral_exp_mul_sign_sin_eq_sum (n : ℕ) (q : ℝ) :
    ∫ t in (0 : ℝ)..2 * π, exp (((q * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k *
        ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
          exp (((q * t : ℝ) : ℂ) * I) := by
  sorry

/-- The integral of `e^{iqt}` over the `k`-th interval, `q ≠ 0`, with `x = 2πq/(n+1)`:
`e^{ikx} (e^{ix} - 1) / (iq)` (TeX line 926). -/
theorem integral_exp_mul_I_piece {q : ℝ} (hq : q ≠ 0) (n k : ℕ) :
    ∫ t in (2 * π * k / (n + 1) : ℝ)..(2 * π * (k + 1) / (n + 1) : ℝ),
        exp (((q * t : ℝ) : ℂ) * I) =
      exp (((k * (2 * π * q / (n + 1)) : ℝ) : ℂ) * I) *
        (exp (((2 * π * q / (n + 1) : ℝ) : ℂ) * I) - 1) / ((q : ℂ) * I) := by
  sorry

/-- The alternating geometric sum `∑_{k<N} (-1)^k e^{ikx} = 2 / (1 + e^{ix})` when
`(-e^{ix})^N = -1` and `1 + e^{ix} ≠ 0` (TeX lines 928–933). -/
theorem sum_neg_one_pow_mul_exp {N : ℕ} {x : ℝ} (hx : 1 + exp ((x : ℂ) * I) ≠ 0)
    (hN : (-exp ((x : ℂ) * I)) ^ N = -1) :
    ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * exp (((k * x : ℝ) : ℂ) * I) =
      2 / (1 + exp ((x : ℂ) * I)) := by
  sorry

/-- `(-e^{ix})^{n+1} = -1` for `x = 2π(j - n/2)/(n+1)`, `j ∈ ℕ` (TeX line 928). -/
theorem neg_exp_pow_eq_neg_one (n j : ℕ) :
    (-exp (((2 * π * (j - n / 2) / (n + 1) : ℝ) : ℂ) * I)) ^ (n + 1) = -1 := by
  sorry

/-- The integral (7.3) for `j ≠ n/2`: `2 tan(π(j - n/2)/(n+1)) / (j - n/2)` (TeX lines
917–937). -/
theorem integral_exp_mul_sign_sin_of_ne {n j : ℕ} (hj : j ≤ n) (hjn : 2 * j ≠ n) :
    ∫ t in (0 : ℝ)..2 * π, exp ((((j - n / 2 : ℝ) * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      ((2 * Real.tan (π * (j - n / 2) / (n + 1)) / (j - n / 2) : ℝ) : ℂ) := by
  sorry

/-- `∑_{k<N} (-1)^k = 1` for odd `N`. -/
private theorem sum_range_neg_one_pow_of_odd {N : ℕ} (hN : Odd N) :
    ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k = 1 := by
  sorry

/-- The integral (7.3) for `j = n/2`: `2π/(n+1)` (TeX lines 944–951). -/
theorem integral_exp_mul_sign_sin_of_eq {n j : ℕ} (hjn : 2 * j = n) :
    ∫ t in (0 : ℝ)..2 * π, exp ((((j - n / 2 : ℝ) * t : ℝ) : ℂ) * I) *
        ((Real.sign (Real.sin ((n + 1) * t / 2)) : ℝ) : ℂ) =
      ((2 * π / (n + 1) : ℝ) : ℂ) := by
  sorry

/-- **Lemma 7.1** (p. 13): the weights of the Dirichlet kernel,
`β_j(D_n) = tan(π(j - n/2)/(n+1)) / (π(j - n/2))` for `j ≠ n/2` and `β_{n/2}(D_n) = 1/(n+1)`. -/
theorem lemma7_1 {n j : ℕ} (hj : j ≤ n) :
    beta (dirichlet n) j =
      ((if 2 * j = n then ((n : ℝ) + 1)⁻¹
        else Real.tan (π * ((j : ℝ) - n / 2) / (n + 1)) / (π * ((j : ℝ) - n / 2)) : ℝ) : ℂ) := by
  sorry

/-- **Lemma 7.1** (p. 13): `β_j(D_n) > 0` for `0 ≤ j ≤ n`. -/
theorem lemma7_1_pos {n j : ℕ} (hj : j ≤ n) : 0 < beta (dirichlet n) j := by sorry

/-- The weights of `D_n` are real (Lemma 2.1 (1)). -/
theorem ofReal_re_beta_dirichlet (n j : ℕ) :
    (((beta (dirichlet n) j).re : ℝ) : ℂ) = beta (dirichlet n) j := by
  sorry

/-- `Re β_j(D_n) > 0` for `0 ≤ j ≤ n`. -/
theorem re_beta_dirichlet_pos {n j : ℕ} (hj : j ≤ n) : 0 < (beta (dirichlet n) j).re := by
  sorry

/-! ### Corollary 7.2 -/

/-- `‖D_n‖_{L¹} = ∑_{j=0}^n β_j(D_n)` (Lemma 2.2 / Theorem 1.1 with `p = R = D_n`). -/
theorem l1Norm_dirichlet_eq_sum (n : ℕ) :
    l1Norm (dirichlet n) = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re := by
  sorry

/-- The weighted inequality (1.3) for `R = D_n`: `∑_j β_j(D_n) |a_j| ≤ ‖p‖_{L¹}`. -/
theorem sum_beta_dirichlet_mul_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖ ≤ l1Norm p := by
  sorry

/-- **Corollary 7.2** (p. 14), which is the inequality (1.4) of **Corollary 1.2**: if
`|a_j| ≥ 1` for `0 ≤ j ≤ n`, then `‖p‖_{L¹} ≥ ‖D_n‖_{L¹}`. -/
theorem corollary7_2 {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) :
    l1Norm (dirichlet n) ≤ l1Norm p := by sorry

end WL1
```

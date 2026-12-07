# M06 — Taylor coefficients of the tangent (`WeightedL1/TanSeries.lean`)

**Paper.** Lemma 2.6 (p. 7, TeX 457–511: the domination `|η_k| ≤ α_k`, `α_k ≥ 0`); Lemma 3.4
(p. 16, TeX 1059–1140, phase rigidity, pinned); the positivity facts and truncations used in Lemmas 3.5 / 3.7
(TeX 1184, 1208–1212, 1391, 1418, 1430–1435).

**Depends on.** M04 (`Jets.lean`): `HasJet`, `compJet`, `mk_coeff`, `HasJet.comp`,
`hasJet_const`, `hasJet_sum_monomial`, `HasJet.add`, `hasJet_iff_taylorCoeff`.  M00:
`taylorCoeff`.

**Provides** (README §5 names in bold; all in namespace `WL1`):

| name | content |
|---|---|
| **`tanPoly`** (skeleton def, `ℕ → ℕ[X]`) | `tanPoly 0 = X`, `tanPoly (r+1) = (tanPoly r)' (1 + X²)` |
| **`tanCoeff`** (skeleton def) | `tanCoeff x r = aeval (Real.tan x) (tanPoly r) / r!` |
| `tanJet d x w` (def) | `compJet (fun r => (tanCoeff x r : ℂ)) d w = ∑_{r ≤ d} t_r(x) w^r` |
| `JetMajorized d a b` (def) | `∀ k ≤ d, (‖coeff k a‖ : ℂ) ≤ coeff k b` (`ComplexOrder`) |
| `incrSeries N u` (def) | `∑_{i ∈ Icc 1 N} C (u i) * X ^ i` |
| `tanPoly_zero`, `tanPoly_succ`, `tanPoly_one`, `coeff_tanPoly_succ_zero/_one/_add_two` | recurrences |
| `coeff_tanPoly_eq_zero_of_lt`, `coeff_tanPoly_eq_zero_of_even`, `coeff_tanPoly_pos` | degree, parity, positivity |
| `aeval_nonneg_of_nonneg`, `coeff_mul_pow_le_aeval`, `abs_aeval_le_aeval_abs`, `aeval_le_aeval_of_le` | `ℕ[X]` at real points |
| `tanCoeff_zero_right`, `tanCoeff_one_right`, `tanCoeff_one_pos` | `t_0 = tan x`, `t_1 = 1 + tan² x > 0` |
| **`tanCoeff_nonneg`**, **`tanCoeff_pos`**, **`tanCoeff_zero_even`**, **`tanCoeff_zero_odd_pos`**, `abs_tan_le_tan`, **`abs_tanCoeff_le`** | signs and domination |
| `analyticAt_tan`, `hasDerivAt_tan_one_add_sq`, `iteratedDeriv_tan_eqOn`, **`iteratedDeriv_tan`**, `iteratedDeriv_tan_ofReal` | derivatives of `Complex.tan` |
| **`hasJet_tan_comp`**, `taylorCoeff_tan_comp`, `coeff_zero_tanJet` | jets of `tan ∘ F` |
| `JetMajorized.nonneg/.norm_le_re/.mono/.add/.sum/.mul/.pow`, `jetMajorized_compJet`, `jetMajorized_self_iff`, `jetMajorized_C`, **`tanJet_majorized`**, `le_coeff_tanJet` | majorization lemmas |
| `coeff_pow_eq_zero_of_parity`, **`tanJet_odd`** | parity |
| `coeff_incrSeries`, `coeff_zero_incrSeries`, `coeff_pow_eq_zero_of_lt`, `coeff_pow_self`, `coeff_pow_eq_of_coeff_eq`, `coeff_compJet_eq`, `coeff_one_compJet`, `rescale_compJet`, `rescale_incrSeries`, `eq_norm_of_norm_add_ofReal`, `taylorCoeff_tan_incr`, `phase_rigidity_aux`, `phase_rigidity_series` | Lemma 3.4 machinery |
| **`lemma3_4`** | pinned main result |

**Usage recipes for other owners.**

* *Lemma 2.6 (M08).*  With `x := π μ / 4`, `y := π σ̂(0) / 4` (real, `|x| ≤ y < π/4`), and
  inner functions `F_b := π/4 · h` (polynomial) and `F_G := π/4 · H_*` (analytic on `𝔻`) with jets
  `f_b`, `f_G` of order `d` (from `hasJet_sum_monomial`/`HasJet.const_mul`, resp. the Herglotz
  jet), `taylorCoeff_tan_comp` gives `η_k = coeff k (tanJet d x (mk f_b − C x))` and
  `α_k = coeff k (tanJet d y (mk f_G − C y))` for `k ≤ d`.  Then
  `tanJet_majorized (hxy) (hy) h` with `h : JetMajorized d (mk f_b − C x) (mk f_G − C y)` (check
  `k = 0`: both coefficients `0`; `k ≥ 1`: `‖π/4 · 2 q_k‖ ≤ π/4 · 2 σ̂(k)`) gives
  `(‖η_k‖ : ℂ) ≤ α_k`, and `JetMajorized.nonneg` gives `0 ≤ α_k`.
* *Positivity (Lemma 2.6 pos., Lemmas 3.5/3.7).*  `coeff_zero_tanJet` gives `α_0 = tan y`
  (`Real.tan_pos_of_pos_of_lt_pi_div_two` when `y > 0`); for `1 ≤ k ≤ d`, `le_coeff_tanJet` gives
  `t_1(y) w_k ≤ α_k` with `t_1(y) = 1 + tan² y > 0` (`tanCoeff_one_pos`), so `α_k > 0` when
  `w_k > 0`.
* *Odd case (Lemma 3.7).*  `tanJet_odd` gives `α_{2j} = η_{2j} = 0` for `x = 0`.
* *Truncation (Lemmas 3.5/3.7).*  Two inner functions with the same jet of order `N` have tangent
  compositions with the same jet (`hasJet_tan_comp` gives the same `tanJet`); `taylorCoeff_tan_incr`
  is the bridge to the exact shape `tan(x + ∑_{i=1}^N u_i z^i)` of `lemma3_4`.  **Caution:** a jet
  sequence `f` is arbitrary above degree `N`, so `PowerSeries.mk f - PowerSeries.C x` is in general
  *not* equal to `incrSeries N v` as a power series (only its coefficients `≤ N` agree).  Before
  comparing with `taylorCoeff_tan_incr`, normalise the jet with `HasJet.congr_coeff` to
  `fun k => (if k = 0 then ↑x else 0) + (if k ∈ Finset.Icc 1 N then v k else 0)` (whose
  `mk … - C x` *is* `incrSeries N v`, see §18 step 4), or compare coefficients only up to `N`.
  Alternatively, as the paper does, apply `lemmaB_1` with `F₂ = fun z => ↑x + ∑ v_i z^i`
  (rv3 6.8).

## Overview

**Derivative polynomials.**  `tan' = 1 + tan²`, so `tan^{(r)} = P_r(tan)` with `P_0 = X`,
`P_{r+1} = P_r' · (1 + X²)` (`tanPoly`, natural coefficients).  By induction, the coefficient of
`X^j` in `P_r` vanishes unless `j ≤ r + 1` and `j ≡ r + 1 (mod 2)`, and is positive in those
degrees.  Hence for real `x`:
`t_r(x) := P_r(tan x)/r! ≥ 0` when `tan x ≥ 0`, `> 0` when `tan x > 0`, and
`t_r(0) = P_r(0)/r!` is `0` for even `r` and `> 0` for odd `r`; and `|t_r(x)| ≤ t_r(y)` when
`|x| ≤ y < π/2` (natural coefficients and `|tan x| ≤ tan y`).

**Jets of `tan ∘ F`.**  By `HasJet.comp` (M04), if `F` has the jet `f` of order `d` and
`F 0 = x ∈ ℝ` with `cos x ≠ 0`, then `tan ∘ F` has the jet `tanJet d x (mk f − C x) =
∑_{r ≤ d} t_r(x) (mk f − x)^r` (`hasJet_tan_comp`), because `iteratedDeriv r tan x / r! = t_r(x)`
(`iteratedDeriv_tan_ofReal`; iterated derivatives are global, so the identity
`tan^{(r)} = P_r ∘ tan` is proved as `Set.EqOn` on the open set `{cos ≠ 0}` and differentiated with
`Filter.EventuallyEq.deriv_eq`).

**Majorization** (`JetMajorized d a b`: `|a_k| ≤ b_k`, `b_k` real, `k ≤ d`) is closed under sums,
Cauchy products, powers and `C α · _ ≤ C β · _` with `|α| ≤ β`; hence under `compJet` with
majorized coefficients, and so `tanJet d x u ≼ tanJet d y w` when `|x| ≤ y < π/2` and `u ≼ w`
(`tanJet_majorized`).  This is the core of Lemma 2.6, done around the constant terms instead of at
`0` (README §4; NOTEBOOK C-3).

**Lemma 3.4.**  Algebraic form `phase_rigidity_series`: real `c_r ≥ 0`, `c_1 > 0`,
`c_k > 0` whenever `v_k > 0` (`2 ≤ k ≤ N`), `|u_k| ≤ v_k`, `v_1 > 0`, and
`|coeff k (compJet c N U)| = coeff k (compJet c N V)` for `1 ≤ k ≤ N` (`U = ∑ u_i X^i`,
`V = ∑ v_i X^i`) imply `u_k = v_k e^{ikθ}`.  Proof: the coefficient `1` gives `|u_1| = v_1`;
rotate by `θ = arg u_1` (`PowerSeries.rescale`), so `u_1 = v_1`; then by strong induction on `k`,
`coeff k (compJet c N U) = c_1 u_k + ρ_k` where `ρ_k = ∑_{2 ≤ r ≤ N} c_r [X^k] U^r` only depends
on `u_1, …, u_{k−1}` (`coeff_pow_eq_of_coeff_eq`), hence equals the same expression `≥ 0` for `V`,
and `ρ_k ≥ c_k v_1^k > 0` when `v_k > 0`; equality `|c_1 u_k + ρ_k| = c_1 v_k + ρ_k` with
`|u_k| ≤ v_k` forces `u_k = v_k`.  `lemma3_4` applies it with `c_r = t_r(x)` after
`taylorCoeff_tan_incr`.

## Detailed proofs

Conventions: `PowerSeries` names are qualified (`PowerSeries.coeff k φ`, no ring argument;
`PowerSeries.C`, `PowerSeries.X`, `PowerSeries.mk`, `PowerSeries.rescale`), `Polynomial` is open
(`X`, `C`, `derivative`, `aeval`, `coeff` for `ℕ[X]`).  `open scoped ComplexOrder`: on `ℂ`,
`z ≤ w ↔ z.re ≤ w.re ∧ z.im = w.im` (`Complex.le_def`); `ℂ` is then an ordered ring
(`mul_le_mul`, `mul_nonneg`, `mul_pos`, `Finset.sum_le_sum`, `Finset.sum_nonneg`,
`Finset.single_le_sum` all work — tested), with `Complex.real_le_real : (x : ℂ) ≤ y ↔ x ≤ y`,
`Complex.zero_le_real`, `Complex.zero_lt_real`, `Complex.eq_re_of_ofReal_le : (r : ℂ) ≤ z →
z = z.re`, `Complex.re_eq_norm : z.re = ‖z‖ ↔ 0 ≤ z`.  Parity: `Nat.even_iff : Even n ↔ n % 2 = 0`,
`Nat.odd_iff`, `Nat.not_even_iff_odd`; after rewriting, `omega` handles the arithmetic.

### 1. `tanPoly_zero`, `tanPoly_succ`, `tanPoly_one`

`rfl`, `rfl`; `tanPoly_one`: `rw [tanPoly_succ, tanPoly_zero, derivative_X, one_mul]`.

### 2. `coeff_tanPoly_succ_zero`, `coeff_tanPoly_succ_one`, `coeff_tanPoly_succ_add_two`

Write `p := tanPoly r`.  `tanPoly_succ`, `mul_add`, `mul_one`, `coeff_add`:
`(p' * (1 + X^2)).coeff j = p'.coeff j + (p' * X^2).coeff j`.
* `Polynomial.coeff_derivative : (derivative p).coeff n = p.coeff (n + 1) * (↑n + 1)`.
* `Polynomial.coeff_mul_X_pow (p) (n d) : (p * X ^ n).coeff (d + n) = p.coeff d` for `j = i + 2`;
  for `j = 0, 1`: `Polynomial.coeff_mul_X_pow' : (p * X ^ n).coeff d = if n ≤ d then p.coeff
  (d - n) else 0` gives `0`.
* `j = 0`: `p.coeff 1 * (0 + 1)`; `j = 1`: `p.coeff 2 * (1 + 1)`; `j = i + 2`:
  `p.coeff (i + 3) * (i + 2 + 1) + p.coeff (i + 1) * (i + 1)`.  Close with `push_cast; ring`
  (all in `ℕ`).

### 3. `coeff_tanPoly_eq_zero_of_lt`

Induction on `r` generalizing `j`.  `r = 0`: `tanPoly_zero`, `Polynomial.coeff_X : X.coeff n =
if 1 = n then 1 else 0`, `1 < j` so `ite_eq_right (by omega)` (`if_pos`/`if_neg` are deprecated
in this toolchain; use `ite_eq_left`/`ite_eq_right`, same signatures).  Step (`r + 2 < j`): write
`j = i + 2` (`obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩`), `coeff_tanPoly_succ_add_two`,
both coefficients vanish by IH (`r + 1 < i + 3` and `r + 1 < i + 1`, `omega`); `simp`.  Tested
(merged tree, project linters):

```lean
  induction r generalizing j with
  | zero => rw [tanPoly_zero, Polynomial.coeff_X, ite_eq_right (by omega)]
  | succ r ih =>
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    rw [coeff_tanPoly_succ_add_two, ih (by omega), ih (by omega)]
    simp
```

### 4. `coeff_tanPoly_eq_zero_of_even`

Induction on `r` generalizing `j`.  `r = 0`: `Even j → j ≠ 1` (`Nat.even_iff`, `omega`), then
`coeff_X` as above.  Step, case split on `j` (`rcases j with _ | _ | i`):
* `j = 0`: `coeff_tanPoly_succ_zero`, IH with `Even (r + 1)` (from `Even (r + 1 + 0)`);
* `j = 1`: `coeff_tanPoly_succ_one`, IH with `Even (r + 2)`, `mul_zero`;
* `j = i + 2`: `coeff_tanPoly_succ_add_two`, IH with `Even (r + (i + 3))` and
  `Even (r + (i + 1))` (both from `Even (r + 1 + (i + 2))`; `Nat.even_iff`, `omega`).

### 5. `coeff_tanPoly_pos`

Induction on `r` generalizing `j`.  `r = 0`: `j ≤ 1`, `Odd j` ⟹ `j = 1` (`Nat.odd_iff`, `omega`),
`coeff_X`, `ite_eq_left rfl`, `one_pos` (tested:
`obtain rfl : j = 1 := by rw [Nat.odd_iff] at h; omega` then
`rw [tanPoly_zero, Polynomial.coeff_X, ite_eq_left rfl]; exact one_pos`).  Step (`j ≤ r + 2`, `Odd (r + 1 + j)`):
* `j = 0`: `coeff_tanPoly_succ_zero`, IH at `j = 1` (`1 ≤ r + 1`, `Odd (r + 1)`).
* `j = 1`: `coeff_tanPoly_succ_one`; `Odd (r + 2)` forces `r` odd, so `r ≥ 1` and `2 ≤ r + 1`
  (`omega` after `Nat.odd_iff`); IH at `j = 2`; `Nat.mul_pos two_pos`.
* `j = i + 2` (`i ≤ r`): `coeff_tanPoly_succ_add_two`; the second summand
  `(i + 1) * p.coeff (i + 1)` is positive (IH: `i + 1 ≤ r + 1`, `Odd (r + (i + 1))`;
  `Nat.mul_pos (Nat.succ_pos i)`), the first is `≥ 0`; `Nat.add_pos_right`.

### 6. Polynomials with natural coefficients at real points

Use `Polynomial.aeval_eq_sum_range : aeval x p = ∑ i ∈ range (p.natDegree + 1), p.coeff i • x ^ i`
and `nsmul_eq_mul : n • a = ↑n * a`.
* `aeval_nonneg_of_nonneg`: `Finset.sum_nonneg`, each term `↑(p.coeff i) * t^i ≥ 0`
  (`mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _)`).
* `coeff_mul_pow_le_aeval`: if `j ≤ p.natDegree`, `Finset.single_le_sum (f := fun i =>
  p.coeff i • t ^ i) (fun i _ => …nonneg…) (Finset.mem_range.2 (Nat.lt_succ_of_le h))` and
  `nsmul_eq_mul`; otherwise `p.coeff j = 0` (`Polynomial.coeff_eq_zero_of_natDegree_lt`), so the
  left side is `0` and `aeval_nonneg_of_nonneg` applies.
* `abs_aeval_le_aeval_abs`: `Finset.abs_sum_le_sum_abs`, then each
  `|↑c * t^i| = ↑c * |t|^i` (`abs_mul`, `Nat.abs_cast`, `abs_pow`); `Finset.sum_le_sum` with `le_of_eq`.
* `aeval_le_aeval_of_le`: `Finset.sum_le_sum`, termwise
  `mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst i) (Nat.cast_nonneg _)`.

### 7. `tanCoeff_zero_right`, `tanCoeff_one_right`, `tanCoeff_one_pos`

Unfold `tanCoeff`.  `r = 0`: `tanPoly_zero`, `aeval_X`, `Nat.factorial_zero`, `Nat.cast_one`,
`div_one`.  `r = 1`: `tanPoly_one`, `map_add`, `map_one`, `map_pow`, `aeval_X`,
`Nat.factorial_one`, `div_one`.  Positivity: `rw [tanCoeff_one_right]; positivity`.

### 8. `tanCoeff_nonneg`, `tanCoeff_pos`

* `div_nonneg (aeval_nonneg_of_nonneg _ (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx0 hx))
  (Nat.cast_nonneg _)`.
* `t := Real.tan x > 0` (`Real.tan_pos_of_pos_of_lt_pi_div_two`).  By `coeff_mul_pow_le_aeval`
  at `j = r + 1`: `↑((tanPoly r).coeff (r+1)) * t^(r+1) ≤ aeval t (tanPoly r)`, and the left side is
  `> 0` (`coeff_tanPoly_pos le_rfl ⟨r, by ring⟩`, `Nat.cast_pos`, `pow_pos`).  `div_pos` with
  `Nat.cast_pos.mpr (Nat.factorial_pos r)`.

(rv3 6.7: the endpoint `x = π/2` of `tanCoeff_nonneg` and `le_coeff_tanJet` holds only through
Lean's `Real.tan (π/2) = 0`.  The non-strict hypothesis is kept: it is true, and M08 already passes
`hy.le` to `le_coeff_tanJet`.)

### 9. `tanCoeff_zero_even`, `tanCoeff_zero_odd_pos`

`Real.tan_zero`.  `aeval (0 : ℝ) p = ↑(p.coeff 0)`: from `aeval_eq_sum_range`,
`Finset.sum_eq_single 0` (the other terms have `0 ^ i = 0`, `zero_pow`), `pow_zero`,
`nsmul_eq_mul`, `mul_one` (or Mathlib `Polynomial.coeff_zero_eq_aeval_zero'` if it has the
`algebraMap` form).
* even `r`: `coeff_tanPoly_eq_zero_of_even (by simpa using hr : Even (r + 0))`, `Nat.cast_zero`,
  `zero_div`.
* odd `r`: `coeff_tanPoly_pos (Nat.zero_le _) (by simpa using hr : Odd (r + 0))`; `div_pos`.
  (Alternatively `coeff_mul_pow_le_aeval` with `t = 0`, `j = 0`.)

### 10. `abs_tan_le_tan`, `abs_tanCoeff_le`

* `abs_tan_le_tan`: `|tan x| = tan |x|`: if `0 ≤ x`, `abs_of_nonneg x`, and `tan x ≥ 0`
  (`Real.tan_nonneg_of_nonneg_of_le_pi_div_two`, `x ≤ |x| ≤ y < π/2`); if `x < 0`,
  `|x| = -x`, `Real.tan_neg`, `tan x ≤ 0` so `|tan x| = -tan x = tan (-x)`.  Then
  `tan |x| ≤ tan y` by `Real.strictMonoOn_tan.monotoneOn` on `Set.Ioo (-(π/2)) (π/2)`
  (`|x| ≥ 0 > -(π/2)`, `|x| ≤ y < π/2`, `Real.pi_pos`).
* `abs_tanCoeff_le`: unfold `tanCoeff`; `abs_div`, `Nat.abs_cast`; `div_le_div_of_nonneg_right`
  (`gcongr`); `(abs_aeval_le_aeval_abs _ _).trans (aeval_le_aeval_of_le _ (abs_nonneg _)
  (abs_tan_le_tan hxy hy))`.

### 11. `analyticAt_tan`, `hasDerivAt_tan_one_add_sq`

* `analyticAt_tan`: rewrite `tan` as `fun z => sin z / cos z` and use `AnalyticAt.fun_div`.
  Tested (merged tree, project linters):

```lean
  have e : Complex.tan = fun z => Complex.sin z / Complex.cos z :=
    funext Complex.tan_eq_sin_div_cos
  rw [e]
  exact Complex.analyticAt_sin.fun_div Complex.analyticAt_cos hz
```

* `hasDerivAt_tan_one_add_sq`: `(Complex.hasDerivAt_tan hz).congr_deriv` (`HasDerivAt.congr_deriv`)
  with `1 / cos z ^ 2 = 1 + tan z ^ 2`.  After `field_simp` the needed `linear_combination`
  coefficient is `-1` (rv3 6.2; `linear_combination Complex.sin_sq_add_cos_sq z` fails).  Tested:

```lean
  refine (Complex.hasDerivAt_tan hz).congr_deriv ?_
  rw [Complex.tan_eq_sin_div_cos]
  field_simp
  linear_combination (-1 : ℂ) * Complex.sin_sq_add_cos_sq z
```

### 12. `iteratedDeriv_tan_eqOn`, `iteratedDeriv_tan`, `iteratedDeriv_tan_ofReal`

Let `U := {z : ℂ | Complex.cos z ≠ 0}`; `hU : IsOpen U := isOpen_ne_fun Complex.continuous_cos
continuous_const`.  Induction on `r`.
* `r = 0`: `iteratedDeriv_zero`; `aeval (tan z) X = tan z` (`tanPoly_zero`, `aeval_X`).
* step, `z ∈ U`: `iteratedDeriv_succ : iteratedDeriv (n + 1) f = deriv (iteratedDeriv n f)`;
  `(ih.eventuallyEq_of_mem (hU.mem_nhds hz)).deriv_eq` (`Set.EqOn.eventuallyEq_of_mem`,
  `Filter.EventuallyEq.deriv_eq`) rewrites it to `deriv (fun w => aeval (tan w) (tanPoly r)) z`.
  The chain rule `((tanPoly r).hasDerivAt_aeval (Complex.tan z)).comp z
  (hasDerivAt_tan_one_add_sq hz)` (`Polynomial.hasDerivAt_aeval (q : R[X]) (x : 𝕜) :
  HasDerivAt (fun x => aeval x q) (aeval x (derivative q)) x`, with `R = ℕ`, `𝕜 = ℂ`;
  `HasDerivAt.comp`) gives the derivative `aeval (tan z) (derivative (tanPoly r)) * (1 + tan z ^ 2)`
  (`.deriv`), which is `aeval (tan z) (tanPoly (r + 1))` (`tanPoly_succ`, `map_mul`, `map_add`,
  `map_one`, `map_pow`, `aeval_X`).  **Pitfall** (rv3 6.3): `HasDerivAt.comp` produces the
  function `(fun x => aeval x (tanPoly r)) ∘ Complex.tan`, so `rw [this.deriv]` does not fire on
  `deriv (fun z => aeval (Complex.tan z) (tanPoly r)) z` until the function is restated as that
  composition (`rfl`).  Tested (merged tree, project linters):

```lean
  have hU : IsOpen {z : ℂ | Complex.cos z ≠ 0} :=
    isOpen_ne_fun Complex.continuous_cos continuous_const
  induction r with
  | zero => intro z _; simp [tanPoly_zero]
  | succ r ih =>
    intro z hz
    rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (hU.mem_nhds hz)).deriv_eq]
    have := ((tanPoly r).hasDerivAt_aeval (Complex.tan z)).comp z (hasDerivAt_tan_one_add_sq hz)
    rw [show (fun z => aeval (Complex.tan z) (tanPoly r)) =
      (fun x => aeval x (tanPoly r)) ∘ Complex.tan from rfl, this.deriv, tanPoly_succ]
    simp [map_mul, map_add, map_pow]
```

* `iteratedDeriv_tan hz r := iteratedDeriv_tan_eqOn r hz`.
* `iteratedDeriv_tan_ofReal`: `Complex.cos ↑x = ↑(Real.cos x) ≠ 0` (`← Complex.ofReal_cos`,
  `Complex.ofReal_ne_zero`); `iteratedDeriv_tan`; `Complex.tan ↑x = ↑(Real.tan x)`
  (`← Complex.ofReal_tan`); `Polynomial.aeval_algebraMap_apply ℂ (Real.tan x) (tanPoly r) :
  aeval (algebraMap ℝ ℂ t) p = algebraMap ℝ ℂ (aeval t p)` with `Complex.coe_algebraMap :
  ⇑(algebraMap ℝ ℂ) = ofReal`; finally `tanCoeff`, `Complex.ofReal_div`, `Complex.ofReal_natCast`.
  Tested (rv3 A.4; recompiled against the merged tree):

```lean
  have hc : Complex.cos ↑x ≠ 0 := by
    rw [← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hx
  rw [iteratedDeriv_tan hc, ← Complex.ofReal_tan,
    show ((Real.tan x : ℝ) : ℂ) = algebraMap ℝ ℂ (Real.tan x) from rfl,
    Polynomial.aeval_algebraMap_apply ℂ (Real.tan x) (tanPoly r), Complex.coe_algebraMap,
    tanCoeff, Complex.ofReal_div, Complex.ofReal_natCast]
```

### 13. `hasJet_tan_comp`, `taylorCoeff_tan_comp`, `coeff_zero_tanJet`

* `hasJet_tan_comp`: `hcos' : Complex.cos (F 0) ≠ 0` (`hx`, `← Complex.ofReal_cos`,
  `Complex.ofReal_ne_zero.mpr hcos`).  `have h := hF.comp (analyticAt_tan hcos')`; `rw [hx] at h`
  (only the occurrences of `F 0` change).  Then `h.congr_coeff` (or `convert h using 3`) with
  `(fun r => iteratedDeriv r Complex.tan ↑x / r.factorial) = fun r => (tanCoeff x r : ℂ)`
  (`funext`, `iteratedDeriv_tan_ofReal hcos`); `tanJet` unfolds to `compJet …` by `rfl`.
* `taylorCoeff_tan_comp`: `(hasJet_iff_taylorCoeff hA).mp (hasJet_tan_comp hF hx hcos)` where
  `hA : AnalyticAt ℂ (fun z => Complex.tan (F z)) 0 := (analyticAt_tan hcos').comp hFa`
  (`AnalyticAt.comp (hg : AnalyticAt 𝕜 g (f x)) (hf : AnalyticAt 𝕜 f x) : AnalyticAt 𝕜 (g ∘ f) x`;
  `Function.comp_def`).
* `coeff_zero_tanJet`: unfold `tanJet`, `compJet`; `map_sum`, `PowerSeries.coeff_C_mul`;
  `PowerSeries.coeff 0 (w ^ r) = (PowerSeries.coeff 0 w) ^ r`
  (`PowerSeries.coeff_zero_eq_constantCoeff_apply`, `map_pow`) `= 0 ^ r`; `Finset.sum_range_succ'`:
  the terms `r + 1` vanish (`zero_pow`), the term `r = 0` is `tanCoeff x 0 * 1 = tan x`
  (`tanCoeff_zero_right`).

### 14. Majorization

Write `a_k := PowerSeries.coeff k a`.
* `JetMajorized.nonneg`: `(Complex.zero_le_real.mpr (norm_nonneg _)).trans (h k hk)`.
* `JetMajorized.norm_le_re`: `(Complex.le_def.mp (h k hk)).1` and `Complex.ofReal_re`.
* `JetMajorized.mono`: `fun k hk => h k (hk.trans hd)`.
* `jetMajorized_self_iff`: `→` by `nonneg`.  `←`: for `0 ≤ b_k`, `(‖b_k‖ : ℂ) = b_k`
  (`Complex.re_eq_norm.mpr h0 : b_k.re = ‖b_k‖` and `Complex.eq_re_of_ofReal_le h0 : b_k = ↑b_k.re`),
  so `le_of_eq`.
* `jetMajorized_C`: `PowerSeries.coeff_C`; `k = 0`: `Complex.real_le_real.mpr h`; `k ≠ 0`:
  `norm_zero`, `Complex.ofReal_zero`, `le_rfl`.
* `JetMajorized.add`: `map_add`; `(‖x + y‖ : ℂ) ≤ ↑‖x‖ + ↑‖y‖` (`Complex.real_le_real.mpr
  (norm_add_le _ _)`, `Complex.ofReal_add`), then `add_le_add (h₁ k hk) (h₂ k hk)`.
* `JetMajorized.sum`: `Finset.induction_on s` (empty: `map_zero`/`Finset.sum_empty`, `norm_zero`;
  insert: `Finset.sum_insert`, `add`).  Use `classical`.
* `JetMajorized.mul`: `PowerSeries.coeff_mul : coeff n (φ * ψ) = ∑ p ∈ antidiagonal n, coeff p.1 φ *
  coeff p.2 ψ`.  For `k ≤ d`:
  `(‖∑ p, a₁_{p.1} a₂_{p.2}‖ : ℂ) ≤ ↑(∑ p, ‖a₁_{p.1}‖ ‖a₂_{p.2}‖)` (`norm_sum_le`, `norm_mul`,
  `Complex.real_le_real`) `= ∑ p, ↑‖a₁_{p.1}‖ * ↑‖a₂_{p.2}‖` (`Complex.ofReal_sum`,
  `Complex.ofReal_mul`) `≤ ∑ p, b₁_{p.1} * b₂_{p.2}` (`Finset.sum_le_sum`; for
  `p ∈ antidiagonal k`, `Finset.HasAntidiagonal.mem_antidiagonal` gives `p.1 + p.2 = k`, so
  `p.1, p.2 ≤ d`; then `mul_le_mul (h₁ _ _) (h₂ _ _) (Complex.zero_le_real.mpr (norm_nonneg _))
  (h₁.nonneg _)`).  **Antidiagonal spelling** (rv3 6.6): a bare `Finset.antidiagonal k` elaborates
  to the `Set.IsPWO` version here; write `Finset.HasAntidiagonal.antidiagonal k` in `calc` steps.
  Tested (merged tree, project linters):

```lean
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  calc (‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff p.1 a₁ * PowerSeries.coeff p.2 a₂‖ : ℂ)
      ≤ ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ‖PowerSeries.coeff p.1 a₁‖ * ‖PowerSeries.coeff p.2 a₂‖ : ℝ) : ℂ) := by
        rw [Complex.real_le_real]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (‖PowerSeries.coeff p.1 a₁‖ : ℂ) * ‖PowerSeries.coeff p.2 a₂‖ := by push_cast; rfl
    _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff p.1 b₁ * PowerSeries.coeff p.2 b₂ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        exact mul_le_mul (h₁ _ (by omega)) (h₂ _ (by omega))
          (Complex.zero_le_real.mpr (norm_nonneg _)) (h₁.nonneg (by omega))
```
* `JetMajorized.pow`: induction on `r`; `r = 0`: `pow_zero`, and `1 = PowerSeries.C 1`
  (`map_one`), `jetMajorized_C (by simp : ‖(1:ℂ)‖ ≤ (1:ℝ))` (cast `((1:ℝ):ℂ) = 1`); step:
  `pow_succ`, `ih.mul h`.
* `jetMajorized_compJet`: unfold `compJet`; `JetMajorized.sum` over `Finset.range (n + 1)`; for
  `r ≤ n`: `(jetMajorized_C (hc r hr) d).mul (h.pow r)`.
* `tanJet_majorized`: unfold `tanJet`; `jetMajorized_compJet h` with `c' r := tanCoeff y r`:
  `‖(tanCoeff x r : ℂ)‖ = |tanCoeff x r|` (`Complex.norm_real`, `Real.norm_eq_abs`)
  `≤ tanCoeff y r` (`abs_tanCoeff_le hxy hy r`).
* `le_coeff_tanJet`: unfold; `map_sum`, `PowerSeries.coeff_C_mul`:
  `coeff k (tanJet d y w) = ∑ r ∈ range (d+1), ↑(tanCoeff y r) * coeff k (w ^ r)`.  All terms are
  `≥ 0`: `Complex.zero_le_real.mpr (tanCoeff_nonneg hy0 hy r)` and
  `(((jetMajorized_self_iff.mpr hw).pow r).nonneg hkd)` (then `jetMajorized_self_iff.mp` / `nonneg`),
  `mul_nonneg`.  `Finset.single_le_sum` at `r = 1` (`1 ∈ range (d+1)` since `1 ≤ k ≤ d`) and
  `pow_one`.

### 15. Parity: `coeff_pow_eq_zero_of_parity`, `tanJet_odd`

* `coeff_pow_eq_zero_of_parity`: induction on `r`.  `r = 0`: `pow_zero`, `PowerSeries.coeff_one`;
  `Odd (k + 0)` gives `k ≠ 0`.  Step: `pow_succ`, `PowerSeries.coeff_mul`, `Finset.sum_eq_zero`:
  for `p ∈ antidiagonal k` (`p.1 + p.2 = k`, so `p.1, p.2 ≤ d`): if `Odd (p.1 + r)` the first factor
  is `0` (IH); otherwise `Even (p.1 + r)` (`Nat.not_odd_iff_even`) and then `Even p.2` (from
  `Odd (k + (r + 1))`; `Nat.even_iff`, `Nat.odd_iff`, `omega`), so the second factor is `0` (`hw`).
* `tanJet_odd`: unfold; `map_sum`, `coeff_C_mul`; `Finset.sum_eq_zero`: for each `r`,
  `Nat.even_or_odd r`: even ⟹ `tanCoeff_zero_even` (cast `0`), odd ⟹ `Odd (k + r)` (`k` even) and
  `coeff_pow_eq_zero_of_parity hw r k hk`.  `mul_zero`/`zero_mul`.

### 16. Series without constant term

* `coeff_incrSeries`: unfold; `map_sum`, `PowerSeries.coeff_C_mul_X_pow : coeff n (C x * X ^ k) =
  if n = k then x else 0`; `Finset.sum_ite_eq : ∑ x ∈ s, (if a = x then b x else 0) =
  if a ∈ s then b a else 0`.
* `coeff_zero_incrSeries`: `coeff_incrSeries`, `0 ∉ Icc 1 N` (`Finset.mem_Icc`, `omega`).
* `coeff_pow_eq_zero_of_lt`: `PowerSeries.X_dvd_iff : X ∣ φ ↔ constantCoeff φ = 0`
  (`← PowerSeries.coeff_zero_eq_constantCoeff_apply`) gives `w = X * v`; `mul_pow`;
  `PowerSeries.coeff_X_pow_mul' : coeff d (X ^ n * p) = if n ≤ d then coeff (d - n) p else 0`,
  `ite_eq_right (by omega)`.  Tested (merged tree, project linters):

```lean
  obtain ⟨v, rfl⟩ := PowerSeries.X_dvd_iff.mpr
    (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] : PowerSeries.constantCoeff w = 0)
  rw [mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
```
* `coeff_pow_self`: as above, `w = X * v`, `w ^ k = X ^ k * v ^ k`, `coeff_X_pow_mul'`
  (`k ≤ k`, `k - k = 0`), `coeff 0 (v ^ k) = (coeff 0 v) ^ k` (`coeff_zero_eq_constantCoeff_apply`,
  `map_pow`), and `coeff 1 w = coeff 1 (X * v) = coeff 0 v` (`PowerSeries.coeff_succ_X_mul`).
* `coeff_pow_eq_of_coeff_eq`: `hXk : X ^ k ∣ w - w'` (`PowerSeries.X_pow_dvd_iff`, `map_sub`,
  `hk`); `hX : X ∣ w`, `hX' : X ∣ w'` (`X_dvd_iff`).  Claim `∀ r ≥ 2, X ^ (k + 1) ∣ w ^ r - w' ^ r`
  by `Nat.le_induction`: `r = 2`: `w^2 - w'^2 = (w + w') * (w - w')` (`ring`),
  `pow_succ'`, `mul_dvd_mul (dvd_add hX hX') hXk` (order of factors: `X * X ^ k`);
  `r → r + 1`: `w^(r+1) - w'^(r+1) = w * (w^r - w'^r) + (w - w') * w'^r` (`ring`), first term by
  `dvd_mul_of_dvd_right ih`, second by `X ^ (k+1) ∣ X ^ k * X ∣ (w - w') * w' ^ r`
  (`pow_succ`, `mul_dvd_mul hXk (dvd_pow hX' (by omega))`); `dvd_add`.  Then
  `PowerSeries.X_pow_dvd_iff.mp _ k (Nat.lt_succ_self k)`, `map_sub`, `sub_eq_zero`.
* `coeff_compJet_eq` (no hypothesis on `w` is needed): unfold `compJet`; `map_sum`, `coeff_C_mul`;
  `Finset.range_eq_Ico`; `Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1)` and again
  `(by omega : 1 < N + 1)`; the `r = 0` term is `c 0 * coeff k 1 = 0` (`PowerSeries.coeff_one`,
  `k ≠ 0`), the `r = 1` term is `c 1 * coeff k w` (`pow_one`); `zero_add`.
* `coeff_one_compJet`: `coeff_compJet_eq le_rfl hN`; the sum vanishes:
  `Finset.sum_eq_zero`, for `r ∈ Ico 2 (N+1)` `coeff_pow_eq_zero_of_lt hw (by omega : 1 < r)`.
* `rescale_compJet`: unfold; `map_sum`, `map_mul`, `map_pow`, and `rescale a (C b) = C b`
  (`PowerSeries.ext`, `PowerSeries.coeff_rescale`, `PowerSeries.coeff_C`; `split_ifs`, `pow_zero`).
* `rescale_incrSeries`: `PowerSeries.ext fun k => _`; `PowerSeries.coeff_rescale`,
  `coeff_incrSeries` on both sides; `split_ifs <;> simp`.

### 17. `eq_norm_of_norm_add_ofReal`

`‖(ρ : ℂ)‖ = ρ` (`Complex.norm_of_nonneg hρ.le`), so `h` is `‖a + ↑ρ‖ = ‖a‖ + ‖(ρ : ℂ)‖`, and
`Complex.norm_add_eq_iff : ‖x + y‖ = ‖x‖ + ‖y‖ ↔ x = 0 ∨ y = 0 ∨ x.arg = y.arg` gives three
cases: `a = 0` (then both sides `0`); `(ρ : ℂ) = 0` (impossible, `hρ.ne'`); `a.arg = (↑ρ).arg = 0`
(`Complex.arg_ofReal_of_nonneg hρ.le`), and then `a = ↑‖a‖ * exp (↑a.arg * I) = ↑‖a‖`
(`(Complex.norm_mul_exp_arg_mul_I a).symm`, `Complex.ofReal_zero`, `zero_mul`, `Complex.exp_zero`,
`mul_one`).

### 18. `taylorCoeff_tan_incr`

Let `F z := ↑x + ∑ i ∈ Icc 1 N, u i * z ^ i` and
`f k := (if k = 0 then ↑x else 0) + (if k ∈ Icc 1 N then u k else 0)`.
1. `hJ : HasJet F N f := (hasJet_const (x : ℂ) N).add (hasJet_sum_monomial (Finset.Icc 1 N) u N)`.
2. `hF0 : F 0 = ↑x`: `Finset.sum_eq_zero`, `zero_pow` (`i ≠ 0` for `i ∈ Icc 1 N`), `add_zero`.
3. `hFa : AnalyticAt ℂ F 0 := Differentiable.analyticAt (by fun_prop) 0` (Mathlib
   `Differentiable.analyticAt` for `f : ℂ → E`).
4. `taylorCoeff_tan_comp hFa hJ hF0 hx k hk`, and `PowerSeries.mk f - PowerSeries.C ↑x =
   incrSeries N u` (`PowerSeries.ext`; `map_sub`, `PowerSeries.coeff_mk`, `PowerSeries.coeff_C`,
   `coeff_incrSeries`; `k = 0`: `x + 0 - x = 0` and `0 ∉ Icc 1 N`; `k ≠ 0`: `0 + _ - 0`).

### 19. `phase_rigidity_aux`

Let `U := incrSeries N u`, `V := incrSeries N (fun i => (v i : ℂ))`, `c' r := (c r : ℂ)`;
`coeff 0 U = coeff 0 V = 0` (`coeff_zero_incrSeries`).  `hv0 : ∀ i ∈ Icc 1 N, 0 ≤ v i`
(`(norm_nonneg _).trans (huv i hi)`).  `hVnn : ∀ j, 0 ≤ coeff j V` (`coeff_incrSeries`,
`split_ifs`, `Complex.zero_le_real`).  Prove `∀ k, k ∈ Icc 1 N → u k = v k` by
`Nat.strong_induction_on k`; fix `k ∈ Icc 1 N` (`1 ≤ k ≤ N`, so `1 ≤ N`) and IH.
1. `k = 1`: `hu1`.  Assume `2 ≤ k`.
2. `hlow : ∀ j < k, coeff j U = coeff j V`: `coeff_incrSeries`; if `j ∈ Icc 1 N` then `j < k`
   and IH give `u j = v j`; else both `0`.
3. `hpow : ∀ r ∈ Ico 2 (N+1), coeff k (U ^ r) = coeff k (V ^ r)`: `coeff_pow_eq_of_coeff_eq`.
4. `ρ := ∑ r ∈ Ico 2 (N+1), c' r * coeff k (V ^ r)`.  By `coeff_compJet_eq (1 ≤ k) hN` and steps 3, `coeff_incrSeries`:
   `coeff k (compJet c' N U) = c' 1 * u k + ρ`, `coeff k (compJet c' N V) = c' 1 * ↑(v k) + ρ`.
5. `0 ≤ ρ` (`ComplexOrder`): `Finset.sum_nonneg`, `mul_nonneg (Complex.zero_le_real.mpr (hc r))
   (((jetMajorized_self_iff.mpr fun j _ => hVnn j).pow r).nonneg le_rfl)` (majorization with
   `d := k`).
6. `0 ≤ v k`; `rcases (hv0 k hk).eq_or_lt with h0 | hpos`.
   * `v k = 0`: `‖u k‖ ≤ 0`, `norm_le_zero_iff`: `u k = 0 = ↑(v k)`.
   * `0 < v k`: `0 < c k` (`hcv k ⟨2 ≤ k, k ≤ N⟩ hpos`).  `ρ ≥ c' k * coeff k (V ^ k)`
     (`Finset.single_le_sum` with nonneg terms from step 5, `k ∈ Ico 2 (N+1)`) and
     `coeff k (V ^ k) = (coeff 1 V) ^ k = ↑(v 1) ^ k` (`coeff_pow_self`, `coeff_incrSeries`,
     `1 ∈ Icc 1 N`), so `0 < ρ` (`mul_pos`, `pow_pos`, `Complex.zero_lt_real`).  Write
     `ρ = ↑ρr` with `ρr := ρ.re > 0` (`Complex.eq_re_of_ofReal_le hρ0.le`, `Complex.lt_def`).
     From `heq k hk` and step 4: `‖↑(c 1) * u k + ↑ρr‖ = c 1 * v k + ρr` (both sides cast:
     `push_cast`, `Complex.ofReal_inj`).  Triangle: `‖↑(c 1) * u k + ↑ρr‖ ≤ c 1 * ‖u k‖ + ρr ≤
     c 1 * v k + ρr` (`norm_add_le`, `norm_mul`, `Complex.norm_of_nonneg`, `huv`,
     `mul_le_mul_of_nonneg_left`).  Hence (`linarith`) `‖↑(c 1) * u k‖ + ρr =
     ‖↑(c 1) * u k + ↑ρr‖` and `‖u k‖ = v k` (cancel `c 1 > 0`).  `eq_norm_of_norm_add_ofReal`
     gives `↑(c 1) * u k = ↑‖↑(c 1) * u k‖ = ↑(c 1 * v k)`, so `u k = ↑(v k)`
     (`mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc1.ne')`, `Complex.ofReal_mul`).

**Tactic pitfalls** (rv3 6.4; the mathematics is unaffected).  Comparing
`c₁u_k + ∑_r c_r [z^k]U^r` with `c₁u_k + ρ` by `congr 1`, and proving `0 ≤ ρ` by
`hρ ▸ Finset.sum_nonneg …`, both hit `isDefEq` timeouts (Lean apparently tries to decide
`coeff k (U ^ r) =?= coeff k (V ^ r)` by unfolding the power-series product); introducing `ρ` by
`set` or `obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ∑ … := ⟨_, rfl⟩` does not help by itself.  Use
`Finset.sum_congr` + `rw` for the comparison and `rw [hρ]; exact Finset.sum_nonneg …` for
`0 ≤ ρ`; `hρ.symm ▸ Finset.single_le_sum …` is fine.  A complete tested proof is in the appendix
(A.1).

### 20. `phase_rigidity_series`

If `N = 0`, `Icc 1 0 = ∅`: take `θ = 0`.  Otherwise `1 ≤ N`, `1 ∈ Icc 1 N`.
1. `‖u 1‖ = v 1`: `heq 1`, `coeff_one_compJet` on both sides, `coeff_incrSeries`:
   `↑‖↑(c 1) * u 1‖ = ↑(c 1) * ↑(v 1)`; `norm_mul`, `Complex.norm_of_nonneg (hc 1)`,
   `Complex.ofReal_inj`, cancel `c 1 > 0`.
2. `θ := Complex.arg (u 1)`, `e := Complex.exp (↑(-θ) * I)`; `‖e‖ = 1`
   (`Complex.norm_exp_ofReal_mul_I`); `u' i := e ^ i * u i`.
3. `incrSeries N u' = PowerSeries.rescale e (incrSeries N u)` (`rescale_incrSeries`, symm) and
   `compJet c' N (rescale e U) = rescale e (compJet c' N U)` (`rescale_compJet`, symm); so
   `coeff k (compJet c' N (incrSeries N u')) = e ^ k * coeff k (compJet c' N U)`
   (`PowerSeries.coeff_rescale`), with the same norm (`norm_mul`, `norm_pow`, `one_pow`, `one_mul`).
   Hence `heq` holds for `u'`; `huv` too (`‖u' k‖ = ‖u k‖`).
4. `u' 1 = v 1`: `u 1 = ↑‖u 1‖ * exp (↑θ * I)` (`Complex.norm_mul_exp_arg_mul_I`), so
   `e * u 1 = ↑‖u 1‖ * exp (↑(-θ) * I + ↑θ * I) = ↑‖u 1‖ = ↑(v 1)` (`pow_one`,
   `← Complex.exp_add`, `push_cast`, `neg_mul`, `neg_add_cancel`, `Complex.exp_zero`).
5. `phase_rigidity_aux` gives `u' k = ↑(v k)` for `k ∈ Icc 1 N`.  Since
   `e ^ k = exp (-(↑k * ↑θ * I))` (`← Complex.exp_nat_mul`, `push_cast`, `ring_nf`) and
   `(e ^ k)⁻¹ = exp (↑k * ↑θ * I)` (`Complex.exp_neg`, `inv_inv`):
   `u k = (e ^ k)⁻¹ * u' k = ↑(v k) * exp (↑k * ↑θ * I)` (`inv_mul_cancel_left₀ (pow_ne_zero _
   (Complex.exp_ne_zero _))`, `mul_comm`).

A complete tested proof is in the appendix (A.2).

### 21. `lemma3_4` (pinned)

1. `hcos : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx⟩).ne'`.
2. `c r := tanCoeff x r`; `hc r := tanCoeff_nonneg hx0 hx.le r`; `hc1 := tanCoeff_one_pos x`.
3. `hcv`: for `k ∈ Icc 2 N` with `0 < v k`: `rcases hx0.eq_or_lt with h0 | hpos`.  If `0 = x`:
   `k` is not even (else `hpar h0.symm k (Finset.mem_Icc.mpr ⟨_, _⟩) heven : v k = 0`; the
   anonymous constructor `⟨_, _⟩` alone fails on `Finset.Icc` membership, rv3 6.5), so `Odd k`
   (`Nat.not_even_iff_odd`); `h0 ▸ tanCoeff_zero_odd_pos hodd`.  If `0 < x`:
   `tanCoeff_pos hpos hx k`.
4. `heq'`: for `k ∈ Icc 1 N`, rewrite both sides of `heq k hk` with `taylorCoeff_tan_incr hcos u
   (k ≤ N)` and `taylorCoeff_tan_incr hcos (fun i => (v i : ℂ)) (k ≤ N)` (the function
   `fun z => Complex.tan (↑x + ∑ i ∈ Icc 1 N, (fun i => (v i : ℂ)) i * z ^ i)` is the one in the
   statement up to beta-reduction); `tanJet N x W` is `compJet (fun r => (c r : ℂ)) N W` (`rfl`).
5. `phase_rigidity_series hc hc1 huv hv1 hcv heq'`.  A complete tested proof is in the appendix
   (A.3).

## Appendix: tested proofs of §19–§21

Proof bodies of the scaffold statements of the same name.  A.1 and A.2 are rv3's appendix
proofs; A.3 is rv3's with the `Finset.mem_Icc.mpr` form of step 3.  All three were recompiled
(as `example`s with the scaffold statements) in a `module`-headed file importing the merged
`WeightedL1`, with `-Dweak.linter.mathlibStandardSet=true
-Dweak.linter.unusedVariables.analyzeTactics=true`: no errors, no warnings.

### A.1 `phase_rigidity_aux`

```lean
  have hU0 : PowerSeries.coeff 0 (incrSeries N u) = 0 := coeff_zero_incrSeries N u
  have hV0 : PowerSeries.coeff 0 (incrSeries N fun i => (v i : ℂ)) = 0 :=
    coeff_zero_incrSeries N _
  have hv0 : ∀ i ∈ Finset.Icc 1 N, 0 ≤ v i := fun i hi => (norm_nonneg _).trans (huv i hi)
  have hVnn : ∀ j, 0 ≤ PowerSeries.coeff j (incrSeries N fun i => (v i : ℂ)) := by
    intro j; rw [coeff_incrSeries]; split_ifs with h
    · exact Complex.zero_le_real.mpr (hv0 j h)
    · exact le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro hk
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  have hN : 1 ≤ N := hk1.trans hkN
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · exact hu1
  have hlow : ∀ j < k, PowerSeries.coeff j (incrSeries N u) =
      PowerSeries.coeff j (incrSeries N fun i => (v i : ℂ)) := by
    intro j hj
    rw [coeff_incrSeries, coeff_incrSeries]
    split_ifs with h
    · exact IH j hj h
    · rfl
  have hterm : ∀ r, 0 ≤ (c r : ℂ) *
      PowerSeries.coeff k ((incrSeries N fun i => (v i : ℂ)) ^ r) := fun r =>
    mul_nonneg (Complex.zero_le_real.mpr (hc r))
      (((jetMajorized_self_iff.mpr fun j _ => hVnn j).pow r).nonneg le_rfl)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ∑ r ∈ Finset.Ico 2 (N + 1),
      (c r : ℂ) * PowerSeries.coeff k ((incrSeries N fun i => (v i : ℂ)) ^ r) := ⟨_, rfl⟩
  have e1 : PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N u)) =
      c 1 * u k + ρ := by
    have hs : ∑ r ∈ Finset.Ico 2 (N + 1), (c r : ℂ) * PowerSeries.coeff k (incrSeries N u ^ r) =
        ρ := by
      rw [hρ]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [coeff_pow_eq_of_coeff_eq hU0 hV0 hlow (Finset.mem_Ico.mp hr).1]
    rw [coeff_compJet_eq hk1 hN, coeff_incrSeries, ite_eq_left hk, hs]
  have e2 : PowerSeries.coeff k
      (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => (v i : ℂ))) = c 1 * v k + ρ := by
    rw [coeff_compJet_eq hk1 hN, coeff_incrSeries, ite_eq_left hk, hρ]
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Finset.sum_nonneg fun r _ => hterm r
  rcases (hv0 k hk).eq_or_lt with h0 | hpos
  · have : ‖u k‖ ≤ 0 := h0 ▸ huv k hk
    rw [← h0]; simpa using norm_le_zero_iff.mp this
  · have hck : 0 < c k := hcv k (Finset.mem_Icc.mpr ⟨hk2, hkN⟩) hpos
    have hρpos : 0 < ρ := by
      have hle : (c k : ℂ) * PowerSeries.coeff k ((incrSeries N fun i => (v i : ℂ)) ^ k) ≤ ρ :=
        hρ.symm ▸ Finset.single_le_sum
          (f := fun r => (c r : ℂ) * PowerSeries.coeff k ((incrSeries N fun i => (v i : ℂ)) ^ r))
          (fun r _ => hterm r) (Finset.mem_Ico.mpr ⟨hk2, by omega⟩)
      have hV1 : PowerSeries.coeff 1 (incrSeries N fun i => (v i : ℂ)) = v 1 := by
        rw [coeff_incrSeries, ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)]
      rw [coeff_pow_self hV0, hV1] at hle
      refine lt_of_lt_of_le ?_ hle
      have : (0:ℝ) < c k * v 1 ^ k := mul_pos hck (pow_pos hv1 k)
      exact_mod_cast this
    obtain ⟨ρr, hρr⟩ : ∃ ρr : ℝ, ρ = ρr := ⟨ρ.re, Complex.eq_re_of_ofReal_le hρ0⟩
    have hρr0 : 0 < ρr := by rw [hρr] at hρpos; exact_mod_cast hρpos
    have h := heq k hk
    rw [e1, e2, hρr] at h
    have h' : ‖(c 1 : ℂ) * u k + ρr‖ = c 1 * v k + ρr := by exact_mod_cast h
    have hn1 : ‖(c 1 : ℂ) * u k‖ = c 1 * ‖u k‖ := by
      rw [norm_mul, Complex.norm_of_nonneg (hc 1)]
    have htri := norm_add_le ((c 1 : ℂ) * u k) (ρr : ℂ)
    rw [Complex.norm_of_nonneg hρr0.le, hn1, h'] at htri
    have hle := huv k hk
    have hnorm : ‖u k‖ = v k := by
      refine le_antisymm hle (le_of_mul_le_mul_left ?_ hc1)
      linarith
    have heq2 : ‖(c 1 : ℂ) * u k + ρr‖ = ‖(c 1 : ℂ) * u k‖ + ρr := by
      rw [h', hn1, hnorm]
    have := eq_norm_of_norm_add_ofReal hρr0 heq2
    rw [hn1, hnorm] at this
    have hc1' : (c 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc1.ne'
    apply mul_left_cancel₀ hc1'
    rw [this]; push_cast; ring
```

### A.2 `phase_rigidity_series`

```lean
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, fun k hk => by simp at hk⟩
  have h1 : (1:ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hu1n : ‖u 1‖ = v 1 := by
    have h := heq 1 h1
    rw [coeff_one_compJet (coeff_zero_incrSeries N u) hN,
      coeff_one_compJet (coeff_zero_incrSeries N _) hN,
      coeff_incrSeries, coeff_incrSeries, ite_eq_left h1, ite_eq_left h1] at h
    have h' : ‖(c 1 : ℂ) * u 1‖ = c 1 * v 1 := by exact_mod_cast h
    rw [norm_mul, Complex.norm_of_nonneg (hc 1)] at h'
    exact mul_left_cancel₀ hc1.ne' h'
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Complex.arg (u 1) := ⟨_, rfl⟩
  obtain ⟨e, he_def⟩ : ∃ e : ℂ, e = Complex.exp (↑(-θ) * I) := ⟨_, rfl⟩
  have he : ‖e‖ = 1 := by rw [he_def]; exact Complex.norm_exp_ofReal_mul_I _
  have hrot : ∀ k, PowerSeries.coeff k
      (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => e ^ i * u i)) =
      e ^ k * PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N u)) := by
    intro k
    rw [← rescale_incrSeries, ← rescale_compJet, PowerSeries.coeff_rescale]
  have huv' : ∀ k ∈ Finset.Icc 1 N, ‖(fun i => e ^ i * u i) k‖ ≤ v k := fun k hk => by
    simp only [norm_mul, norm_pow, he, one_pow, one_mul]; exact huv k hk
  have heq' : ∀ k ∈ Finset.Icc 1 N,
      (‖PowerSeries.coeff k
        (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => e ^ i * u i))‖ : ℂ) =
      PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => (v i : ℂ))) :=
    fun k hk => by rw [hrot, norm_mul, norm_pow, he, one_pow, one_mul]; exact heq k hk
  have hu1' : (fun i => e ^ i * u i) 1 = v 1 := by
    simp only [pow_one]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (u 1)]
    rw [hu1n, mul_left_comm, he_def, ← hθ, ← Complex.exp_add]
    simp
  have hfin := phase_rigidity_aux hc hc1 huv' hv1 hu1' hcv heq'
  refine ⟨θ, fun k hk => ?_⟩
  have hk' : e ^ k * u k = v k := hfin k hk
  have hek : e ^ k * Complex.exp (↑k * ↑θ * I) = 1 := by
    rw [he_def, ← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast; ring_nf; simp
  calc u k = (e ^ k * Complex.exp (↑k * ↑θ * I)) * u k := by rw [hek, one_mul]
    _ = Complex.exp (↑k * ↑θ * I) * (e ^ k * u k) := by ring
    _ = v k * Complex.exp (↑k * ↑θ * I) := by rw [hk']; ring
```

### A.3 `lemma3_4`

```lean
  have hcos : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx⟩).ne'
  refine phase_rigidity_series (c := tanCoeff x) (fun r => tanCoeff_nonneg hx0 hx.le r)
    (tanCoeff_one_pos x) huv hv1 ?_ ?_
  · intro k hk hvk
    obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk
    rcases hx0.eq_or_lt with h0 | hpos
    · have hodd : Odd k := by
        rw [← Nat.not_even_iff_odd]; intro he
        have := hpar h0.symm k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩) he
        linarith
      rw [← h0]; exact tanCoeff_zero_odd_pos hodd
    · exact tanCoeff_pos hpos hx k
  · intro k hk
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have := heq k hk
    rw [taylorCoeff_tan_incr hcos u hkN, taylorCoeff_tan_incr hcos (fun i => (v i : ℂ)) hkN]
      at this
    exact this
```

## Lean statements

Generated from the final Lean files by `scripts/sync_blueprint_statements.py`; proofs are elided (`:= …`).

### `WeightedL1/TanSeries.lean`

```lean
/-- The derivative polynomials of the tangent: `tanPoly 0 = X` and
`tanPoly (r + 1) = (tanPoly r)' * (1 + X ^ 2)`, so that `tan^{(r)} = tanPoly r ∘ tan`. -/
def tanPoly : ℕ → ℕ[X]
  | 0 => X
  | r + 1 => derivative (tanPoly r) * (1 + X ^ 2)

/-- The `r`-th Taylor coefficient of `tan` at the real point `x`: `tan^{(r)}(x) / r!`. -/
def tanCoeff (x : ℝ) (r : ℕ) : ℝ :=
  aeval (Real.tan x) (tanPoly r) / r.factorial

/-- The jet `∑_{r ≤ d} t_r(x) w^r` of `tan(x + w)`, `t_r(x) = tanCoeff x r`. -/
def tanJet (d : ℕ) (x : ℝ) (w : PowerSeries ℂ) : PowerSeries ℂ :=
  compJet (fun r => (tanCoeff x r : ℂ)) d w

/-- Coefficientwise majorization up to degree `d`: `|a_k| ≤ b_k` for `k ≤ d`, where `b_k` is real
(`ComplexOrder`). -/
def JetMajorized (d : ℕ) (a b : PowerSeries ℂ) : Prop :=
  ∀ k ≤ d, (‖PowerSeries.coeff k a‖ : ℂ) ≤ PowerSeries.coeff k b

/-- The power series `∑_{i=1}^N u_i X^i`. -/
def incrSeries (N : ℕ) (u : ℕ → ℂ) : PowerSeries ℂ :=
  ∑ i ∈ Finset.Icc 1 N, PowerSeries.C (u i) * PowerSeries.X ^ i

theorem tanPoly_zero : tanPoly 0 = X := …

/-- The defining recurrence `tanPoly (r + 1) = (tanPoly r)' (1 + X²)`. -/
theorem tanPoly_succ (r : ℕ) : tanPoly (r + 1) = derivative (tanPoly r) * (1 + X ^ 2) := …

/-- `tanPoly 1 = 1 + X²` (`tan' = 1 + tan²`). -/
theorem tanPoly_one : tanPoly 1 = 1 + X ^ 2 := …

/-- Recurrence for the constant coefficient. -/
theorem coeff_tanPoly_succ_zero (r : ℕ) : (tanPoly (r + 1)).coeff 0 = (tanPoly r).coeff 1 := …

/-- Recurrence for the coefficient of `X`. -/
theorem coeff_tanPoly_succ_one (r : ℕ) :
    (tanPoly (r + 1)).coeff 1 = 2 * (tanPoly r).coeff 2 := …

/-- Recurrence for the coefficient of `X^{j+2}`. -/
theorem coeff_tanPoly_succ_add_two (r j : ℕ) :
    (tanPoly (r + 1)).coeff (j + 2) =
      (j + 3) * (tanPoly r).coeff (j + 3) + (j + 1) * (tanPoly r).coeff (j + 1) := …

/-- `tanPoly r` has degree `≤ r + 1`. -/
theorem coeff_tanPoly_eq_zero_of_lt {r j : ℕ} (h : r + 1 < j) : (tanPoly r).coeff j = 0 := …

/-- `tanPoly r` only has monomials of degree `j ≡ r + 1 (mod 2)`. -/
theorem coeff_tanPoly_eq_zero_of_even {r j : ℕ} (h : Even (r + j)) :
    (tanPoly r).coeff j = 0 := …

/-- The coefficients of `tanPoly r` of degree `j ≤ r + 1`, `j ≡ r + 1 (mod 2)`, are positive. -/
theorem coeff_tanPoly_pos {r j : ℕ} (hj : j ≤ r + 1) (h : Odd (r + j)) :
    0 < (tanPoly r).coeff j := …

/-- A polynomial with natural coefficients is nonnegative at `t ≥ 0`. -/
theorem aeval_nonneg_of_nonneg (p : ℕ[X]) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ aeval t p := …

/-- A single monomial bounds a polynomial with natural coefficients at `t ≥ 0` from below. -/
theorem coeff_mul_pow_le_aeval (p : ℕ[X]) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    (p.coeff j : ℝ) * t ^ j ≤ aeval t p := …

/-- `|p(t)| ≤ p(|t|)` for a polynomial with natural coefficients. -/
theorem abs_aeval_le_aeval_abs (p : ℕ[X]) (t : ℝ) : |aeval t p| ≤ aeval |t| p := …

/-- A polynomial with natural coefficients is monotone on `[0, ∞)`. -/
theorem aeval_le_aeval_of_le (p : ℕ[X]) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    aeval s p ≤ aeval t p := …

/-- `t_0(x) = tan x`. -/
theorem tanCoeff_zero_right (x : ℝ) : tanCoeff x 0 = Real.tan x := …

/-- `t_1(x) = 1 + tan² x`. -/
theorem tanCoeff_one_right (x : ℝ) : tanCoeff x 1 = 1 + Real.tan x ^ 2 := …

/-- `t_1(x) > 0`. -/
theorem tanCoeff_one_pos (x : ℝ) : 0 < tanCoeff x 1 := …

/-- `t_r(x) ≥ 0` for `0 ≤ x ≤ π/2`. -/
theorem tanCoeff_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2) (r : ℕ) : 0 ≤ tanCoeff x r := …

/-- `t_r(x) > 0` for `0 < x < π/2`. -/
theorem tanCoeff_pos {x : ℝ} (hx0 : 0 < x) (hx : x < π / 2) (r : ℕ) : 0 < tanCoeff x r := …

/-- `t_r(0) = 0` for even `r` (`tan` is odd). -/
theorem tanCoeff_zero_even {r : ℕ} (hr : Even r) : tanCoeff 0 r = 0 := …

/-- `t_r(0) > 0` for odd `r`. -/
theorem tanCoeff_zero_odd_pos {r : ℕ} (hr : Odd r) : 0 < tanCoeff 0 r := …

/-- `|tan x| ≤ tan y` for `|x| ≤ y < π/2`. -/
theorem abs_tan_le_tan {x y : ℝ} (hxy : |x| ≤ y) (hy : y < π / 2) :
    |Real.tan x| ≤ Real.tan y := …

/-- `|t_r(x)| ≤ t_r(y)` for `|x| ≤ y < π/2`. -/
theorem abs_tanCoeff_le {x y : ℝ} (hxy : |x| ≤ y) (hy : y < π / 2) (r : ℕ) :
    |tanCoeff x r| ≤ tanCoeff y r := …

/-- `tan` is analytic where `cos ≠ 0`. -/
theorem analyticAt_tan {z : ℂ} (hz : Complex.cos z ≠ 0) : AnalyticAt ℂ Complex.tan z := …

/-- `tan' = 1 + tan²` where `cos ≠ 0`. -/
theorem hasDerivAt_tan_one_add_sq {z : ℂ} (hz : Complex.cos z ≠ 0) :
    HasDerivAt Complex.tan (1 + Complex.tan z ^ 2) z := …

/-- `tan^{(r)} = tanPoly r ∘ tan` on the open set `{cos ≠ 0}`. -/
theorem iteratedDeriv_tan_eqOn (r : ℕ) :
    Set.EqOn (iteratedDeriv r Complex.tan) (fun z => aeval (Complex.tan z) (tanPoly r))
      {z | Complex.cos z ≠ 0} := …

/-- `tan^{(r)}(z) = tanPoly r (tan z)` where `cos z ≠ 0`. -/
theorem iteratedDeriv_tan {z : ℂ} (hz : Complex.cos z ≠ 0) (r : ℕ) :
    iteratedDeriv r Complex.tan z = aeval (Complex.tan z) (tanPoly r) := …

/-- At a real point, `tan^{(r)}(x) / r! = t_r(x)`. -/
theorem iteratedDeriv_tan_ofReal {x : ℝ} (hx : Real.cos x ≠ 0) (r : ℕ) :
    iteratedDeriv r Complex.tan (x : ℂ) / r.factorial = (tanCoeff x r : ℂ) := …

/-- **The jet of `tan ∘ F`** when `F 0 = x` is real with `cos x ≠ 0`: it is
`∑_{r ≤ d} t_r(x) (f - x)^r`. -/
theorem hasJet_tan_comp {F : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} {x : ℝ} (hF : HasJet F d f)
    (hx : F 0 = x) (hcos : Real.cos x ≠ 0) :
    HasJet (fun z => Complex.tan (F z)) d
      (fun k => PowerSeries.coeff k (tanJet d x (PowerSeries.mk f - PowerSeries.C (x : ℂ)))) := …

/-- The Taylor coefficients of `tan ∘ F` up to degree `d`, for `F` analytic at `0`. -/
theorem taylorCoeff_tan_comp {F : ℂ → ℂ} {d : ℕ} {f : ℕ → ℂ} {x : ℝ} (hFa : AnalyticAt ℂ F 0)
    (hF : HasJet F d f) (hx : F 0 = x) (hcos : Real.cos x ≠ 0) :
    ∀ k ≤ d, taylorCoeff (fun z => Complex.tan (F z)) k =
      PowerSeries.coeff k (tanJet d x (PowerSeries.mk f - PowerSeries.C (x : ℂ))) := …

/-- The constant term of `tanJet d x w` is `tan x` when `w` has no constant term. -/
theorem coeff_zero_tanJet {d : ℕ} {x : ℝ} {w : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0) :
    PowerSeries.coeff 0 (tanJet d x w) = (Real.tan x : ℂ) := …

/-- A majorant has nonnegative (real) coefficients up to degree `d`. -/
theorem JetMajorized.nonneg {d : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b) {k : ℕ}
    (hk : k ≤ d) : 0 ≤ PowerSeries.coeff k b := …

/-- Real form of majorization: `|a_k| ≤ Re b_k`. -/
theorem JetMajorized.norm_le_re {d : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b) {k : ℕ}
    (hk : k ≤ d) : ‖PowerSeries.coeff k a‖ ≤ (PowerSeries.coeff k b).re := …

/-- Majorization up to `d` implies majorization up to every `d' ≤ d`. -/
theorem JetMajorized.mono {d d' : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b)
    (hd : d' ≤ d) : JetMajorized d' a b := …

/-- A power series majorizes itself iff its coefficients of degree `≤ d` are `≥ 0`. -/
theorem jetMajorized_self_iff {d : ℕ} {b : PowerSeries ℂ} :
    JetMajorized d b b ↔ ∀ k ≤ d, 0 ≤ PowerSeries.coeff k b := …

/-- Constants: `C α` is majorized by `C β` when `|α| ≤ β`. -/
theorem jetMajorized_C {α : ℂ} {β : ℝ} (h : ‖α‖ ≤ β) (d : ℕ) :
    JetMajorized d (PowerSeries.C α) (PowerSeries.C (β : ℂ)) := …

/-- Majorization is closed under sums. -/
theorem JetMajorized.add {d : ℕ} {a₁ a₂ b₁ b₂ : PowerSeries ℂ} (h₁ : JetMajorized d a₁ b₁)
    (h₂ : JetMajorized d a₂ b₂) : JetMajorized d (a₁ + a₂) (b₁ + b₂) := …

/-- Majorization is closed under finite sums. -/
theorem JetMajorized.sum {ι : Type*} (s : Finset ι) {d : ℕ} {a b : ι → PowerSeries ℂ}
    (h : ∀ i ∈ s, JetMajorized d (a i) (b i)) :
    JetMajorized d (∑ i ∈ s, a i) (∑ i ∈ s, b i) := …

/-- Majorization is closed under Cauchy products. -/
theorem JetMajorized.mul {d : ℕ} {a₁ a₂ b₁ b₂ : PowerSeries ℂ} (h₁ : JetMajorized d a₁ b₁)
    (h₂ : JetMajorized d a₂ b₂) : JetMajorized d (a₁ * a₂) (b₁ * b₂) := …

/-- Majorization is closed under powers. -/
theorem JetMajorized.pow {d : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b) (r : ℕ) :
    JetMajorized d (a ^ r) (b ^ r) := …

/-- Majorization of finite compositions with majorized coefficients. -/
theorem jetMajorized_compJet {d n : ℕ} {a b : PowerSeries ℂ} (h : JetMajorized d a b)
    {c : ℕ → ℂ} {c' : ℕ → ℝ} (hc : ∀ r ≤ n, ‖c r‖ ≤ c' r) :
    JetMajorized d (compJet c n a) (compJet (fun r => (c' r : ℂ)) n b) := …

/-- **Majorization of tangent jets** (core of Lemma 2.6): if `|x| ≤ y < π/2` and `u` is
majorized by `w`, then `tanJet n x u` is majorized by `tanJet n y w`. -/
theorem tanJet_majorized {d n : ℕ} {x y : ℝ} (hxy : |x| ≤ y) (hy : y < π / 2)
    {u w : PowerSeries ℂ} (h : JetMajorized d u w) :
    JetMajorized d (tanJet n x u) (tanJet n y w) := …

/-- The linear term bounds a coefficient of a tangent jet with nonnegative data from below:
`t_1(y) w_k ≤ (tanJet d y w)_k` for `1 ≤ k ≤ d`. -/
theorem le_coeff_tanJet {d : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ π / 2) {w : PowerSeries ℂ}
    (hw : ∀ k ≤ d, 0 ≤ PowerSeries.coeff k w) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    (tanCoeff y 1 : ℂ) * PowerSeries.coeff k w ≤ PowerSeries.coeff k (tanJet d y w) := …

/-- Powers of an odd jet have the parity of the exponent. -/
theorem coeff_pow_eq_zero_of_parity {d : ℕ} {w : PowerSeries ℂ}
    (hw : ∀ k ≤ d, Even k → PowerSeries.coeff k w = 0) (r : ℕ) :
    ∀ k ≤ d, Odd (k + r) → PowerSeries.coeff k (w ^ r) = 0 := …

/-- **Odd jets stay odd under `tan`**: if `w` has no even coefficients up to degree `d`, neither
has `tanJet d 0 w`. -/
theorem tanJet_odd {d : ℕ} {w : PowerSeries ℂ}
    (hw : ∀ k ≤ d, Even k → PowerSeries.coeff k w = 0) :
    ∀ k ≤ d, Even k → PowerSeries.coeff k (tanJet d 0 w) = 0 := …

/-- The coefficients of `∑_{i=1}^N u_i X^i`. -/
theorem coeff_incrSeries (N : ℕ) (u : ℕ → ℂ) (k : ℕ) :
    PowerSeries.coeff k (incrSeries N u) = if k ∈ Finset.Icc 1 N then u k else 0 := …

/-- `∑_{i=1}^N u_i X^i` has no constant term. -/
theorem coeff_zero_incrSeries (N : ℕ) (u : ℕ → ℂ) :
    PowerSeries.coeff 0 (incrSeries N u) = 0 := …

/-- `w^r` has no coefficients below degree `r` when `w` has no constant term. -/
theorem coeff_pow_eq_zero_of_lt {w : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0) {k r : ℕ}
    (hkr : k < r) : PowerSeries.coeff k (w ^ r) = 0 := …

/-- The leading coefficient of `w^k` is `w_1^k` when `w` has no constant term. -/
theorem coeff_pow_self {w : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0) (k : ℕ) :
    PowerSeries.coeff k (w ^ k) = PowerSeries.coeff 1 w ^ k := …

/-- For `r ≥ 2`, the coefficient of degree `k` of `w^r` only depends on the coefficients of `w`
of degree `< k` (when `w` has no constant term). -/
theorem coeff_pow_eq_of_coeff_eq {w w' : PowerSeries ℂ} (hw : PowerSeries.coeff 0 w = 0)
    (hw' : PowerSeries.coeff 0 w' = 0) {k : ℕ}
    (hk : ∀ j < k, PowerSeries.coeff j w = PowerSeries.coeff j w') {r : ℕ} (hr : 2 ≤ r) :
    PowerSeries.coeff k (w ^ r) = PowerSeries.coeff k (w' ^ r) := …

/-- Splitting off the constant and linear terms of a finite composition (`k ≥ 1`). -/
theorem coeff_compJet_eq {c : ℕ → ℂ} {N : ℕ} {w : PowerSeries ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hN : 1 ≤ N) :
    PowerSeries.coeff k (compJet c N w) = c 1 * PowerSeries.coeff k w +
      ∑ r ∈ Finset.Ico 2 (N + 1), c r * PowerSeries.coeff k (w ^ r) := …

/-- The coefficient of degree `1` of a finite composition. -/
theorem coeff_one_compJet {c : ℕ → ℂ} {N : ℕ} {w : PowerSeries ℂ}
    (hw : PowerSeries.coeff 0 w = 0) (hN : 1 ≤ N) :
    PowerSeries.coeff 1 (compJet c N w) = c 1 * PowerSeries.coeff 1 w := …

/-- Rescaling `X ↦ aX` commutes with finite compositions. -/
theorem rescale_compJet (a : ℂ) (c : ℕ → ℂ) (N : ℕ) (w : PowerSeries ℂ) :
    PowerSeries.rescale a (compJet c N w) = compJet c N (PowerSeries.rescale a w) := …

/-- Rescaling `X ↦ aX` multiplies `u_i` by `a^i`. -/
theorem rescale_incrSeries (a : ℂ) (N : ℕ) (u : ℕ → ℂ) :
    PowerSeries.rescale a (incrSeries N u) = incrSeries N (fun i => a ^ i * u i) := …

/-- Equality in the triangle inequality against a positive real. -/
theorem eq_norm_of_norm_add_ofReal {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : ‖a + ρ‖ = ‖a‖ + ρ) :
    a = ‖a‖ := …

/-- The Taylor coefficients of `tan(x + ∑_{i=1}^N u_i z^i)` up to degree `N`. -/
theorem taylorCoeff_tan_incr {N : ℕ} {x : ℝ} (hx : Real.cos x ≠ 0) (u : ℕ → ℂ) {k : ℕ}
    (hk : k ≤ N) :
    taylorCoeff (fun z => Complex.tan (x + ∑ i ∈ Finset.Icc 1 N, u i * z ^ i)) k =
      PowerSeries.coeff k (tanJet N x (incrSeries N u)) := …

/-- The scalar step of phase rigidity: if `|u| ≤ v`, `c₁ > 0`, `ρ > 0` and
`|c₁ u + ρ| = c₁ v + ρ`, then `u = v`. -/
theorem eq_of_norm_mul_add_ofReal_eq {u : ℂ} {v c₁ ρ : ℝ} (hc₁ : 0 < c₁) (hρ : 0 < ρ)
    (huv : ‖u‖ ≤ v) (h : ‖(c₁ : ℂ) * u + ρ‖ = c₁ * v + ρ) : u = v := …

/-- The coefficient of degree `k` (`1 ≤ k ≤ N`) of a finite composition with `∑_{i=1}^N u_i X^i`
is `c_1 u_k` plus a remainder that only depends on the coefficients of degree `< k`: it may be
computed with any `u'` that agrees with `u` below `k`. -/
theorem coeff_compJet_incrSeries_eq {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (c : ℕ → ℂ)
    {u u' : ℕ → ℂ} (hlow : ∀ j < k, PowerSeries.coeff j (incrSeries N u) =
      PowerSeries.coeff j (incrSeries N u')) :
    PowerSeries.coeff k (compJet c N (incrSeries N u)) =
      c 1 * u k + ∑ r ∈ Finset.Ico 2 (N + 1), c r * PowerSeries.coeff k (incrSeries N u' ^ r) := …

/-- The remainder `∑_{r=2}^N c_r [w^r]_k` of a finite composition with nonnegative data
(`c_r ≥ 0`, `w = ∑_{i=1}^N v_i X^i` with `v_i ≥ 0`) is a positive real number when `c_k > 0` and
`v_1 > 0`, `2 ≤ k ≤ N` (it contains `c_k v_1^k`). -/
private theorem exists_pos_sum_coeff_pow_incrSeries {N k : ℕ} {c v : ℕ → ℝ}
    (hc : ∀ r, 0 ≤ c r) (hv0 : ∀ i ∈ Finset.Icc 1 N, 0 ≤ v i) (hv1 : 0 < v 1) (hk2 : 2 ≤ k)
    (hkN : k ≤ N) (hck : 0 < c k) :
    ∃ ρ : ℝ, ∑ r ∈ Finset.Ico 2 (N + 1),
      (c r : ℂ) * PowerSeries.coeff k ((incrSeries N fun i => (v i : ℂ)) ^ r) = ρ ∧ 0 < ρ := …

/-- Phase rigidity after rotation (`u_1 = v_1`): by induction on `k`, the coefficient equation of
degree `k` reads `|c_1 u_k + ρ| = c_1 v_k + ρ` with the same remainder `ρ > 0` on both sides
(`coeff_compJet_incrSeries_eq`), which forces `u_k = v_k` (`eq_of_norm_mul_add_ofReal_eq`). -/
theorem phase_rigidity_aux {N : ℕ} {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ c r) (hc1 : 0 < c 1) {u : ℕ → ℂ}
    {v : ℕ → ℝ} (huv : ∀ k ∈ Finset.Icc 1 N, ‖u k‖ ≤ v k) (hv1 : 0 < v 1) (hu1 : u 1 = v 1)
    (hcv : ∀ k ∈ Finset.Icc 2 N, 0 < v k → 0 < c k)
    (heq : ∀ k ∈ Finset.Icc 1 N,
      (‖PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N u))‖ : ℂ) =
        PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => (v i : ℂ)))) :
    ∀ k ∈ Finset.Icc 1 N, u k = v k := …

/-- **Phase rigidity for finite compositions** with nonnegative coefficients `c_r`, `c_1 > 0`. -/
theorem phase_rigidity_series {N : ℕ} {c : ℕ → ℝ} (hc : ∀ r, 0 ≤ c r) (hc1 : 0 < c 1)
    {u : ℕ → ℂ} {v : ℕ → ℝ} (huv : ∀ k ∈ Finset.Icc 1 N, ‖u k‖ ≤ v k) (hv1 : 0 < v 1)
    (hcv : ∀ k ∈ Finset.Icc 2 N, 0 < v k → 0 < c k)
    (heq : ∀ k ∈ Finset.Icc 1 N,
      (‖PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N u))‖ : ℂ) =
        PowerSeries.coeff k (compJet (fun r => (c r : ℂ)) N (incrSeries N fun i => (v i : ℂ)))) :
    ∃ θ : ℝ, ∀ k ∈ Finset.Icc 1 N, u k = v k * exp (↑k * ↑θ * I) := …

/-- **Lemma 3.4** (phase rigidity, p. 16), with `0 ≤ x < π/2` (the paper assumes `x < π/4`):
if `|u_k| ≤ v_k`, `v_1 > 0`, `v_k = 0` for even `k` when `x = 0`, and the Taylor coefficients of
`tan(x + ∑ u_k z^k)` and `tan(x + ∑ v_k z^k)` satisfy `|η_k| = α_k` for `1 ≤ k ≤ N`, then
`u_k = v_k e^{ikθ}` for some `θ ∈ ℝ`. -/
theorem lemma3_4 {N : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x < π / 2) {u : ℕ → ℂ} {v : ℕ → ℝ}
    (huv : ∀ k ∈ Finset.Icc 1 N, ‖u k‖ ≤ v k) (hv1 : 0 < v 1)
    (hpar : x = 0 → ∀ k ∈ Finset.Icc 1 N, Even k → v k = 0)
    (heq : ∀ k ∈ Finset.Icc 1 N,
      (‖taylorCoeff (fun z => Complex.tan (x + ∑ i ∈ Finset.Icc 1 N, u i * z ^ i)) k‖ : ℂ) =
        taylorCoeff (fun z => Complex.tan (x + ∑ i ∈ Finset.Icc 1 N, (v i : ℂ) * z ^ i)) k) :
    ∃ θ : ℝ, ∀ k ∈ Finset.Icc 1 N, u k = v k * exp (↑k * ↑θ * I) := …
```

## NOTEBOOK candidates

* **N06-1 (S/D), Lemma 2.6, TeX 468–510 (p. 7)** (coordinator candidate C-3; rv3: C-3 should be
  classified S/D, not G).
  *Printed:* the Taylor series of `tan` at `0`, `tan u = ∑ t_p u^p` (TeX 471–473), is composed
  with `πH_*/4` and `πh/4`, whose constant terms `πσ̂(0)/4`, `πμ/4` are not `0`; "by Cauchy's
  integral formula, we can compute the Taylor coefficients `α_k` and `η_k` term by term"
  (TeX 487), and then each `α_k = ∑_{p≥1} t_p (π/4)^p [z^k] H_*^p` is an *infinite* series over `p`.
  *Correct:* the argument is complete: the paper proves uniform convergence on `|z| ≤ r₀`
  (TeX 481–487), and termwise extraction of Taylor coefficients from a uniformly convergent series
  of analytic functions is Weierstrass's theorem; the domination is termwise.  So this is not a
  gap but a route change.  The formalization expands `tan` at the real points `πμ/4` and `πσ̂(0)/4`, where for
  each `k ≤ d` the coefficient is a *finite* sum `∑_{r ≤ k} t_r(x) [z^k](f − x)^r`, and uses
  `|t_r(πμ/4)| ≤ t_r(πσ̂(0)/4)` (`abs_tanCoeff_le`: `tan^{(r)} = P_r(tan)` with `P_r` having
  natural coefficients and `|tan(πμ/4)| ≤ tan(πσ̂(0)/4)` as `|μ| ≤ σ̂(0) < 1`).
  *Status:* M06 (S/D: route change; confirmed by rv3).
* **N06-2 (G), Lemma 3.4, TeX 1092 (p. 16).** *Printed* (November 30 version): "Recall that if
  `x>0`, then `c_r>0` for every `r`. If `x=0`, then `c_r>0` for odd `r` and `c_r=0` for even `r`."
  No proof or reference.  (The December 7 version adds a proof, TeX 1092–1100: `tan′ = 1 + tan²`
  gives `c_1 = 1 + tan² x` and `(r+1)c_{r+1} = ∑_{j=0}^r c_j c_{r−j}`, then induction on `r`.)
  *Correct:* `c_r = tan^{(r)}(x)/r! = P_r(tan x)/r!` with `P_0 = X`, `P_{r+1} = P_r'(1+X²)`; by
  induction `P_r` has nonnegative integer coefficients, nonzero exactly in degrees
  `j ≤ r+1`, `j ≡ r+1 (mod 2)` (and positive there), so `P_r(t) ≥ [X^{r+1}]P_r · t^{r+1} > 0` for
  `t = tan x > 0` (requires `0 < x < π/2`), and `P_r(0) = [X^0]P_r`, positive iff `r` is odd.
  Also `c_1 = 1 + tan² x > 0` is used at TeX 1116–1122 (implicitly in the November 30 version; the
  December 7 version states it at TeX 1096).  *Status:* M06
  (`coeff_tanPoly_*`, `tanCoeff_pos`, `tanCoeff_zero_even`, `tanCoeff_zero_odd_pos`,
  `tanCoeff_one_pos`).
* **N06-3 (S), Lemma 3.4 hypothesis, TeX 1060** (confirms C-8). *Printed:* `0 ≤ x < π/4`.
  *Correct:* `0 ≤ x < π/2` suffices (only `c_r ≥ 0`, `c_1 > 0` and `c_r > 0` for `x > 0` are
  used); the pinned statement uses `x < π/2`.  *Status:* M06.
* **N06-4 (D), Lemma 3.4 proof, TeX 1102–1139.** The paper expands `η_k` as a sum over
  compositions `j_1 + … + j_r = k` (TeX 1102–1109) and uses equality in the triangle inequality
  for all terms at once (TeX 1131–1135); this is correct (`c_k u_1^k ≠ 0` and `c_1 u_k ≠ 0` when
  `v_k > 0`).  The formalization avoids compositions: rotate so that `u_1 = v_1 > 0`
  (`PowerSeries.rescale`), then induct on `k`: `η_k = c_1 u_k + ρ_k` where `ρ_k` depends only on
  `u_1, …, u_{k−1}` (hence `= ρ_k(v) ≥ c_k v_1^k`), and `|c_1 u_k + ρ_k| = c_1 v_k + ρ_k` with
  `ρ_k > 0` forces `u_k = v_k`.  *Status:* M06 (`phase_rigidity_aux`, `phase_rigidity_series`).
* **N06-5 (G), Lemmas 3.5 / 3.7, TeX 1184 and 1418** (supports C-11). "`α_k > 0` for
  `0 ≤ k ≤ m`" (resp. "for every odd `1 ≤ k ≤ n`") follows from `α_0 = tan(πσ̂(0)/4) > 0` and, for
  `k ≥ 1`, `α_k ≥ t_1 · (π/2) σ̂(k) > 0` with `t_1 = 1 + tan²(πσ̂(0)/4)` (all other terms of the
  expansion are `≥ 0`).  (The December 7 version now gives this argument, through the expansion
  (2.9) at `0`: `α_k ≥ (π/2) σ̂(k)`.)  *Status:* M06 provides `coeff_zero_tanJet`,
  `le_coeff_tanJet`; used by M13.
* **N06-6 (S), Lemma 3.7, TeX 1391.** "Therefore `H_*` is odd, and since `Φ` is odd, `G = Φ(H_*)`
  is also odd" — the formalization works with jets: if `w` has no even coefficients up to `d`, neither has
  `tanJet d 0 w` (`tanJet_odd`).  *Status:* M06.

## Requests

* None to other modules.  No change to `Defs.lean` needed (`tanPoly`, `tanCoeff` kept verbatim;
  the new definitions `tanJet`, `JetMajorized`, `incrSeries` live in `TanSeries.lean`).
* Tau Ceti: nothing relevant (see M04 Requests).

# M04 — Jets of functions at the origin (`WeightedL1/Jets.lean`)

**Paper.** Lemma B.2 (p. 26, TeX 1771–1820).  The jet calculus also replaces the term-by-term
series manipulations of Lemma 4.6 (p. 7, TeX 445–499), of the end of the proof of Proposition 4.4
(TeX 517–526: "`arctan ∘ B` and `arctan ∘ b` share the first `d+1` Taylor coefficients") and of
the truncation steps in Lemmas 7.5 / 7.7 (TeX 1221–1225, 1442–1446).

**Depends on.** M00 (`Defs.lean`: `taylorCoeff`).  Mathlib only otherwise.

**Provides** (README §5 names in bold; all in namespace `WL1`):

| name | content |
|---|---|
| `HasJet` (skeleton def) | `F z - ∑_{k≤d} c_k z^k = O(z^{d+1})` at `𝓝 0` |
| `compJet c d w` (def) | the power series `∑_{r ≤ d} C (c r) * w ^ r` |
| `mk_coeff` | `PowerSeries.mk (fun k => coeff k φ) = φ` (simp) |
| **`HasJet.congr_coeff`**, **`HasJet.congr_eventuallyEq`**, `HasJet.congr_isBigO` | congruences |
| **`HasJet.apply_zero`**, **`HasJet.mono`**, `HasJet.isBigO_sub_apply_zero`, `HasJet.continuousAt` | basic facts |
| **`HasJet.unique`** | uniqueness of jets |
| **`hasJet_const`**, **`hasJet_id`**, `hasJet_sum_range`, **`hasJet_polynomial`**, `hasJet_sum_monomial` | elementary jets |
| **`HasJet.add`**, **`HasJet.sub`**, **`HasJet.const_mul`**, `HasJet.sum`, **`HasJet.mul`**, `HasJet.pow`, `HasJet.sub_const`, **`HasJet.inv`**, `HasJet.div`, **`HasJet.mul_X`**, `HasJet.of_mul_X` | calculus |
| `HasJet.compJet_sub`, `exists_taylor_shift`, `HasJet.isBigO_comp_sub_taylor`, **`HasJet.comp`** | composition |
| `taylorCoeff_zero`, `taylorCoeff_congr`, **`AnalyticAt.hasJet_taylorCoeff`**, **`hasJet_iff_taylorCoeff`** | Taylor coefficients |
| **`lemmaB_2`** | pinned main result |

Auxiliary (also public): `isBigO_pow_pow_of_le`, `isBigO_eval_of_coeff_eq_zero`,
`isBigO_sum_monomial_of_le`, `eq_zero_of_isBigO_monomial`, `eq_zero_of_isBigO_sum`,
`isBigO_jetSum_mul_sub`.

**Usage notes for other owners.**

* `AnalyticAt.hasJet_taylorCoeff` lives in `WL1`, so its full name is
  `WL1.AnalyticAt.hasJet_taylorCoeff`.  **Dot notation `hF.hasJet_taylorCoeff d` does not work**
  (tested: Lean unfolds `AnalyticAt` to `Exists` and looks for `Exists.hasJet_taylorCoeff`).
  Write `AnalyticAt.hasJet_taylorCoeff hF d` inside `namespace WL1`.
* From `hF : DifferentiableOn ℂ F (Metric.ball 0 r)`, `hr : 0 < r`, get `AnalyticAt ℂ F 0` by
  Mathlib `hF.analyticAt (Metric.ball_mem_nhds 0 hr)` (`DifferentiableOn.analyticAt`).
* Typical pipeline: compute a jet with the calculus (`hasJet_polynomial`, `add`, `mul`, `inv`,
  `comp`, …), then read Taylor coefficients off with
  `(hasJet_iff_taylorCoeff hFa).mp h k hk : taylorCoeff F k = c k`.
* Jets in power-series form: if `h : HasJet F d (fun k => PowerSeries.coeff k φ)`, the next
  `mul`/`pow`/`inv` produces `PowerSeries.mk (fun k => PowerSeries.coeff k φ)`; rewrite it with
  `mk_coeff` (it is `@[simp]`; plain `simp` cannot do it without this lemma — tested).
* Constant jets are stated as `fun k => if k = 0 then a else 0`; this is
  `fun k => PowerSeries.coeff k (PowerSeries.C a)` by `PowerSeries.coeff_C`.

## Overview

A jet of order `d` at `0` is the relation `HasJet F d c` (README §2.5):
`(fun z => F z - ∑ k ∈ Finset.range (d + 1), c k * z ^ k) =O[𝓝 0] fun z => z ^ (d + 1)`.
Throughout, write `S_d(c)(z) := ∑ k ∈ Finset.range (d + 1), c k * z ^ k` (the *jet polynomial*;
it is not a Lean definition, just notation in this document).  Note that big-O at `𝓝 0` includes
the point `0`, so a jet forces `F 0 = c 0` (`HasJet.apply_zero`).

Algebra on jets is done in `PowerSeries ℂ`: the jet `c` is identified with `PowerSeries.mk c`,
products are Cauchy products, and only coefficients `≤ d` matter.  The composite
`ψ ∘ F` has the jet `compJet (fun r => ψ^{(r)}(F 0)/r!) d (mk f - C (F 0))`, a *finite* sum, so no
power-series composition (substitution) is ever needed.  The Taylor remainder of `ψ` comes from
Mathlib's `AnalyticAt.exists_eq_sum_add_pow_mul` applied to `w ↦ ψ (a + w)`; the same Mathlib
lemma gives `AnalyticAt.hasJet_taylorCoeff`.  Uniqueness of jets is proved elementarily (a
monomial `a z^j` that is `O(z^{j+1})` vanishes) and *before* the Taylor bridge, so that
`hasJet_iff_taylorCoeff` is not circular.

**Differences from the paper.**  Lemma B.2 is proved as a corollary of `HasJet.comp` and uniqueness
(both compositions have the same computable jet), instead of the factorization
`ψ(F₁) − ψ(F₂) = (F₁ − F₂) A(z)` of TeX 1788–1798 (whose analyticity claim for `A` is not proved in
the paper; see NOTEBOOK candidate N04-1).

## Detailed proofs

Conventions: `open Complex Polynomial Metric Real Filter Topology Asymptotics`.  `PowerSeries`
names are always qualified (`PowerSeries.coeff`, `PowerSeries.C`, `PowerSeries.X`,
`PowerSeries.mk`), because `Polynomial.C`/`Polynomial.X` are open.  In this Mathlib,
`PowerSeries.coeff (n : ℕ) : R⟦X⟧ →ₗ[R] R` takes **no ring argument** (`PowerSeries.coeff k φ`).

### 1. `mk_coeff`

`PowerSeries.ext fun k => PowerSeries.coeff_mk k _` (or `ext k; simp only [PowerSeries.coeff_mk]`).

### 2. `isBigO_pow_pow_of_le`

`rcases h.eq_or_lt with rfl | hlt`.  Equal case: `isBigO_refl _ _`.  Strict case:
`(isLittleO_pow_pow hlt).isBigO` (Mathlib `Asymptotics.isLittleO_pow_pow {m n : ℕ} (h : m < n) :
(fun x : 𝕜 => x ^ n) =o[𝓝 0] fun x => x ^ m`).  Tested (merged tree, project linters):

```lean
  rcases h.eq_or_lt with rfl | hlt
  · exact isBigO_refl _ _
  · exact (isLittleO_pow_pow hlt).isBigO
```

### 3. `isBigO_eval_of_coeff_eq_zero`

1. `Polynomial.X_pow_dvd_iff : X ^ n ∣ f ↔ ∀ d < n, f.coeff d = 0` with `n = d + 1`
   (`d' < d + 1 → d' ≤ d` by `Nat.lt_succ_iff.mp`) gives `q` with `p = X ^ (d + 1) * q`.
2. Then `p.eval z = z ^ (d + 1) * q.eval z` (`eval_mul`, `eval_pow`, `eval_X`).
3. `q.continuous.continuousAt.isBigO : (fun z => q.eval z) =O[𝓝 0] fun _ => (1 : ℂ)`
   (`Polynomial.continuous`, `ContinuousAt.isBigO`).
4. `((isBigO_refl (fun z : ℂ => z ^ (d + 1)) _).mul h3)` is
   `(fun z => z^(d+1) * q.eval z) =O[𝓝 0] fun z => z^(d+1) * 1`; conclude with `simpa` /
   `IsBigO.congr` (`mul_one`).

### 4. `isBigO_sum_monomial_of_le`

`IsBigO.fun_sum` (the `to_fun` version of `Asymptotics.IsBigO.sum`: from
`∀ i ∈ s, (fun x => A i x) =O[l] g` to `(fun x => ∑ i ∈ s, A i x) =O[l] g`) with, for `k ∈ s`,
`(isBigO_pow_pow_of_le (hs k hk)).const_mul_left (a k)`
(`IsBigO.const_mul_left (h : f =O[l] g) (c' : R) : (fun x => c' * f x) =O[l] g`).

### 5. `eq_zero_of_isBigO_monomial`

By contradiction, assume `a ≠ 0`.
1. `h.const_mul_left a⁻¹`, rewritten with `inv_mul_cancel_left₀ ha`, gives
   `hz : (fun z : ℂ => z ^ j) =O[𝓝 0] fun z => z ^ (j + 1)`.
2. `hz.trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self j))` gives
   `(fun z => z ^ j) =o[𝓝 0] fun z => z ^ j`.
3. This contradicts `Asymptotics.isLittleO_irrefl : (∃ᶠ x in l, f x ≠ 0) → ¬ f =o[l] f`, once we
   know `∃ᶠ z in 𝓝 (0 : ℂ), z ^ j ≠ 0`.  Proof: the filter `𝓝[≠] (0 : ℂ)` is `NeBot`
   (instance, or `NormedField.nhdsNE_neBot 0`); `eventually_mem_nhdsWithin` gives
   `∀ᶠ z in 𝓝[≠] 0, z ≠ 0`, hence `∀ᶠ z in 𝓝[≠] 0, z ^ j ≠ 0` (`pow_ne_zero`), hence
   `∃ᶠ` along `𝓝[≠] 0` (`Filter.Eventually.frequently`), hence along `𝓝 0`
   (`Filter.Frequently.filter_mono _ nhdsWithin_le_nhds`).

Tested (merged tree, project linters):

```lean
  by_contra ha
  have hz : (fun z : ℂ => z ^ j) =O[𝓝 0] fun z => z ^ (j + 1) :=
    (h.const_mul_left a⁻¹).congr_left fun z => by rw [inv_mul_cancel_left₀ ha]
  have hoo := hz.trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self j))
  have hfreq : ∃ᶠ z in 𝓝 (0 : ℂ), z ^ j ≠ 0 :=
    ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).mono fun z hz =>
      pow_ne_zero j hz).frequently.filter_mono nhdsWithin_le_nhds
  exact isLittleO_irrefl hfreq hoo
```

Fallback (elementary): from `h.bound` get `C` and, by `Metric.eventually_nhds_iff`, `δ > 0` with
`‖a‖ ‖z‖^j ≤ C ‖z‖^{j+1}` for `‖z‖ < δ`; for real `t ∈ (0, δ)` divide by `t^j > 0` to get
`‖a‖ ≤ C t`; letting `t → 0⁺` (`le_of_tendsto` or `le_of_forall_pos_lt_add`) gives `‖a‖ ≤ 0`.

### 6. `eq_zero_of_isBigO_sum`

Strong induction on `k` (`Nat.strong_induction_on`): fix `k ≤ d` and assume `a j = 0` for all
`j < k`.
1. Split `∑ j ∈ range (d+1), a j * z^j = a k * z^k + ∑ j ∈ (range (d+1)).erase k, a j * z^j`
   (`Finset.add_sum_erase _ _ (Finset.mem_range.2 (Nat.lt_succ_of_le hk))`, used backwards).
2. The rest `R(z) := ∑ j ∈ (range (d+1)).erase k, a j * z^j` is `O(z^{k+1})`: by `IsBigO.fun_sum`,
   for each `j` in the erased range either `j < k` — then `a j = 0` (IH), the term is the zero
   function and `isBigO_zero` applies (after `simp [IH]`) — or `j > k` (`j ≠ k`, `omega`) — then
   `(isBigO_pow_pow_of_le (by omega : k + 1 ≤ j)).const_mul_left (a j)`.
3. The full sum is `O(z^{d+1})` (hypothesis) and `z^{d+1} = O(z^{k+1})`
   (`isBigO_pow_pow_of_le (by omega)`), so it is `O(z^{k+1})` (`IsBigO.trans`).
4. Hence `a k * z^k = (full sum) - R(z)` is `O(z^{k+1})` (`IsBigO.sub`, then `IsBigO.congr_left`
   with the identity of step 1 and `add_sub_cancel_right`), and `eq_zero_of_isBigO_monomial`
   gives `a k = 0`.

### 7. `isBigO_jetSum_mul_sub`

Let `A := ∑ k ∈ range (d+1), C (a k) * X ^ k`, `B := ∑ k ∈ range (d+1), C (b k) * X ^ k`,
`T := ∑ k ∈ range (d+1), C (PowerSeries.coeff k (mk a * mk b)) * X ^ k` (polynomials in `ℂ[X]`),
and `R := A * B - T`.
1. Evaluations: `A.eval z = S_d(a)(z)` etc. (`eval_finsetSum`, `eval_mul`, `eval_C`, `eval_pow`,
   `eval_X`), so the function in the statement is `fun z => R.eval z` (`eval_sub`, `eval_mul`).
2. Coefficients: `A.coeff i = if i ∈ range (d+1) then a i else 0`
   (`Polynomial.finsetSum_coeff`, `Polynomial.coeff_C_mul_X_pow`, `Finset.sum_ite_eq`), same for
   `B`, `T`.  For `j ≤ d`, `Polynomial.coeff_mul` gives
   `(A * B).coeff j = ∑ x ∈ antidiagonal j, A.coeff x.1 * B.coeff x.2`; for `x ∈ antidiagonal j`
   (`Finset.HasAntidiagonal.mem_antidiagonal : x ∈ antidiagonal n ↔ x.1 + x.2 = n`) both
   `x.1, x.2 ≤ j ≤ d`, so this is `∑ x ∈ antidiagonal j, a x.1 * b x.2 =
   PowerSeries.coeff j (mk a * mk b)` (`PowerSeries.coeff_mul`, `PowerSeries.coeff_mk`) `= T.coeff j`.
   Hence `R.coeff j = 0` for `j ≤ d`.
3. Conclude with `isBigO_eval_of_coeff_eq_zero`.

(Alternative for step 2: `PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc`.)

**Antidiagonal spelling.**  In this environment a bare `Finset.antidiagonal k` elaborates to the
`Set.IsPWO` version (`Finset.antidiagonal hs ht a`), which gives confusing errors.  When writing
`calc` steps or `have`s after `Polynomial.coeff_mul` / `PowerSeries.coeff_mul`, spell it
`Finset.HasAntidiagonal.antidiagonal k`, with membership
`Finset.HasAntidiagonal.mem_antidiagonal : x ∈ antidiagonal n ↔ x.1 + x.2 = n` (rv3 6.6; see the
tested `JetMajorized.mul` in M06 §14).

### 8. `HasJet.congr_coeff`

The two jet polynomials are equal: `Finset.sum_congr rfl fun k hk => by rw [hc k
(Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]`; rewrite inside `h` (`unfold HasJet at h ⊢`,
`simpa only [...]` or `IsBigO.congr_left`).

### 9. `HasJet.congr_eventuallyEq`

`h.congr' (hFG.mono fun z hz => by simp [hz]) (EventuallyEq.refl _ _)`
(`IsBigO.congr' (h : f₁ =O[l] g₁) (hf : f₁ =ᶠ[l] f₂) (hg : g₁ =ᶠ[l] g₂) : f₂ =O[l] g₂`).

### 10. `HasJet.congr_isBigO`

`G z - S_d(c)(z) = (G z - F z) + (F z - S_d(c)(z))`: `(hFG.add h).congr_left (fun z => by ring)`.

### 11. `HasJet.apply_zero`

`h.eq_zero_imp : ∀ᶠ z in 𝓝 0, z ^ (d+1) = 0 → F z - S_d(c)(z) = 0`
(`Asymptotics.IsBigO.eq_zero_imp`); evaluate at `z = 0` with `Filter.Eventually.self_of_nhds`:
`0 ^ (d+1) = 0` (`zero_pow (Nat.succ_ne_zero d)`), so `F 0 = S_d(c)(0)`.  Finally
`S_d(c)(0) = c 0`: `Finset.sum_range_succ'` splits off `k = 0` (`pow_zero`, `mul_one`) and the
other terms vanish (`zero_pow (Nat.succ_ne_zero _)`, `mul_zero`, `Finset.sum_const_zero`).

### 12. `HasJet.mono`

1. `Finset.sum_range_add_sum_Ico (fun k => c k * z ^ k) (by omega : d' + 1 ≤ d + 1)`:
   `S_{d'}(c)(z) + ∑ k ∈ Ico (d'+1) (d+1), c k * z^k = S_d(c)(z)`.
2. So `F z - S_{d'}(c)(z) = (F z - S_d(c)(z)) + ∑ k ∈ Ico (d'+1) (d+1), c k * z^k`.
3. First summand: `h.trans (isBigO_pow_pow_of_le (by omega : d' + 1 ≤ d + 1))`.  Second:
   `isBigO_sum_monomial_of_le` with `m = d' + 1` (`Finset.mem_Ico`).  Add (`IsBigO.add`) and
   `congr_left` with step 2.

### 13. `HasJet.isBigO_sub_apply_zero`

`h.mono (Nat.zero_le d)` is `(fun z => F z - ∑ k ∈ range 1, c k * z^k) =O[𝓝 0] fun z => z^(0+1)`;
`∑ k ∈ range 1, c k * z^k = c 0 = F 0` (`Finset.sum_range_one`, `pow_zero`, `mul_one`,
`h.apply_zero`) and `z ^ (0 + 1) = z` (`zero_add`, `pow_one`).  `simpa` / `congr`.

### 14. `HasJet.continuousAt`

`(h.isBigO_sub_apply_zero.trans_tendsto tendsto_id)` gives `Tendsto (fun z => F z - F 0) (𝓝 0)
(𝓝 0)` (`IsBigO.trans_tendsto`; note `tendsto_id : Tendsto id (𝓝 0) (𝓝 0)`, and `id 0 = 0`);
then `ContinuousAt F 0` is `Tendsto F (𝓝 0) (𝓝 (F 0))`, which follows by `tendsto_sub_nhds_zero_iff`.

### 15. `HasJet.unique`

`(fun z => F z - S_d(c)(z)) - (fun z => F z - S_d(c')(z)) = fun z => S_d(c' - c)(z)`, i.e.
`∑ k ∈ range (d+1), (c' k - c k) * z^k` (`Finset.sum_sub_distrib`, `sub_mul`, `ring`).  So
`(h₁.sub h₂).congr_left …` is the hypothesis of `eq_zero_of_isBigO_sum` with `a k = c' k - c k`;
conclude `c k = c' k` by `sub_eq_zero`.  (No Taylor theory is used.)

### 16. `hasJet_const`, `hasJet_id`, `hasJet_sum_range`

* `hasJet_const`: `S_d(fun k => if k = 0 then a else 0)(z) = a` (`Finset.sum_range_succ'`, the
  terms `k + 1` are `0`), so the function is `fun _ => 0`: `isBigO_zero` after `simp`.
* `hasJet_id`: `hasJet_polynomial X d` gives the jet `fun k => (X : ℂ[X]).coeff k =
  if 1 = k then 1 else 0` (`Polynomial.coeff_X`) and `eval z X = z` (`eval_X`); conclude with
  `congr_coeff` (`eq_comm`).  Alternatively directly: for `d = 0` the function is `z ↦ z`,
  `O(z^1)`; for `d ≥ 1` it is `0`.
* `hasJet_sum_range`: the function is identically `0` (`sub_self`): `isBigO_zero`.

### 17. `hasJet_polynomial`

Let `T := ∑ k ∈ range (d+1), C (p.coeff k) * X ^ k` and `R := p - T`.  Then
`R.eval z = p.eval z - S_d(p.coeff)(z)` (`eval_sub`, `eval_finsetSum`, `eval_mul`, `eval_C`,
`eval_pow`, `eval_X`) and, for `j ≤ d`, `R.coeff j = p.coeff j - p.coeff j = 0`
(`coeff_sub`, `finsetSum_coeff`, `coeff_C_mul_X_pow`, `Finset.sum_ite_eq`, `Finset.mem_range`).
Apply `isBigO_eval_of_coeff_eq_zero`.

### 18. `hasJet_sum_monomial`

Apply `hasJet_polynomial` to `p := ∑ i ∈ s, C (a i) * X ^ i`: `p.eval z = ∑ i ∈ s, a i * z ^ i`
(`eval_finsetSum`, `eval_mul`, `eval_C`, `eval_pow`, `eval_X`) and
`p.coeff k = ∑ i ∈ s, if k = i then a i else 0 = if k ∈ s then a k else 0`
(`finsetSum_coeff`, `coeff_C_mul_X_pow`, `Finset.sum_ite_eq`).  Use `HasJet.congr_coeff` and
a `funext` rewriting of the function (`show` / `HasJet.congr_eventuallyEq` with
`Filter.Eventually.of_forall`).

### 19. `HasJet.add`, `HasJet.sub`, `HasJet.const_mul`

`(F z + G z) - S_d(a + b)(z) = (F z - S_d(a)(z)) + (G z - S_d(b)(z))`
(`Finset.sum_add_distrib`, `add_mul`, `ring`): `(hF.add hG).congr_left`.  Same with `sub`
(`Finset.sum_sub_distrib`, `sub_mul`).  For `const_mul`:
`a * F z - S_d(a • c)(z) = a * (F z - S_d(c)(z))` (`Finset.mul_sum`, `mul_assoc`, `mul_sub`):
`(h.const_mul_left a).congr_left`.

### 20. `HasJet.sum`

`(∑ i ∈ s, F i z) - S_d(∑ i, c i)(z) = ∑ i ∈ s, (F i z - S_d(c i)(z))`: rewrite
`(∑ i ∈ s, c i k) * z^k = ∑ i ∈ s, c i k * z^k` (`Finset.sum_mul`), swap sums (`Finset.sum_comm`),
`Finset.sum_sub_distrib`.  Then `IsBigO.fun_sum h`.  (Or `Finset.induction_on` with `add`.)

### 21. `HasJet.mul`

Write `P = S_d(a)`, `Q = S_d(b)`.  Then
`F G - S_d(coeff (mk a * mk b)) = (F - P) G + P (G - Q) + (P Q - S_d(coeff (mk a * mk b)))`
(`ring`).
* `(F - P) G = O(z^{d+1} · 1)`: `hF.mul hG.continuousAt.isBigO` (`IsBigO.mul`,
  `ContinuousAt.isBigO : f =O[𝓝 x] fun _ => (1 : ℂ)`), then `mul_one`.
* `P (G - Q) = O(1 · z^{d+1})`: `P` is continuous (`continuous_finset_sum` / `fun_prop`), so
  `(Pcont.continuousAt.isBigO).mul hG`, then `one_mul`.
* the last term: `isBigO_jetSum_mul_sub a b d`.
Add the three (`IsBigO.add`) and `congr_left` with the `ring` identity.

### 22. `HasJet.pow`

Induction on `r`.  `r = 0`: `F z ^ 0 = 1` and `PowerSeries.coeff k (mk a ^ 0) = coeff k 1 =
if k = 0 then 1 else 0` (`pow_zero`, `PowerSeries.coeff_one`): `hasJet_const 1 d`.
Step: `F z ^ (r+1) = F z ^ r * F z` (`pow_succ`); `(ih.mul h)` has jet
`coeff k (mk (fun k => coeff k (mk a ^ r)) * mk a) = coeff k (mk a ^ r * mk a)` (`mk_coeff`)
`= coeff k (mk a ^ (r+1))` (`pow_succ`).

### 23. `HasJet.sub_const`

`h.sub (hasJet_const b d)` has jet `a k - if k = 0 then b else 0`, which equals
`coeff k (mk a - C b)` (`map_sub`, `PowerSeries.coeff_mk`, `PowerSeries.coeff_C`).

### 24. `HasJet.inv`

Let `g k := PowerSeries.coeff k (mk a)⁻¹` and `Q := S_d(g)`.
1. `F 0 = a 0 ≠ 0` (`apply_zero`); `F` is continuous at `0` (`continuousAt`), so
   `hne : ∀ᶠ z in 𝓝 0, F z ≠ 0` (`ContinuousAt.eventually_ne`) and
   `hb : (fun z => (F z)⁻¹) =O[𝓝 0] fun _ => (1 : ℂ)` (`(hc.inv₀ h0).isBigO`, `ContinuousAt.inv₀`).
2. `hFQ := hF.mul (hasJet_sum_range g d)` has jet `coeff k (mk a * mk g)`; `mk g = (mk a)⁻¹`
   (`mk_coeff`) and `mk a * (mk a)⁻¹ = 1` (`PowerSeries.mul_inv_cancel _ h`, where
   `h : PowerSeries.constantCoeff (mk a) ≠ 0` from `PowerSeries.constantCoeff_mk` and `ha`).  So
   `hFQ.congr_coeff` gives the jet `fun k => if k = 0 then 1 else 0` (`PowerSeries.coeff_one`),
   whose jet polynomial is `1`: `(fun z => F z * Q z - 1) =O[𝓝 0] fun z => z ^ (d+1)`.
3. On `{F z ≠ 0}`: `(F z)⁻¹ - Q z = (F z)⁻¹ * (-(F z * Q z - 1))` (`field_simp`; `ring`).
   So `(hb.mul (step 2).neg_left)` gives `O(1 · z^{d+1})`; transport with `IsBigO.congr'`
   using `hne` (eventual equality) and `one_mul`.

Notes (rv3 4.2, tested): in step 2, after `rw [mk_coeff, PowerSeries.mul_inv_cancel _ h] at hFQ`,
the jet polynomial `∑ k ∈ range (d+1), coeff k 1 * z ^ k` collapses to `1` with
`Finset.sum_range_succ'` and `simp [PowerSeries.coeff_one]`; transport the resulting statement
with `IsBigO.congr_left` (a `convert … using 2` leaves a disjunctive side goal).

### 25. `HasJet.div`

`F z / G z = F z * (G z)⁻¹` (`div_eq_mul_inv`); `hF.mul (hG.inv hb)` has the jet
`coeff k (mk a * mk (fun k => coeff k (mk b)⁻¹)) = coeff k (mk a * (mk b)⁻¹)` (`mk_coeff`).

### 26. `HasJet.mul_X`

1. `∑ k ∈ range (d+2), coeff k (X * mk g) * z^k = z * S_d(g)(z)`: `Finset.sum_range_succ'`
   (the `k = 0` term is `0` by `PowerSeries.coeff_zero_X_mul`), `PowerSeries.coeff_succ_X_mul`,
   `PowerSeries.coeff_mk`, `pow_succ`, `Finset.mul_sum`, `ring`.
2. So `z G z - (that) = z * (G z - S_d(g)(z))`, and
   `(isBigO_refl (fun z : ℂ => z) _).mul h : … =O[𝓝 0] fun z => z * z ^ (d+1)`;
   `z * z^(d+1) = z^(d+1+1)` (`pow_succ'`).  `congr_left`.

### 27. `HasJet.of_mul_X`

Let `Q := S_d(fun k => g (k+1))` and `E z := G z - Q z`.
1. `g 0 = 0`: `h.apply_zero : 0 * G 0 = g 0` (`zero_mul`).
2. Identity: `∑ k ∈ range (d+2), g k * z^k = z * Q z` (`Finset.sum_range_succ'`, `g 0 = 0`,
   `pow_succ`, `Finset.mul_sum`, `ring`).  Hence `h` says
   `(fun z => z * E z) =O[𝓝 0] fun z => z ^ (d + 2)`.
3. `obtain ⟨C, hC0, hC⟩ := this.exists_pos` (`IsBigO.exists_pos`), `hC.bound` gives
   `∀ᶠ z in 𝓝 0, ‖z * E z‖ ≤ C * ‖z ^ (d+2)‖`.  For `z ≠ 0` this yields
   `‖E z‖ ≤ C * ‖z‖ ^ (d+1)` (`norm_mul`, `norm_pow`, `pow_succ`, divide by `‖z‖ > 0`:
   `le_of_mul_le_mul_left` after rearranging).
4. `E 0 = 0`: `E` is continuous at `0` (`hG.sub` with the polynomial `Q` continuous).  Along
   `𝓝[≠] 0` (which is `NeBot`), `E → 0` by `squeeze_zero_norm'` (eventual bound of step 3 on
   `𝓝[≠] 0`, obtained from `nhdsWithin_le_nhds` and `eventually_mem_nhdsWithin`; and
   `C * ‖z‖^(d+1) → 0` by continuity, `tendsto_norm_zero`, `Tendsto.pow`, `Tendsto.const_mul`),
   and `E → E 0` (`(hE.tendsto).mono_left nhdsWithin_le_nhds`); `tendsto_nhds_unique` gives
   `E 0 = 0`.
5. Hence `∀ᶠ z in 𝓝 0, ‖E z‖ ≤ C * ‖z ^ (d+1)‖` (case `z = 0`: both sides `0`, since
   `0 ^ (d+1) = 0`; case `z ≠ 0`: step 3, `norm_pow`), i.e. `IsBigO.of_bound C`.  This is
   `HasJet G d (fun k => g (k+1))` by definition.

Tested snippet for step 4 (rv3 A.4), with
`hbd : ∀ᶠ z in 𝓝 0, z ≠ 0 → ‖G z - Q z‖ ≤ C * ‖z‖ ^ (d + 1)`:

```lean
  have t2 : Tendsto (fun z => G z - Q z) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun z : ℂ => C * ‖z‖ ^ (d + 1)) _ _)
    · filter_upwards [nhdsWithin_le_nhds hbd, self_mem_nhdsWithin] with z hz hz0
      exact hz hz0
    · have : Tendsto (fun z : ℂ => C * ‖z‖ ^ (d + 1)) (𝓝 0) (𝓝 (C * ‖(0:ℂ)‖ ^ (d + 1))) :=
        (continuous_const.mul (continuous_norm.pow _)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
```

then `tendsto_nhds_unique ((hE.tendsto).mono_left nhdsWithin_le_nhds) t2 : E 0 = 0`.

### 28. `HasJet.compJet_sub`

For each `r`, `(h.sub_const a).pow r` has the jet `coeff k (mk (fun k => coeff k (mk f - C a)) ^ r)
= coeff k ((mk f - C a) ^ r)` (`mk_coeff`); `.const_mul (c r)` gives
`c r * coeff k (w ^ r) = coeff k (C (c r) * w ^ r)` (`PowerSeries.coeff_C_mul`), with
`w = mk f - C a`.  `HasJet.sum (Finset.range (d + 1))` and
`∑ r, coeff k (C (c r) * w^r) = coeff k (compJet c d w)` (`compJet`, `map_sum`).
Use `congr_coeff` for these rewrites.

### 29. `exists_taylor_shift`

1. `φ := fun w => ψ (a + w)` is analytic at `0`:
   `hψ.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)` (`AnalyticAt.comp_of_eq`;
   the result is about `ψ ∘ (fun w => a + w)`, unfold `Function.comp`).
2. `AnalyticAt.exists_eq_sum_add_pow_mul` (Mathlib, `Analysis/Analytic/Order.lean`) gives `Φ`,
   `AnalyticAt ℂ Φ 0` and `∀ w, φ w = ∑ i ∈ range n, (w ^ i / i.factorial) • iteratedDeriv i φ 0
   + w ^ n • Φ w`.
3. `iteratedDeriv i φ 0 = iteratedDeriv i ψ a`: `congrFun (iteratedDeriv_comp_const_add i ψ a) 0`
   (`iteratedDeriv_comp_const_add : iteratedDeriv n (fun z => f (s + z)) = fun t =>
   iteratedDeriv n f (s + t)`) and `add_zero`.
4. `smul_eq_mul`; `(w ^ i / i!) * D = D / i! * w ^ i` (`ring`).  `ContinuousAt Φ 0` from
   `AnalyticAt.continuousAt`.

Tested (rv3 A.4; recompiled against the merged tree with the project linters):

```lean
  have hφ : AnalyticAt ℂ (fun w => ψ (a + w)) 0 :=
    hψ.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  obtain ⟨Φ, hΦ, hEq⟩ := hφ.exists_eq_sum_add_pow_mul n
  refine ⟨Φ, hΦ.continuousAt, fun w => ?_⟩
  rw [hEq w, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [iteratedDeriv_comp_const_add, add_zero, smul_eq_mul]
  ring
```

### 30. `HasJet.isBigO_comp_sub_taylor`

Let `a := F 0`, `n := d + 1`; take `Φ` from `exists_taylor_shift hψ n`.
1. With `w = F z - a` (`a + (F z - a) = F z`, `add_sub_cancel`): the function in the statement is
   `fun z => (F z - a) ^ (d+1) * Φ (F z - a)`.
2. `(h.isBigO_sub_apply_zero.pow (d+1))` : `(fun z => (F z - a)^(d+1)) =O[𝓝 0] fun z => z^(d+1)`
   (`IsBigO.pow`).
3. `Tendsto (fun z => F z - a) (𝓝 0) (𝓝 0)` (from `HasJet.continuousAt`, `tendsto_sub_nhds_zero_iff`)
   and `ContinuousAt Φ 0` give `Tendsto (fun z => Φ (F z - a)) (𝓝 0) (𝓝 (Φ 0))`
   (`ContinuousAt.tendsto.comp`), hence `=O[𝓝 0] fun _ => (1 : ℂ)` (`Filter.Tendsto.isBigO_one ℂ`).
4. Multiply (`IsBigO.mul`) and `mul_one`; `congr_left` with step 1.

### 31. `HasJet.comp`

`(hF.compJet_sub c (F 0)).congr_isBigO hrem`, where `c r = iteratedDeriv r ψ (F 0) / r.factorial`
and `hrem := hF.isBigO_comp_sub_taylor hψ` (which is exactly
`(fun z => ψ (F z) - ∑ r, c r * (F z - F 0)^r) =O[𝓝 0] fun z => z^(d+1)`).

### 32. `taylorCoeff_zero`, `taylorCoeff_congr`

`taylorCoeff F 0 = iteratedDeriv 0 F 0 / 0! = F 0` (`taylorCoeff`, `iteratedDeriv_zero`,
`Nat.factorial_zero`, `Nat.cast_one`, `div_one`).  `taylorCoeff_congr`: unfold and rewrite with
`Filter.EventuallyEq.iteratedDeriv_eq k h : iteratedDeriv k F 0 = iteratedDeriv k G 0`.

### 33. `AnalyticAt.hasJet_taylorCoeff`

`obtain ⟨G, hG, hFG⟩ := hF.exists_eq_sum_add_pow_mul (d + 1)` (Mathlib
`AnalyticAt.exists_eq_sum_add_pow_mul`, with `𝕜 = E = ℂ`).  For every `z`,
`F z - S_d(taylorCoeff F)(z) = z ^ (d+1) * G z`: rewrite `hFG z`, `smul_eq_mul`, unfold
`taylorCoeff` (`iteratedDeriv k F 0 / k.factorial`), `Finset.sum_congr` with
`(z^k / k!) * D = D / k! * z^k` (`ring`), `add_sub_cancel_left`.  Then
`(isBigO_refl _ _).mul hG.continuousAt.isBigO` and `mul_one`.  Tested (merged tree, project
linters):

```lean
  obtain ⟨G, hG, hFG⟩ := hF.exists_eq_sum_add_pow_mul (d + 1)
  have key : ∀ z, F z - ∑ k ∈ Finset.range (d + 1), taylorCoeff F k * z ^ k =
      z ^ (d + 1) * G z := by
    intro z
    rw [hFG z, smul_eq_mul]
    have : ∑ i ∈ Finset.range (d + 1), (z ^ i / (i.factorial : ℂ)) • iteratedDeriv i F 0 =
        ∑ k ∈ Finset.range (d + 1), taylorCoeff F k * z ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [taylorCoeff, smul_eq_mul]; ring
    rw [this]; ring
  unfold HasJet
  simp only [key]
  simpa using (isBigO_refl (fun z : ℂ => z ^ (d + 1)) (𝓝 0)).mul
    (hG.continuousAt.isBigO (F := ℂ))
```

### 34. `hasJet_iff_taylorCoeff`

`(→)`: `HasJet.unique h (AnalyticAt.hasJet_taylorCoeff hF d)` gives `c k = taylorCoeff F k`;
`symm`.  `(←)`: `(AnalyticAt.hasJet_taylorCoeff hF d).congr_coeff hc`.

### 35. `lemmaB_2` (pinned)

1. `h0 : F₁ 0 = F₂ 0` from `h 0 (Nat.zero_le d)` and `taylorCoeff_zero`.
2. `J₁ := AnalyticAt.hasJet_taylorCoeff h₁ d : HasJet F₁ d (taylorCoeff F₁)`;
   `J₂ := (AnalyticAt.hasJet_taylorCoeff h₂ d).congr_coeff (fun k hk => (h k hk).symm) :
   HasJet F₂ d (taylorCoeff F₁)`.
3. `K₁ := J₁.comp hψ` and `K₂ := J₂.comp (h0 ▸ hψ)` (ψ is analytic at `F₂ 0 = F₁ 0`).  Their
   jets are `coeff k (compJet (fun r => iteratedDeriv r ψ (F_i 0) / r!) d
   (mk (taylorCoeff F₁) - C (F_i 0)))`; after `rw [h0]` in `K₁` they coincide.
4. `ψ ∘ F_i` is analytic at `0`: `hψ.comp h₁` and `(h0 ▸ hψ).comp h₂` (`AnalyticAt.comp`;
   `ψ ∘ F` is defeq to `fun z => ψ (F z)`, use `show` or `Function.comp_def`).
5. `(hasJet_iff_taylorCoeff …).mp` on both, at `k ≤ d`: `taylorCoeff (ψ ∘ F₁) k = J k =
   taylorCoeff (ψ ∘ F₂) k`.

## Lean statements

(Verbatim copy of `WeightedL1/Jets.lean` at the scaffold commit; proofs are `sorry`.)

```lean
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
```

## NOTEBOOK candidates

* **N04-1 (G), Lemma B.2, TeX 1788–1817 (p. 26).** *Printed:* "We claim `A(z)` is analytic near
  0" (TeX 1801), followed only by the bound `|A(z)| ≤ ∑ n|c_n|ρ^{n−1} < ∞`; and later "where
  `C(z)` is analytic near 0 … Since `C(z) A(z)` is analytic near 0" (TeX 1811, 1815).
  *Correct:* the claim is true, but its justification is left implicit.  The printed estimate
  (TeX 1804) is termwise: `|c_n ∑_{j<n} (F₁ − α₀)^{n−1−j}(F₂ − α₀)^j| ≤ n|c_n|ρ^{n−1}` with
  `∑ n|c_n|ρ^{n−1} < ∞`.  By the Weierstrass M-test the series defining `A` converges uniformly
  near `0`; each term is analytic, so `A` is analytic (Weierstrass's theorem on uniform limits).
  The unstated step is this M-test/uniform-limit argument (the display reads as if only
  boundedness of `A` were claimed).  Boundedness alone would also suffice:
  `ψ(F₁) − ψ(F₂) = (F₁ − F₂)A = O(|z|^{d+1})`, and an analytic function that is `O(|z|^{d+1})` at
  `0` has vanishing Taylor coefficients of order `≤ d`.  *Why:* implicit step.  *Status:* M04,
  confirmed G by rv3 (text corrected after rv3; the same correction applies to coordinator item
  C-9).  The formalization proves Lemma B.2 from the jet calculus instead (both compositions have
  the computable jet `HasJet.comp`; route D, see N04-2).
* **N04-2 (S/D), composition of jets, used in TeX 445–499, 517–526, 1221–1225, 1442–1446.**
  The formalization never composes power series: the jet of `ψ ∘ F` of order `d` is the finite
  sum `∑_{r ≤ d} ψ^{(r)}(F(0))/r! · (f − F(0))^r` (`HasJet.comp`), obtained from Taylor's formula
  for `ψ` at `F(0)` with remainder `w^{d+1}Φ(w)`.  *Status:* M04, D (formalization divergence).

## Requests

* None to other modules.  No change to `Defs.lean` needed.
* **Tau Ceti (coordinator's extra resource):** searched `v4.36.0` (`TauCeti/Analysis`,
  `TauCeti/RingTheory`) for jets / Taylor coefficients via big-O, complex `tan`/`arctan`
  derivatives, derivative polynomials of `tan`: nothing usable.  `TauCeti.taylorSeries`
  (`TauCeti/Analysis/Analytic/TaylorSeries.lean`, Taylor series as a `PowerSeries` via iterated
  `dslope`, with `taylorSeries_mul`/`_pow`) is a different design (equalities of full Taylor
  series of analytic functions, not jets of non-analytic data) and would not shorten M04: the
  Mathlib route (`AnalyticAt.exists_eq_sum_add_pow_mul`) already gives everything.  No vendoring
  requested.

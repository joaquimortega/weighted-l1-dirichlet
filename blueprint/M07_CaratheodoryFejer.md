# M07 — The Carathéodory–Fejér theorem (`WeightedL1/CaratheodoryFejer.lean`)

**Paper.** §4.2, p. 5, TeX lines 292–365: Definition 4.1 (Schur class), Theorem 4.2
(Carathéodory–Fejér, **cited without proof in the paper, proved here**), Proposition 4.3.  Main
results: `theorem4_2`, `proposition4_3`.

**Files.**

| file | content |
|---|---|
| `WeightedL1/CaratheodoryFejer/Schur.lean` | Möbius maps of the disc, Schur class basics, `taylorCoeff` facts, maximum modulus, Schwarz step, `schurMobius`, `schurInv`, the jet bridge, `schurSeries` (§1–§5) |
| `WeightedL1/CaratheodoryFejer.lean` | module file: forward and backward induction, `theorem4_2`, `proposition4_3` (§6–§8) |

**Depends on.**
* M00 (`Defs`): `SchurClass`, `taylorCoeff`, `toeplitz`, `opNorm`.
* M03 (`Toeplitz`, owner B): `norm_sq_add_conj_mul_sub_norm_sq`, `one_add_conj_mul_ne_zero`,
  `one_sub_conj_mul_ne_zero`, `opNorm_nonneg`, `opNorm_toeplitz_congr`, `norm_le_opNorm_toeplitz`,
  `eq_zero_of_opNorm_toeplitz_le_one`, `opNorm_toeplitz_of_eq_zero`,
  `opNorm_toeplitz_succ_of_eq_zero`, `opNorm_toeplitz_mobius_le_one`, `coeff_eq_of_coeff_mul_eq`,
  `opNorm_toeplitz_le_of_norm_le`, `opNorm_toeplitz_smul`.
* M04 (`WeightedL1/Jets.lean`, owner C, merged in main `914da42`; forms quoted in §11): `HasJet`; `taylorCoeff_zero` (`taylorCoeff F 0 = F 0`), `taylorCoeff_congr`
  (`F =ᶠ[𝓝 0] G → taylorCoeff F k = taylorCoeff G k`), `mk_coeff`
  (`PowerSeries.mk (fun k => coeff k φ) = φ`, simp); and **only in the two bridge lemmas
  `SchurClass.hasJet` and `coeff_relation_of_eventuallyEq` (§4)**:
  `AnalyticAt.hasJet_taylorCoeff`, `HasJet.congr_coeff`, `HasJet.congr_eventuallyEq`,
  `HasJet.unique`, `hasJet_const`, `HasJet.add`, `HasJet.const_mul`, `HasJet.mul`,
  `HasJet.mul_X`.  `HasJet.inv` and `hasJet_iff_taylorCoeff` are **not** needed.

**Provides.**
* **`theorem4_2`**, **`proposition4_3`** (pinned).
* **`SchurClass.mul_const`**, `SchurClass.const_mul`, `SchurClass.const`,
  `SchurClass.analyticAt`, `SchurClass.norm_apply_zero_le_one`, `taylorCoeff_const_mul` (scaling
  helpers, README §5).
* `SchurClass.opNorm_toeplitz_taylorCoeff_le_one` (forward direction for `taylorCoeff F` itself),
  `exists_schurClass_of_opNorm_toeplitz_le_one` (backward direction).
* `taylorCoeff_const_fun` (Taylor coefficients of a constant; not in M04).

## 0. Overview: the Schur algorithm

Both directions of Theorem 4.2 are proved by induction on `d`, with the case split on `|c_0|`:
* `|c_0| > 1`: both sides are false (`|c_0| = |F(0)| ≤ 1`; `|c_0| ≤ ‖T_d(c)‖`, first column).
* `|c_0| = 1` (no induction needed): if `F ∈ 𝒮` and `|F(0)| = 1` then `F` is constant
  (maximum modulus), so `T_d(F) = c_0 I` has norm `1`; conversely `‖T_d(c)‖ ≤ 1` and `|c_0| = 1`
  force `c_k = 0` for `1 ≤ k ≤ d` (first column), and the constant `c_0` realizes `c`.
* `|c_0| < 1`, level `d + 1` from level `d` (the base `d = 0` is the constant case):
  * **(⇒)** `F ∈ 𝒮`, `a := F(0)`.  `G := (F − a)/(1 − ā F) ∈ 𝒮`, `G(0) = 0`; Schwarz's lemma
    (`Complex.norm_dslope_le_div_of_mapsTo_ball`, target a *closed* ball, so `|G| ≤ 1` suffices)
    gives `G₁ := dslope G 0 ∈ 𝒮` with `G = z G₁`.  The induction hypothesis gives
    `‖T_d(G₁)‖ ≤ 1`, the shift lemma `‖T_{d+1}(z G₁)‖ ≤ 1`.  The identity
    `F (1 + ā z G₁) = z G₁ + a` on `𝔻` becomes, at the level of jets,
    `F̂ (1 + ā Ê) ≡ Ê + a mod z^{d+2}` with `Ê = X · Ĝ₁`; the Toeplitz Möbius lemma (M03) gives
    `‖T_{d+1}(F)‖ ≤ 1`.
  * **(⇐)** `‖T_{d+1}(c)‖ ≤ 1`, `a := c_0`.  The power series `E := (C − a)(1 − ā C)⁻¹`
    (`schurSeries c`, `C = ∑ c_k z^k`) has `E(0) = 0` and `E (1 − ā C) = C − a`; by the Möbius
    lemma with parameter `−a`, `‖T_{d+1}(E)‖ ≤ 1`, by the shift lemma
    `‖T_d(e_1, …, e_{d+1})‖ ≤ 1`.  The induction hypothesis gives `G ∈ 𝒮` with these Taylor
    coefficients; `F := (z G + a)/(1 + ā z G) ∈ 𝒮` (`schurInv a G`).  Its Taylor coefficients:
    the identity `F (1 + ā z G) = z G + a` gives `F̂ (1 + ā E) ≡ E + a ≡ C (1 + ā E)` mod
    `z^{d+2}`, and `1 + ā E` is invertible, so `F̂ ≡ C` (`coeff_eq_of_coeff_mul_eq`, M03).

Only one statement connects functions to power series: `coeff_relation_of_eventuallyEq` (jets of
`F (1 + ā z G) = z G + a`), used in both directions; Taylor coefficients of every function in play
are obtained from `SchurClass.hasJet` (`F ∈ 𝒮` has jet `taylorCoeff F`).  No division of jets, no
`HasJet.inv`, no `hasJet_iff_taylorCoeff`.

Lean conventions: as in `M03_Toeplitz.md` §0 (ComplexOrder, deprecated `if_pos`/`if_neg`,
`Set.mem_setOf_eq`, `mul_le_one₀`).  Power series are written with qualified names
(`PowerSeries.C`, `PowerSeries.X`, `PowerSeries.mk`, `PowerSeries.coeff k` — the ring is implicit
in this Mathlib) because `Polynomial` is open in the header.  Useful: `PowerSeries.coeff_mk`,
`PowerSeries.coeff_C`, `PowerSeries.coeff_C_mul`, `PowerSeries.coeff_one`,
`PowerSeries.coeff_succ_X_mul`, `PowerSeries.coeff_zero_X_mul`,
`PowerSeries.coeff_zero_eq_constantCoeff_apply`, `PowerSeries.constantCoeff_C`,
`PowerSeries.constantCoeff_X`, `PowerSeries.eq_X_mul_shift_add_const`,
`PowerSeries.mul_inv_cancel`, `PowerSeries.inv_mul_cancel` (both need `constantCoeff φ ≠ 0`),
`PowerSeries.ext`.  `PowerSeries ℂ` is a commutative ring: `ring`, `linear_combination` work.
There is no `PowerSeries.mk_coeff`; use M04's `mk_coeff (φ) : PowerSeries.mk (fun k =>
PowerSeries.coeff k φ) = φ` (simp; in `WeightedL1/Jets.lean`) — do not re-prove it.

## 1. `Schur.lean`: Möbius maps of the closed disc

### 1.1 `norm_add_div_one_add_conj_mul_le_one`
`hD := one_add_conj_mul_ne_zero ha hw` (M03).  `norm_sq_add_conj_mul_sub_norm_sq 1 w a` (M03) with
`mul_one`, `norm_one`, `one_pow` reads `‖1 + ā w‖² − ‖w + a‖² = (1 − ‖a‖²)(1 − ‖w‖²) ≥ 0`
(`mul_nonneg`, `sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) _)`, using `ha.le`, `hw`).  Hence
`‖w + a‖ ≤ ‖1 + ā w‖` (`pow_le_pow_iff_left₀ … two_ne_zero`), and `norm_div`,
`(div_le_one (norm_pos_iff.2 hD)).2`.

### 1.2 `norm_sub_div_one_sub_conj_mul_le_one`
`have : (w - a) / (1 - conj a * w) = (w + -a) / (1 + conj (-a) * w) := by rw [map_neg]; ring`;
apply 1.1 with `a := -a` (`norm_neg`).

## 2. `Schur.lean`: the Schur class and Taylor coefficients

### 2.1 `SchurClass.analyticAt`
`hF.1.analyticAt (ball_mem_nhds 0 one_pos)` (`DifferentiableOn.analyticAt : DifferentiableOn ℂ f s →
s ∈ 𝓝 z → AnalyticAt ℂ f z`).

### 2.2 `SchurClass.norm_apply_zero_le_one`
`hF.2 0 (mem_ball_self one_pos)`.

### 2.3 `SchurClass.const`, `SchurClass.const_mul`, `SchurClass.mul_const`
`⟨differentiableOn_const a, fun _ _ => ha⟩`.  `const_mul`: `⟨hF.1.const_mul r, fun z hz => ?_⟩`,
`norm_mul`, then `‖r‖ * ‖F z‖ ≤ 1 * 1 = 1` (`mul_le_mul hr (hF.2 z hz) (norm_nonneg _)
zero_le_one`, `one_mul`).  `mul_const`: same with `hF.1.mul_const r`.

### 2.4 (removed: use M04 `taylorCoeff_zero : taylorCoeff F 0 = F 0`)

### 2.5 `taylorCoeff_const_fun`
`unfold taylorCoeff; rw [iteratedDeriv_const]` (`iteratedDeriv n (fun _ => c) x = if n = 0 then c
else 0`); `split_ifs with h`; `subst h; simp`; `simp`.

### 2.6 (removed: use M04 `taylorCoeff_congr (h : F =ᶠ[𝓝 0] G) (k)`)

### 2.7 `taylorCoeff_const_mul`
Tested: `unfold taylorCoeff; rw [iteratedDeriv_const_mul_field, mul_div_assoc]`
(`iteratedDeriv_const_mul_field (c) (f) : iteratedDeriv n (fun x => c * f x) x = c *
iteratedDeriv n f x`, no regularity needed).

## 3. `Schur.lean`: the unimodular case and the Schur step

### 3.1 `SchurClass.eqOn_of_norm_apply_zero_eq_one` (maximum modulus)
Tested:
```
refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
  isOpen_ball hF.1 (mem_ball_self one_pos) ?_
intro z hz
simp only [Set.mem_ofPred_eq, Function.comp_apply, h]   -- not the deprecated `Set.mem_setOf_eq`
exact hF.2 z hz
```
(`Complex.eqOn_of_isPreconnected_of_isMaxOn_norm : IsPreconnected U → IsOpen U → DifferentiableOn
ℂ f U → c ∈ U → IsMaxOn (norm ∘ f) U c → EqOn f (const E (f c)) U`.)

### 3.2 `SchurClass.taylorCoeff_eq_zero_of_norm_eq_one`
Tested:
```
have he : F =ᶠ[𝓝 0] fun _ => F 0 :=
  (hF.eqOn_of_norm_apply_zero_eq_one h).eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)
unfold taylorCoeff
rw [he.iteratedDeriv_eq, iteratedDeriv_const]
simp [show k ≠ 0 by omega]          -- avoid the deprecated `if_neg`
```
(`Filter.EventuallyEq.iteratedDeriv_eq (n) : f =ᶠ[𝓝 x] g → iteratedDeriv n f x = iteratedDeriv n
g x`; equivalently `rw [taylorCoeff_congr he, taylorCoeff_const_fun]` with M04's
`taylorCoeff_congr`.)

### 3.3 `schurMobius_apply_zero`
`simp [schurMobius]` (`sub_self`, `zero_div`).

### 3.4 `schurClass_schurMobius`
Differentiability: `(hF.1.sub (differentiableOn_const a)).div ((differentiableOn_const 1).sub
(hF.1.const_mul (conj a))) fun z hz => one_sub_conj_mul_ne_zero ha (hF.2 z hz)`
(`DifferentiableOn.div` needs `∀ x ∈ s, denominator x ≠ 0`).  Bound:
`norm_sub_div_one_sub_conj_mul_le_one ha (hF.2 z hz)`.

### 3.5 `schurClass_dslope_schurMobius` (Schwarz step)
Tested:
```
have hG := schurClass_schurMobius hF hF0
refine ⟨(differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hG.1, fun z hz => ?_⟩
have hmaps : Set.MapsTo (schurMobius (F 0) F) (ball 0 1)
    (closedBall (schurMobius (F 0) F 0) 1) := by
  intro w hw
  rw [schurMobius_apply_zero, mem_closedBall_zero_iff]
  exact hG.2 w hw
simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hG.1 hmaps hz
```
(`Complex.norm_dslope_le_div_of_mapsTo_ball : DifferentiableOn ℂ f (ball c R₁) → MapsTo f (ball c
R₁) (closedBall (f c) R₂) → z ∈ ball c R₁ → ‖dslope f c z‖ ≤ R₂ / R₁`;
`differentiableOn_dslope : s ∈ 𝓝 c → (DifferentiableOn ℂ (dslope f c) s ↔ DifferentiableOn ℂ f
s)`.)

### 3.6 `SchurClass.mul_one_add_eq`
`a := F 0`, `G := schurMobius a F`, `G₁ := dslope G 0`.
1. `hzG : z * G₁ z = G z`: `sub_smul_dslope G 0 z : (z − 0) • dslope G 0 z = G z − G 0`,
   `schurMobius_apply_zero`, `sub_zero`, `smul_eq_mul`.
2. `hD : 1 − conj a * F z ≠ 0` (`one_sub_conj_mul_ne_zero hF0 (hF.2 z hz)`).
3. Algebra: with `D = 1 − āF`, `F (D + ā(F − a)) = F − ā a F = (F − a) + a D`.  The recipe
   `field_simp; ring` **fails** in this Mathlib (rv2: `field_simp` rewrites the denominator to
   `1 - F z * conj (F 0)` without clearing it).  Tested proof (rv2 finding 10):
   ```lean
   have hzG : z * dslope (schurMobius (F 0) F) 0 z = schurMobius (F 0) F z := by
     have := sub_smul_dslope (schurMobius (F 0) F) 0 z
     rw [schurMobius_apply_zero, sub_zero, sub_zero, smul_eq_mul] at this
     exact this
   have hD : 1 - conj (F 0) * F z ≠ 0 := one_sub_conj_mul_ne_zero hF0 (hF.2 z hz)
   rw [hzG]; unfold schurMobius
   rw [div_eq_mul_inv]
   linear_combination (-(F z - F 0)) * mul_inv_cancel₀ hD
   ```

### 3.7 `schurClass_schurInv`
`w z := z * G z`; for `z ∈ 𝔻`, `‖w z‖ = ‖z‖ ‖G z‖ ≤ 1 * 1` (`norm_mul`, `mem_ball_zero_iff`,
`mul_le_mul`).  Differentiability: numerator `(differentiableOn_id.mul hG.1).add
(differentiableOn_const a)`, denominator `(differentiableOn_const 1).add
((differentiableOn_id.mul hG.1).const_mul (conj a))`, `DifferentiableOn.div` with
`one_add_conj_mul_ne_zero ha`.  Bound: `norm_add_div_one_add_conj_mul_le_one ha`.

### 3.8 `schurInv_mul_one_add_eq`
`unfold schurInv; exact div_mul_cancel₀ _ (one_add_conj_mul_ne_zero ha (…))` with the bound of
3.7 for `‖z * G z‖ ≤ 1`.

## 4. `Schur.lean`: the bridge to jets (the only uses of M04)

### 4.1 `SchurClass.hasJet`
`AnalyticAt.hasJet_taylorCoeff hF.analyticAt d` (M04; **not** with dot notation: the lemma is
`WL1.AnalyticAt.hasJet_taylorCoeff`, which dot notation on `AnalyticAt` does not reach).

### 4.2 `coeff_relation_of_eventuallyEq`
Notation: `P := PowerSeries.mk f`, `Ĝ := PowerSeries.X * PowerSeries.mk g`.
1. `h1 : HasJet (fun z => z * G z) (d + 1) (fun k => coeff k Ĝ)` — `HasJet.mul_X hG`.
2. `h2 : HasJet (fun z => 1 + conj a * (z * G z)) (d + 1) (fun k => coeff k (1 + C (conj a) * Ĝ))`
   — `(hasJet_const 1 (d + 1)).add (h1.const_mul (conj a))` (jet
   `fun k => (if k = 0 then 1 else 0) + conj a * coeff k Ĝ`); then `HasJet.congr_coeff` to reach
   this coefficient form (`map_add`, `PowerSeries.coeff_one`, `PowerSeries.coeff_C_mul`).
3. `h3 : HasJet (fun z => F z * (1 + conj a * (z * G z))) (d + 1)
   (fun k => coeff k (P * (1 + C (conj a) * Ĝ)))` — `hF.mul h2` has jet
   `fun k => coeff k (mk f * mk (fun k => coeff k S))`; `mk_coeff` (M04, simp) rewrites
   `mk (fun k => coeff k S)` to `S` (via `HasJet.congr_coeff` or `simp only [mk_coeff] at h3`).
4. `h4 : HasJet (fun z => z * G z + a) (d + 1) (fun k => coeff k (Ĝ + C a))` — `h1.add
   (hasJet_const a (d + 1))`, then `HasJet.congr_coeff` (`map_add`, `PowerSeries.coeff_C`).
5. `h3' : HasJet (fun z => z * G z + a) (d + 1) (…)` — `h3.congr_eventuallyEq h`.
6. `HasJet.unique h3' h4 k hk`.

## 5. `Schur.lean`: the Schur transform of a coefficient sequence

`schurSeries c := (mk c − C (c 0)) * (1 − C (conj (c 0)) * mk c)⁻¹` (a `def`, implemented).
Write `E := schurSeries c`, `Ĉ := mk c`, `a := c 0`, `S := 1 − C (conj a) * Ĉ`.

### 5.1 `constantCoeff_schurSeries`
Tested: `simp [schurSeries]`.

### 5.2 `X_mul_mk_coeff_succ_schurSeries`
Tested:
```
conv_rhs => rw [PowerSeries.eq_X_mul_shift_add_const (schurSeries c)]
rw [constantCoeff_schurSeries, map_zero, add_zero]
```

### 5.3 `schurSeries_mul`
1. `constantCoeff S = 1 − conj a * a = 1 − ‖a‖²` (`map_sub`, `map_one`, `map_mul`,
   `PowerSeries.constantCoeff_C`, `PowerSeries.constantCoeff_mk`,
   `Complex.conj_mul' : conj z * z = ‖z‖ ^ 2`), `≠ 0` because `‖a‖² < 1`
   (`pow_lt_one₀ (norm_nonneg _) hc two_ne_zero`); take real parts.
2. `1 + C (conj (−a)) * Ĉ = S` (`map_neg` twice, `neg_mul`, `← sub_eq_add_neg`).
3. `E * S = (Ĉ − C a) * (S⁻¹ * S) = Ĉ − C a` (`mul_assoc`, `PowerSeries.inv_mul_cancel S hS`,
   `mul_one`) `= Ĉ + C (−a)` (`map_neg`, `sub_eq_add_neg`).

Tested proof (step 1 from rv2 finding 11; compiles with the project linters):
```lean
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
```

### 5.4 `mk_mul_schurSeries`
`have h := schurSeries_mul hc; simp only [map_neg] at h` (now `h : E * (1 + -C (conj a) * Ĉ) =
Ĉ + -C a`); `linear_combination (-1 : PowerSeries ℂ) * h`.  (Algebra: `E − ā E Ĉ = Ĉ − a` ⇔
`E + a = Ĉ + ā E Ĉ = Ĉ (1 + ā E)`.)

## 6. `CaratheodoryFejer.lean`: the forward direction

### 6.1 `SchurClass.opNorm_toeplitz_taylorCoeff_of_norm_eq_one`
`rw [opNorm_toeplitz_of_eq_zero (fun k hk1 _ => hF.taylorCoeff_eq_zero_of_norm_eq_one h hk1),
taylorCoeff_zero, h]` (`taylorCoeff_zero` from M04).

### 6.2 `cf_forward_step`
`a := F 0`, `G₁ := dslope (schurMobius a F) 0`, `g := taylorCoeff G₁`,
`Ê := PowerSeries.X * PowerSeries.mk g`.
1. `hG₁ := schurClass_dslope_schurMobius hF hF0`; `ih G₁ hG₁ : opNorm (toeplitz d g) ≤ 1`.
2. `hQ : opNorm (toeplitz (d + 1) fun k => coeff k Ê) ≤ 1`:
   `opNorm_toeplitz_succ_of_eq_zero (e := fun k => coeff k Ê) (PowerSeries.coeff_zero_X_mul _)`
   rewrites it as `opNorm (toeplitz d fun k => coeff (k + 1) Ê)`, and
   `coeff (k + 1) Ê = g k` (`PowerSeries.coeff_succ_X_mul`, `PowerSeries.coeff_mk`; `simp only`
   under the binder).
3. `hev : ∀ᶠ z in 𝓝 0, F z * (1 + conj a * (z * G₁ z)) = z * G₁ z + a`:
   `Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz => hF.mul_one_add_eq hF0 hz`.
4. `hPQ := coeff_relation_of_eventuallyEq (hF.hasJet (d + 1)) (hG₁.hasJet d) hev`.
5. `opNorm_toeplitz_mobius_le_one (P := PowerSeries.mk (taylorCoeff F)) (Q := Ê) hF0 hQ hPQ`
   gives `opNorm (toeplitz (d + 1) fun k => coeff k (mk (taylorCoeff F))) ≤ 1`; `simp only
   [PowerSeries.coeff_mk] at this` gives the goal.

### 6.3 `SchurClass.opNorm_toeplitz_taylorCoeff_le_one`
`induction d generalizing F with`
* `zero`: `rw [opNorm_toeplitz_of_eq_zero (fun k h1 h2 => absurd h2 (by omega)),
  taylorCoeff_zero]; exact hF.norm_apply_zero_le_one`.
* `succ d ih` (`ih : ∀ {F}, SchurClass F → …`, the binder stays implicit — tested):
  `rcases hF.norm_apply_zero_le_one.lt_or_eq with h | h`;
  `exact cf_forward_step (fun G hG => ih hG) hF h`;
  `exact (hF.opNorm_toeplitz_taylorCoeff_of_norm_eq_one h _).le`.

## 7. `CaratheodoryFejer.lean`: the backward direction

### 7.1 `exists_schurClass_const`
`refine ⟨fun _ => c 0, SchurClass.const ((norm_le_opNorm_toeplitz c (Nat.zero_le d)).trans h),
fun k hk => ?_⟩`; `rw [taylorCoeff_const_fun]`; `split_ifs with hk0`; `subst hk0; rfl`;
`exact (hc k (Nat.one_le_iff_ne_zero.2 hk0) hk).symm`.

### 7.2 `opNorm_toeplitz_schurSeries_le_one`
`E := schurSeries c`.
1. `hE : opNorm (toeplitz (d + 1) fun k => coeff k E) ≤ 1 :=
   opNorm_toeplitz_mobius_le_one (P := E) (Q := PowerSeries.mk c) (a := -c 0)
   (by rwa [norm_neg]) (by simpa only [PowerSeries.coeff_mk] using h)
   (fun k _ => by rw [schurSeries_mul hc0])`.
2. `he : (fun k => coeff k E) 0 = 0` (`PowerSeries.coeff_zero_eq_constantCoeff_apply`,
   `constantCoeff_schurSeries`).
3. `rw [opNorm_toeplitz_succ_of_eq_zero he] at hE; exact hE`.

### 7.3 `taylorCoeff_schurInv`
`a := c 0`, `E := schurSeries c`, `e' k := coeff (k + 1) E`, `F := schurInv a G`,
`S := 1 + C (conj a) * E`.
1. `hF := schurClass_schurInv hG hc0`.
2. `hev : ∀ᶠ z in 𝓝 0, F z * (1 + conj a * (z * G z)) = z * G z + a` (3.8 on the ball,
   `Filter.eventually_of_mem (ball_mem_nhds 0 one_pos)`).
3. `hGj : HasJet G d e' := (hG.hasJet d).congr_coeff hGc` (M04 `HasJet.congr_coeff`).
4. `hrel := coeff_relation_of_eventuallyEq (hF.hasJet (d + 1)) hGj hev`; rewrite
   `X * mk e' = E` (`X_mul_mk_coeff_succ_schurSeries`): for `k ≤ d + 1`,
   `coeff k (mk (taylorCoeff F) * S) = coeff k (E + C a)`.
5. `E + C a = mk c * S` (`(mk_mul_schurSeries hc0).symm`).
6. `constantCoeff S = 1 ≠ 0` (`map_add`, `map_one`, `map_mul`, `constantCoeff_schurSeries`,
   `mul_zero`, `add_zero`).
7. `coeff_eq_of_coeff_mul_eq (P := mk (taylorCoeff F)) (P' := mk c) hS (fun k hk => …) k hk`
   and `PowerSeries.coeff_mk` on both sides.

### 7.4 `cf_backward_step`
`obtain ⟨G, hG, hGc⟩ := ih _ (opNorm_toeplitz_schurSeries_le_one hc0 h)`;
`exact ⟨schurInv (c 0) G, schurClass_schurInv hG hc0, taylorCoeff_schurInv hc0 hG hGc⟩`.

### 7.5 `exists_schurClass_of_opNorm_toeplitz_le_one`
`induction d generalizing c with`
* `zero`: `exists_schurClass_const h (fun k h1 h2 => absurd h2 (by omega))`.
* `succ d ih`: `have h0 := (norm_le_opNorm_toeplitz c (Nat.zero_le _)).trans h`;
  `rcases h0.lt_or_eq with hlt | heq`;
  `exact cf_backward_step (fun c' hc' => ih hc') hlt h`;
  `exact exists_schurClass_const h (fun k h1 h2 => eq_zero_of_opNorm_toeplitz_le_one h heq h1 h2)`.

## 8. `CaratheodoryFejer.lean`: Theorem 4.2 and Proposition 4.3

### 8.1 `theorem4_2`
`constructor`.  (⇒) `rintro ⟨F, hF, hFc⟩; rw [← opNorm_toeplitz_congr hFc];
exact hF.opNorm_toeplitz_taylorCoeff_le_one d` (`opNorm_toeplitz_congr hFc : opNorm (toeplitz d
(taylorCoeff F)) = opNorm (toeplitz d c)`).  (⇐) `exists_schurClass_of_opNorm_toeplitz_le_one d`.

### 8.2 `proposition4_3` (paper lines 341–365)
`exists_schurClass_of_opNorm_toeplitz_le_one d ((opNorm_toeplitz_le_of_norm_le hc).trans
(hG.opNorm_toeplitz_taylorCoeff_le_one d))`.

## 9. Lean statements

Verbatim copy of the scaffold's docstrings, statements and definitions (generated mechanically; proof bodies normalized to `by sorry`).  Every file starts with the header of `Defs.lean`, `module`, the `public import`s, `@[expose] public noncomputable section`, `open Complex Polynomial Metric Real Filter Topology`, `open scoped ComplexConjugate ComplexOrder` (M03 files also `Matrix`), `namespace WL1`.

### `WeightedL1/CaratheodoryFejer/Schur.lean`

```lean
/-- `|(w + a)/(1 + ā w)| ≤ 1` for `|a| < 1`, `|w| ≤ 1`. -/
theorem norm_add_div_one_add_conj_mul_le_one {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖(w + a) / (1 + conj a * w)‖ ≤ 1 := by sorry

/-- `|(w - a)/(1 - ā w)| ≤ 1` for `|a| < 1`, `|w| ≤ 1`. -/
theorem norm_sub_div_one_sub_conj_mul_le_one {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖(w - a) / (1 - conj a * w)‖ ≤ 1 := by sorry

/-- A function of the Schur class is analytic at `0`. -/
theorem SchurClass.analyticAt {F : ℂ → ℂ} (hF : SchurClass F) : AnalyticAt ℂ F 0 := by sorry

/-- `|F(0)| ≤ 1` for `F ∈ 𝒮`. -/
theorem SchurClass.norm_apply_zero_le_one {F : ℂ → ℂ} (hF : SchurClass F) : ‖F 0‖ ≤ 1 := by sorry

/-- Constants of modulus at most `1` are in `𝒮`. -/
theorem SchurClass.const {a : ℂ} (ha : ‖a‖ ≤ 1) : SchurClass fun _ => a := by sorry

/-- `r F ∈ 𝒮` for `F ∈ 𝒮`, `|r| ≤ 1`. -/
theorem SchurClass.const_mul {F : ℂ → ℂ} (hF : SchurClass F) {r : ℂ} (hr : ‖r‖ ≤ 1) :
    SchurClass fun z => r * F z := by sorry

/-- `F r ∈ 𝒮` for `F ∈ 𝒮`, `|r| ≤ 1`. -/
theorem SchurClass.mul_const {F : ℂ → ℂ} (hF : SchurClass F) {r : ℂ} (hr : ‖r‖ ≤ 1) :
    SchurClass fun z => F z * r := by sorry

/-- Taylor coefficients of a constant function. -/
theorem taylorCoeff_const_fun (a : ℂ) (k : ℕ) :
    taylorCoeff (fun _ => a) k = if k = 0 then a else 0 := by sorry

/-- Taylor coefficients of a scalar multiple (no regularity needed). -/
theorem taylorCoeff_const_mul (r : ℂ) (F : ℂ → ℂ) (k : ℕ) :
    taylorCoeff (fun z => r * F z) k = r * taylorCoeff F k := by sorry

/-- **Maximum modulus**: if `F ∈ 𝒮` and `|F(0)| = 1`, then `F` is constant on `𝔻`. -/
theorem SchurClass.eqOn_of_norm_apply_zero_eq_one {F : ℂ → ℂ} (hF : SchurClass F)
    (h : ‖F 0‖ = 1) : Set.EqOn F (fun _ => F 0) (ball 0 1) := by sorry

/-- If `F ∈ 𝒮` and `|F(0)| = 1`, all Taylor coefficients of positive order vanish. -/
theorem SchurClass.taylorCoeff_eq_zero_of_norm_eq_one {F : ℂ → ℂ} (hF : SchurClass F)
    (h : ‖F 0‖ = 1) {k : ℕ} (hk : 1 ≤ k) : taylorCoeff F k = 0 := by sorry

/-- The Möbius map moving `a` to `0`, applied to `F`: `(F z - a)/(1 - ā F z)`. -/
def schurMobius (a : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (F z - a) / (1 - conj a * F z)

/-- The inverse Schur step: `(z G z + a)/(1 + ā z G z)`. -/
def schurInv (a : ℂ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z * G z + a) / (1 + conj a * (z * G z))

/-- `schurMobius (F 0) F` vanishes at `0`. -/
theorem schurMobius_apply_zero (F : ℂ → ℂ) : schurMobius (F 0) F 0 = 0 := by sorry

/-- `schurMobius a F ∈ 𝒮` for `F ∈ 𝒮`, `|a| < 1`. -/
theorem schurClass_schurMobius {F : ℂ → ℂ} (hF : SchurClass F) {a : ℂ} (ha : ‖a‖ < 1) :
    SchurClass (schurMobius a F) := by sorry

/-- **Schwarz step**: for `F ∈ 𝒮` with `|F(0)| < 1`, the function
`G₁ = dslope (schurMobius (F 0) F) 0` (so that `schurMobius (F 0) F z = z G₁ z`) is in `𝒮`. -/
theorem schurClass_dslope_schurMobius {F : ℂ → ℂ} (hF : SchurClass F) (hF0 : ‖F 0‖ < 1) :
    SchurClass (dslope (schurMobius (F 0) F) 0) := by sorry

/-- The relation `F (1 + ā z G₁) = z G₁ + a` on `𝔻`, with `a = F 0` and
`G₁ = dslope (schurMobius (F 0) F) 0`. -/
theorem SchurClass.mul_one_add_eq {F : ℂ → ℂ} (hF : SchurClass F) (hF0 : ‖F 0‖ < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    F z * (1 + conj (F 0) * (z * dslope (schurMobius (F 0) F) 0 z)) =
      z * dslope (schurMobius (F 0) F) 0 z + F 0 := by sorry

/-- `schurInv a G ∈ 𝒮` for `G ∈ 𝒮`, `|a| < 1`. -/
theorem schurClass_schurInv {G : ℂ → ℂ} (hG : SchurClass G) {a : ℂ} (ha : ‖a‖ < 1) :
    SchurClass (schurInv a G) := by sorry

/-- The relation `F (1 + ā z G) = z G + a` on `𝔻` for `F = schurInv a G`. -/
theorem schurInv_mul_one_add_eq {G : ℂ → ℂ} (hG : SchurClass G) {a : ℂ} (ha : ‖a‖ < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    schurInv a G z * (1 + conj a * (z * G z)) = z * G z + a := by sorry

/-- A function of the Schur class has its Taylor coefficients as jet, to every order. -/
theorem SchurClass.hasJet {F : ℂ → ℂ} (hF : SchurClass F) (d : ℕ) :
    HasJet F d (taylorCoeff F) := by sorry

/-- **Jets of the Schur relation**: if `F` has jet `f` to order `d + 1`, `G` has jet `g` to
order `d`, and `F (1 + ā z G) = z G + a` near `0`, then
`f (1 + ā X g) ≡ X g + a` modulo `z^{d+2}` as power series. -/
theorem coeff_relation_of_eventuallyEq {F G : ℂ → ℂ} {a : ℂ} {d : ℕ} {f g : ℕ → ℂ}
    (hF : HasJet F (d + 1) f) (hG : HasJet G d g)
    (h : ∀ᶠ z in 𝓝 0, F z * (1 + conj a * (z * G z)) = z * G z + a) :
    ∀ k ≤ d + 1,
      PowerSeries.coeff k (PowerSeries.mk f *
          (1 + PowerSeries.C (conj a) * (PowerSeries.X * PowerSeries.mk g))) =
        PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk g + PowerSeries.C a) := by sorry

/-- The Schur transform of the power series `C = ∑ c_k z^k`:
`(C - c_0)(1 - c̄_0 C)⁻¹` (its constant coefficient is `0`). -/
def schurSeries (c : ℕ → ℂ) : PowerSeries ℂ :=
  (PowerSeries.mk c - PowerSeries.C (c 0)) *
    (1 - PowerSeries.C (conj (c 0)) * PowerSeries.mk c)⁻¹

/-- The constant coefficient of `schurSeries c` is `0`. -/
theorem constantCoeff_schurSeries (c : ℕ → ℂ) :
    PowerSeries.constantCoeff (schurSeries c) = 0 := by sorry

/-- `schurSeries c = X · ∑_k e_{k+1} z^k`. -/
theorem X_mul_mk_coeff_succ_schurSeries (c : ℕ → ℂ) :
    PowerSeries.X * PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) (schurSeries c)) =
      schurSeries c := by sorry

/-- `E (1 - c̄_0 C) = C - c_0` for `E = schurSeries c`, written as a Möbius relation with
parameter `-c_0`. -/
theorem schurSeries_mul {c : ℕ → ℂ} (hc : ‖c 0‖ < 1) :
    schurSeries c * (1 + PowerSeries.C (conj (-c 0)) * PowerSeries.mk c) =
      PowerSeries.mk c + PowerSeries.C (-c 0) := by sorry

/-- The inverse relation `C (1 + c̄_0 E) = E + c_0` for `E = schurSeries c`. -/
theorem mk_mul_schurSeries {c : ℕ → ℂ} (hc : ‖c 0‖ < 1) :
    PowerSeries.mk c * (1 + PowerSeries.C (conj (c 0)) * schurSeries c) =
      schurSeries c + PowerSeries.C (c 0) := by sorry
```

### `WeightedL1/CaratheodoryFejer.lean`

```lean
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
```

## 10. NOTEBOOK candidates

(Verdicts of the referee report `reviews/rv2_M03-M07.md` applied.)

- **CF-1 (G)** = coordinator C-1, Theorem 4.2, lines 314–323: cited from [sarason1967,
  AglerMcCarthy2002] without proof.  The formalization proves it by the Schur algorithm
  (induction on `d`, both directions together, §0 above); ingredients: Toeplitz matrices as a
  ring homomorphism from power series, the Möbius lemma `‖(1+āX)u‖² − ‖(X+a)u‖² =
  (1−|a|²)(‖u‖² − ‖Xu‖²)`, the shift lemma, Schwarz's lemma and maximum modulus.
- **CF-2 (D)**, Definition 4.1, line 297: `𝒮` consists of functions `𝔻 → ℂ`; in the
  formalization `SchurClass F` constrains `F : ℂ → ℂ` only on `ball 0 1` (Defs).  Taylor
  coefficients only depend on the germ at `0` (M04 `taylorCoeff_congr`).
- **CF-3 (S)** = coordinator C-7 (merged with M03's former 43-1), Proposition 4.3, line 332:
  "`φ_j ≥ 0`" follows from `|c_j| ≤ φ_j`; the pinned statement has the single hypothesis
  `(‖c k‖ : ℂ) ≤ taylorCoeff G k`, and the domination lemma `opNorm_toeplitz_le_of_norm_le` (M03)
  the single hypothesis `(‖c k‖ : ℂ) ≤ a k`.
- Rejected by rv2 and dropped: CF-4 (the scaling by `ρ` in Lemma 7.3 is fully justified in the
  paper), CF-5 (a remark on Mathlib's Schwarz lemma, moved to §12).

## 11. Requests

- **M04 (owner C) — forms used, as in the merged `WeightedL1/Jets.lean` (main `914da42`)**
  (please keep them):
  * `AnalyticAt.hasJet_taylorCoeff {F} (hF : AnalyticAt ℂ F 0) (d : ℕ) : HasJet F d (taylorCoeff F)`
    (called as `AnalyticAt.hasJet_taylorCoeff hF d`);
  * `HasJet.congr_coeff (h : HasJet F d c) (hc : ∀ k ≤ d, c k = c' k) : HasJet F d c'`;
  * `HasJet.congr_eventuallyEq (h : HasJet F d c) (hFG : F =ᶠ[𝓝 0] G) : HasJet G d c`;
  * `HasJet.unique (h₁ : HasJet F d c) (h₂ : HasJet F d c') : ∀ k ≤ d, c k = c' k`;
  * `hasJet_const (a : ℂ) (d : ℕ) : HasJet (fun _ => a) d (fun k => if k = 0 then a else 0)`;
  * `HasJet.add (hF : HasJet F d a) (hG : HasJet G d b) : HasJet (fun z => F z + G z) d
    (fun k => a k + b k)`;
  * `HasJet.const_mul (h : HasJet F d c) (a : ℂ) : HasJet (fun z => a * F z) d (fun k => a * c k)`;
  * `HasJet.mul (hF : HasJet F d a) (hG : HasJet G d b) : HasJet (fun z => F z * G z) d
    (fun k => PowerSeries.coeff k (PowerSeries.mk a * PowerSeries.mk b))`;
  * `HasJet.mul_X (h : HasJet G d g) : HasJet (fun z => z * G z) (d + 1)
    (fun k => PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk g))` — **load-bearing**: it raises
    the order from `d` to `d + 1` (used in both Schur steps);
  * `taylorCoeff_zero (F) : taylorCoeff F 0 = F 0`, `taylorCoeff_congr (h : F =ᶠ[𝓝 0] G) (k)`,
    `mk_coeff (φ) : PowerSeries.mk (fun k => PowerSeries.coeff k φ) = φ`.
  `HasJet.inv` and `hasJet_iff_taylorCoeff` are not needed by M07.
- **Name coordination**: M07 declares `taylorCoeff_const_fun` and `taylorCoeff_const_mul`
  (`taylorCoeff (fun z => r * F z) k = r * taylorCoeff F k`, Mathlib-only proofs), which M04 does
  not have.  (Earlier drafts of M07 also had copies of M04's `taylorCoeff_zero`,
  `taylorCoeff_congr`; they were removed.)
- **To M12 (owner D)**: `exists_bounded_of_opNorm_le` (in `Rigidity.lean`) is a corollary of M07:
  with `F ∈ 𝒮` realizing `fun k => (ρ : ℂ)⁻¹ * c k` (`theorem4_2`, after
  `opNorm_toeplitz_smul d (ρ : ℂ)⁻¹ c = ρ⁻¹ * opNorm (toeplitz d c) ≤ 1`), take
  `B = fun z => (ρ : ℂ) * F z`; `hF.1.const_mul`, `‖B z‖ = ρ ‖F z‖ ≤ ρ`, and
  `taylorCoeff_const_mul` + `mul_inv_cancel_left₀`.  (It could equally live in M07; coordinator's
  choice.)  The forward direction for the Taylor coefficients of a Schur function is
  `SchurClass.opNorm_toeplitz_taylorCoeff_le_one` (or `(theorem4_2 d η).1`).
- **To M13 (owner F)**: `norm_eq_of_opNorm_toeplitz` (in `Equality/Common.lean`) follows from M03:
  `opNorm_toeplitz_le_of_norm_le hle` gives `1 = ‖T(η)‖ ≤ ‖T(α)‖ ≤ 1`, then
  `norm_eq_of_opNorm_toeplitz_eq hpos hle (h : opNorm (toeplitz d α) = opNorm (toeplitz d η))`
  (Lemma B.3 for Toeplitz matrices).  The odd version: `lemma7_6` for `α` and `η` reduces to
  `toeplitz m (fun k => _ (2 * k + 1))`, then the same.
- **Tau Ceti** (coordinator message): examined, nothing vendored, not needed for M07.  The
  scalar Möbius facts (`TauCeti/Analysis/Complex/Conformal/Moebius.lean`:
  `mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one`,
  `differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one`) and the Schwarz–Pick conjugate
  (`TauCeti/Analysis/Complex/Conformal/SchwarzPick/Basic.lean`: `schwarzPickConjugate`) are a
  few lines from M03's identity `norm_sq_add_conj_mul_sub_norm_sq` and are stated for the open
  ball, whereas we need the closed-ball version (`|F| ≤ 1`).  Maximum modulus and Schwarz come
  from Mathlib (`Complex.eqOn_of_isPreconnected_of_isMaxOn_norm`,
  `Complex.norm_dslope_le_div_of_mapsTo_ball`).

## 12. Implementation notes

- (Blueprint author, from rv2.)  Schwarz's lemma in this Mathlib
  (`Complex.norm_dslope_le_div_of_mapsTo_ball`) has a *closed*-ball target, so the Schur step
  only needs `|F| ≤ 1`; the strict maximum modulus `|F| < 1` (for `|F(0)| < 1`) is not needed.

(to be filled by implementers)

## 13. Appendix: tested assembly proofs

The following proofs were compiled (no errors, no warnings besides `sorry`, project linters
`weak.linter.mathlibStandardSet` and `unusedVariables.analyzeTactics` on) in a scratch file
importing the merged tree (`import WeightedL1`, main `914da42`, with the real M04
`WeightedL1/Jets.lean`).  They only use the helpers of this module and of M03/M04, so they can
be pasted as the proofs of the corresponding declarations (replace `example` by the
declaration; the statements are identical).

```lean
-- proof of `SchurClass.hasJet`
example {F : ℂ → ℂ} (hF : SchurClass F) (d : ℕ) : HasJet F d (taylorCoeff F) :=
  AnalyticAt.hasJet_taylorCoeff hF.analyticAt d

-- proof of `coeff_relation_of_eventuallyEq`
example {F G : ℂ → ℂ} {a : ℂ} {d : ℕ} {f g : ℕ → ℂ}
    (hF : HasJet F (d + 1) f) (hG : HasJet G d g)
    (h : ∀ᶠ z in 𝓝 0, F z * (1 + conj a * (z * G z)) = z * G z + a) :
    ∀ k ≤ d + 1,
      PowerSeries.coeff k (PowerSeries.mk f *
          (1 + PowerSeries.C (conj a) * (PowerSeries.X * PowerSeries.mk g))) =
        PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk g + PowerSeries.C a) := by
  have h1 := hG.mul_X
  have h2 : HasJet (fun z => 1 + conj a * (z * G z)) (d + 1) (fun k => PowerSeries.coeff k
      (1 + PowerSeries.C (conj a) * (PowerSeries.X * PowerSeries.mk g))) :=
    ((hasJet_const 1 (d + 1)).add (h1.const_mul (conj a))).congr_coeff fun k _ => by
      simp [PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
  have h3 := hF.mul h2
  simp only [mk_coeff] at h3
  have h4 : HasJet (fun z => z * G z + a) (d + 1)
      (fun k => PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk g + PowerSeries.C a)) :=
    (h1.add (hasJet_const a (d + 1))).congr_coeff fun k _ => by simp [PowerSeries.coeff_C]
  exact HasJet.unique (h3.congr_eventuallyEq h) h4

-- proof of `SchurClass.opNorm_toeplitz_taylorCoeff_of_norm_eq_one`
example {F : ℂ → ℂ} (hF : SchurClass F) (h : ‖F 0‖ = 1) (d : ℕ) :
    opNorm (toeplitz d (taylorCoeff F)) = 1 := by
  rw [opNorm_toeplitz_of_eq_zero (fun k hk1 _ => hF.taylorCoeff_eq_zero_of_norm_eq_one h hk1),
    taylorCoeff_zero, h]

-- proof of `cf_forward_step`
example {d : ℕ}
    (ih : ∀ G : ℂ → ℂ, SchurClass G → opNorm (toeplitz d (taylorCoeff G)) ≤ 1)
    {F : ℂ → ℂ} (hF : SchurClass F) (hF0 : ‖F 0‖ < 1) :
    opNorm (toeplitz (d + 1) (taylorCoeff F)) ≤ 1 := by
  set G₁ := dslope (schurMobius (F 0) F) 0
  have hG₁ := schurClass_dslope_schurMobius hF hF0
  have hQ : opNorm (toeplitz (d + 1) fun k =>
      PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk (taylorCoeff G₁))) ≤ 1 := by
    rw [opNorm_toeplitz_succ_of_eq_zero (e := fun k =>
      PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk (taylorCoeff G₁)))
      (PowerSeries.coeff_zero_X_mul _)]
    simpa only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk] using ih G₁ hG₁
  have hev : ∀ᶠ z in 𝓝 0, F z * (1 + conj (F 0) * (z * G₁ z)) = z * G₁ z + F 0 :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz => hF.mul_one_add_eq hF0 hz
  have hPQ := coeff_relation_of_eventuallyEq (hF.hasJet (d + 1)) (hG₁.hasJet d) hev
  have := opNorm_toeplitz_mobius_le_one (P := PowerSeries.mk (taylorCoeff F)) hF0 hQ hPQ
  simpa only [PowerSeries.coeff_mk] using this

-- proof of `SchurClass.opNorm_toeplitz_taylorCoeff_le_one`
example {F : ℂ → ℂ} (hF : SchurClass F) (d : ℕ) : opNorm (toeplitz d (taylorCoeff F)) ≤ 1 := by
  induction d generalizing F with
  | zero =>
    rw [opNorm_toeplitz_of_eq_zero (fun k h1 h2 => absurd h2 (by omega)), taylorCoeff_zero]
    exact hF.norm_apply_zero_le_one
  | succ d ih =>
    rcases hF.norm_apply_zero_le_one.lt_or_eq with h | h
    · exact cf_forward_step (fun G hG => ih hG) hF h
    · exact (hF.opNorm_toeplitz_taylorCoeff_of_norm_eq_one h _).le

-- proof of `exists_schurClass_const`
example {d : ℕ} {c : ℕ → ℂ} (h : opNorm (toeplitz d c) ≤ 1)
    (hc : ∀ k, 1 ≤ k → k ≤ d → c k = 0) :
    ∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d, taylorCoeff F k = c k := by
  refine ⟨fun _ => c 0, SchurClass.const ((norm_le_opNorm_toeplitz c (Nat.zero_le d)).trans h),
    fun k hk => ?_⟩
  rw [taylorCoeff_const_fun]
  split_ifs with hk0
  · subst hk0; rfl
  · exact (hc k (Nat.one_le_iff_ne_zero.2 hk0) hk).symm

-- proof of `opNorm_toeplitz_schurSeries_le_one`
example {d : ℕ} {c : ℕ → ℂ} (hc0 : ‖c 0‖ < 1)
    (h : opNorm (toeplitz (d + 1) c) ≤ 1) :
    opNorm (toeplitz d fun k => PowerSeries.coeff (k + 1) (schurSeries c)) ≤ 1 := by
  have hE := opNorm_toeplitz_mobius_le_one (d := d + 1) (P := schurSeries c)
    (Q := PowerSeries.mk c) (a := -c 0) (by rwa [norm_neg])
    (by simpa only [PowerSeries.coeff_mk] using h) (fun k _ => by rw [schurSeries_mul hc0])
  have he : (fun k => PowerSeries.coeff k (schurSeries c)) 0 = 0 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_schurSeries]
  rw [opNorm_toeplitz_succ_of_eq_zero he] at hE
  exact hE

-- proof of `taylorCoeff_schurInv`
example {d : ℕ} {c : ℕ → ℂ} (hc0 : ‖c 0‖ < 1) {G : ℂ → ℂ}
    (hG : SchurClass G)
    (hGc : ∀ k ≤ d, taylorCoeff G k = PowerSeries.coeff (k + 1) (schurSeries c)) :
    ∀ k ≤ d + 1, taylorCoeff (schurInv (c 0) G) k = c k := by
  intro k hk
  have hF := schurClass_schurInv hG hc0
  have hev : ∀ᶠ z in 𝓝 0, schurInv (c 0) G z * (1 + conj (c 0) * (z * G z)) = z * G z + c 0 :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz => schurInv_mul_one_add_eq hG hc0 hz
  have hGj := (hG.hasJet d).congr_coeff hGc
  have hrel := coeff_relation_of_eventuallyEq (hF.hasJet (d + 1)) hGj hev
  rw [X_mul_mk_coeff_succ_schurSeries] at hrel
  have hS : PowerSeries.constantCoeff (1 + PowerSeries.C (conj (c 0)) * schurSeries c) ≠ 0 := by
    simp [constantCoeff_schurSeries]
  have := coeff_eq_of_coeff_mul_eq (P := PowerSeries.mk (taylorCoeff (schurInv (c 0) G)))
    (P' := PowerSeries.mk c) hS (fun k hk => by rw [hrel k hk, mk_mul_schurSeries hc0]) k hk
  simpa only [PowerSeries.coeff_mk] using this

-- proof of `cf_backward_step`
example {d : ℕ}
    (ih : ∀ c' : ℕ → ℂ, opNorm (toeplitz d c') ≤ 1 →
      ∃ G : ℂ → ℂ, SchurClass G ∧ ∀ k ≤ d, taylorCoeff G k = c' k)
    {c : ℕ → ℂ} (hc0 : ‖c 0‖ < 1) (h : opNorm (toeplitz (d + 1) c) ≤ 1) :
    ∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d + 1, taylorCoeff F k = c k := by
  obtain ⟨G, hG, hGc⟩ := ih _ (opNorm_toeplitz_schurSeries_le_one hc0 h)
  exact ⟨schurInv (c 0) G, schurClass_schurInv hG hc0, taylorCoeff_schurInv hc0 hG hGc⟩

-- proof of `exists_schurClass_of_opNorm_toeplitz_le_one`
example (d : ℕ) {c : ℕ → ℂ} (h : opNorm (toeplitz d c) ≤ 1) :
    ∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d, taylorCoeff F k = c k := by
  induction d generalizing c with
  | zero => exact exists_schurClass_const h (fun k h1 h2 => absurd h2 (by omega))
  | succ d ih =>
    have h0 := (norm_le_opNorm_toeplitz c (Nat.zero_le _)).trans h
    rcases h0.lt_or_eq with hlt | heq
    · exact cf_backward_step (fun c' hc' => ih hc') hlt h
    · exact exists_schurClass_const h
        (fun k h1 h2 => eq_zero_of_opNorm_toeplitz_le_one h heq h1 h2)

-- proof of `theorem4_2`
example (d : ℕ) (c : ℕ → ℂ) :
    (∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d, taylorCoeff F k = c k) ↔
      opNorm (toeplitz d c) ≤ 1 := by
  constructor
  · rintro ⟨F, hF, hFc⟩
    rw [← opNorm_toeplitz_congr hFc]
    exact hF.opNorm_toeplitz_taylorCoeff_le_one d
  · exact exists_schurClass_of_opNorm_toeplitz_le_one d

-- proof of `proposition4_3`
example {G : ℂ → ℂ} (hG : SchurClass G) {d : ℕ} {c : ℕ → ℂ}
    (hc : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ taylorCoeff G k) :
    ∃ B : ℂ → ℂ, SchurClass B ∧ ∀ k ≤ d, taylorCoeff B k = c k :=
  exists_schurClass_of_opNorm_toeplitz_le_one d
    ((opNorm_toeplitz_le_of_norm_le hc).trans (hG.opNorm_toeplitz_taylorCoeff_le_one d))
```

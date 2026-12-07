# M12 — Rigidity of the interpolation (`WeightedL1/Rigidity.lean`)

Paper: Lemma 3.3 (`lem:interpolation_equality`), p. 15, TeX lines 967–1056; Lemma B.4
(`lem:sign_change_rigidity`), p. 27, lines 1810–1834.  Used by owner F in Lemma 3.5 (lines
1147–1254: `‖T_m(η)‖ = 1` at line 1193, sign changes at line 1245) and Lemma 3.7 (lines
1348–1478: lines 1411, 1466).

Owner: D.  One file, `WeightedL1/Rigidity.lean` (imports `WeightedL1.Herglotz`).

## Depends on

* **M00** `Defs.lean`: `ph`, `fourierCoeffR`, `realTrig`, `SchurClass`, `taylorCoeff`,
  `toeplitz`, `opNorm`.
* **M08** (this owner, `blueprint/M08_Herglotz.md`): `schurClass_tan_herglotz`, `lemma2_6`,
  `taylorCoeff_arctan_eq_of_taylorCoeff_eq`, `weighted_sum_le_of_abs_re_le`, `phaseChoice_mu_eq`,
  `phaseChoice_abs_mu_le`, `phaseChoice_norm_q_le`.
Forms of the merged tree (main 7a45335; M01, M03, M05, M07 are proved), re-checked with `#check`.

* **M01** (owner A): `integral_abs_realTrig_pos (h : ∃ t, realTrig d ξ₀ ξ t ≠ 0) :
  0 < ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t|`; `intervalIntegrable_of_abs_le (hσm : Measurable
  σ) (hσ : ∀ t, |σ t| ≤ C) (a b)`.
* **M03** (owner B): `opNorm_nonneg`, `opNorm_toeplitz_smul (d) (r : ℂ) (c) :
  opNorm (toeplitz d fun k => r * c k) = ‖r‖ * opNorm (toeplitz d c)`.
* **M05** (owner C): `exists_abs_re_arctan_le (hρ : ρ < 1) : ∃ M < π / 4, ∀ z,
  ‖z‖ ≤ ρ → |(Complex.arctan z).re| ≤ M`; `arctan_comp_of_norm_lt (hB : DifferentiableOn ℂ B U)
  (hn : ∀ z ∈ U, ‖B z‖ < 1) : DifferentiableOn ℂ (fun z => 4 / ↑π * arctan (B z)) U ∧ …`;
  `re_four_div_pi_mul (z) : (4 / ↑π * z).re = 4 / π * z.re`.
* **M07** (owner B): `theorem2_2`, `proposition2_3` (pinned); `taylorCoeff_const_mul (r F k) :
  taylorCoeff (fun z => r * F z) k = r * taylorCoeff F k`
  (`WeightedL1/CaratheodoryFejer/Schur.lean`).
* Mathlib (all names verified with `#check`).

**Testing.**  Snippets marked *tested* were compiled with `lake env lean` against the merged tree
(after this fix pass) in a scratch file with the header `module` / `public import WeightedL1` /
`@[expose] public noncomputable section`, the `open` lines of `Rigidity.lean` and
`namespace WL1` (statements restated under scratch names).  Plain `import` scratch files can time
out spuriously (rv5 F13).  Deprecated names to avoid: `if_pos`/`if_neg` (use
`ite_eq_left`/`ite_eq_right`), `push_neg` (use `not_lt`/`not_le`), `Set.mem_setOf_eq` (use
`Set.mem_ofPred_eq`).

## Provides

* `lemma3_3`, `lemmaB_4` (pinned, README §5).
* Helpers that owner F may use: `opNorm_toeplitz_tan_le_one`
  (`‖T_d(η)‖ ≤ 1`, the first step of Lemma 3.3), `exists_bounded_of_opNorm_le` (scaled
  Carathéodory–Fejér), `exists_re_le_of_opNorm_lt_one` (strict Proposition 2.4),
  `ae_of_ae_restrict_Ioc_of_periodic`, `eqOn_Icc_of_ae_restrict_Ioo`,
  `ae_restrict_mul_eq_abs_of_integral_eq`, `eq_zero_of_ae_mul_eq_abs`.

**Note for owner F.**  In `lemma3_3` the constant term of `b` is `fourierCoeffR σ 0 * ph ξ₀` (a
complex number, real because `σ̂(0) ≥ 0`); `phaseChoice_mu_eq h0 ξ₀` rewrites it to the real
`↑((σ̂ 0).re * (ξ₀ / |ξ₀|))`, the form used by `lemma2_6` and Proposition 2.4.  In Lemma 3.7
(`ξ₀ = 0`, `σ̂_n(k) = 0` for even `k`) the hypotheses `h0`, `hk` hold with equality and `ph 0 = 0`.

## 1. Overview

**Lemma 3.3.**  Under the hypotheses of Proposition 2.4 (`0 ≤ σ̂(0) < 1`, `σ̂(k) ≥ 0`), if a
nonzero real trigonometric polynomial `T = ξ₀ + 2 Re ∑_{k=1}^d ξ_k e^{ikt}` attains equality in
Corollary 2.7, then `‖T_d(η)‖ = 1`, `η` the Taylor coefficients of
`b = tan(π/4 · (σ̂(0) ph(ξ₀) + 2 ∑ σ̂(k) ph(ξ_k) z^k))`.  Route = paper:
`‖T_d(η)‖ ≤ 1` (Lemmas 2.5, 2.6, Proposition 2.3, Theorem 2.2); if `< 1`, scaled
Carathéodory–Fejér gives `B_ρ` with `|B_ρ| ≤ ρ < 1` and coefficients `η`; `H = (4/π) arctan B_ρ`
has `|Re H| ≤ M < 1` and the jet `μ, 2q_k`; pairing with `Re H(re^{it})` and `r → 1` give
`‖T‖ ≤ M ‖T‖` (`weighted_sum_le_of_abs_re_le`, the common core with Corollary 2.7), contradiction
with `‖T‖ > 0`.

**Lemma B.4.**  Pinned with `2π`-periodic `T` (continuous) and `g` (measurable, `|g| ≤ 1`) on
`ℝ` and the conclusion `T g = |T|` a.e. on all of `ℝ` (D: the paper works on `𝕋`).  Proof: the
nonnegative function `|T| − T g` has integral `0` on `[0, 2π]`, hence vanishes a.e. on
`(0, 2π]`; periodicity transports this to `ℝ` (fundamental domain `(0, 2π]` of `2πℤ`).  At a jump
of `g` from `±1` to `∓1`, `T = ±|T|` a.e. on each side; continuity gives `T(t₀) = |T(t₀)| =
−T(t₀)`.

## 2. Detailed proofs

Notation: `T t := realTrig d ξ₀ ξ t`, `‖T‖ := (2π)⁻¹ ∫₀^{2π} |T|`, `a₀ := (σ̂ 0).re`,
`μ := a₀ * (ξ₀ / |ξ₀|)`, `q k := fourierCoeffR σ k * ph (ξ k)`,
`b := fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))`.
ComplexOrder conventions as in M08 doc §2.

### 2.1 (removed)

`‖T‖_{L¹} > 0` for a nonzero real trigonometric polynomial is M01's `integral_abs_realTrig_pos`
(the first scaffold had a duplicate).

### 2.2 `opNorm_toeplitz_tan_le_one`

`h0 := le_trans (Complex.zero_le_real.2 (abs_nonneg μ)) hμ`;
`hG := schurClass_tan_herglotz hσm hσ h0 h1`;
`hc : ∀ k ≤ d, (‖taylorCoeff b k‖ : ℂ) ≤ taylorCoeff G k := fun k hk => (lemma2_6 hσm hσ hμ hq k
hk).2`; `obtain ⟨B, hB, hBk⟩ := proposition2_3 hG hc`; `exact (theorem2_2 d _).1 ⟨B, hB, hBk⟩`.

### 2.3 `exists_bounded_of_opNorm_le`

`0 < ρ`, `opNorm (toeplitz d c) ≤ ρ` ⇒ `∃ B` analytic on `𝔻`, `|B| ≤ ρ`, `taylorCoeff B k = c k`
(`k ≤ d`): scale `c` by `ρ⁻¹` (M03 `opNorm_toeplitz_smul`), apply `theorem2_2`, multiply the
Schur function by `ρ` (M07 `taylorCoeff_const_mul`; rv5 G1, rv7 finding 5).  *Tested* proof:
```lean
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have : opNorm (toeplitz d fun k => (↑ρ)⁻¹ * c k) ≤ 1 := by
    rw [opNorm_toeplitz_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    rw [inv_mul_le_iff₀ hρ, mul_one]; exact hc
  obtain ⟨F, hF, hFk⟩ := (theorem2_2 d _).2 this
  refine ⟨fun z => ↑ρ * F z, hF.1.const_mul _, fun z hz => ?_, fun k hk => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (hF.2 z hz)
  · rw [taylorCoeff_const_mul, hFk k hk, mul_inv_cancel_left₀ hρ']
```

### 2.4 `exists_re_le_of_opNorm_lt_one`

`|μ| < 1`, `‖T_d(η)‖ < 1` ⇒ `∃ H` analytic on `𝔻`, `∃ M < 1`, `|Re H| ≤ M`, jet `μ, 2q_k`.
`N := ‖T_d(η)‖ ≥ 0` (M03 `opNorm_nonneg`), `ρ := (N + 1)/2 ∈ (0, 1)`, `N ≤ ρ`;
`exists_bounded_of_opNorm_le` gives `B` with `|B| ≤ ρ` and the coefficients `η`; M05
`exists_abs_re_arctan_le` gives `M < π/4` with `|Re arctan w| ≤ M` for `‖w‖ ≤ ρ`;
`H := (4/π) arctan ∘ B` (M05 `arctan_comp_of_norm_lt`, `re_four_div_pi_mul`), bound
`4/π · M < 1`; jet by `taylorCoeff_arctan_eq_of_taylorCoeff_eq`.  **Do not** put
`(arctan_comp_of_norm_lt hBd hB1).1` inside one anonymous-constructor `refine`: that hits the
heartbeat limit (rv7 finding 6); supply it by a separate `exact`.  *Tested* proof:
```lean
  set N := opNorm (toeplitz d (taylorCoeff
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))))) with hN
  have hN0 : 0 ≤ N := opNorm_nonneg _
  have hNρ : N ≤ (N + 1) / 2 := by linarith
  obtain ⟨B, hBd, hBρ, hBk⟩ := exists_bounded_of_opNorm_le (by linarith : (0:ℝ) < (N + 1) / 2) hNρ
  have hρ1 : (N + 1) / 2 < 1 := by linarith
  have hB1 : ∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ < 1 := fun z hz => (hBρ z hz).trans_lt hρ1
  obtain ⟨M, hM, hMb⟩ := exists_abs_re_arctan_le hρ1
  have hj := taylorCoeff_arctan_eq_of_taylorCoeff_eq hμ q
    (hBd.analyticAt (Metric.ball_mem_nhds 0 one_pos)) hBk
  refine ⟨fun z => 4 / ↑π * Complex.arctan (B z), ?_, ?_, hj⟩
  · exact (arctan_comp_of_norm_lt hBd hB1).1
  · refine ⟨4 / π * M, ?_, fun z hz => ?_⟩
    · have := Real.pi_pos
      calc 4 / π * M < 4 / π * (π / 4) := by gcongr
        _ = 1 := by field_simp
    · rw [re_four_div_pi_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 / π)]
      gcongr
      exact hMb _ (hBρ z hz)
```

### 2.5 `lemma3_3` (pinned)

1. `rw [phaseChoice_mu_eq h0 ξ₀]`: the constant term `fourierCoeffR σ 0 * ph ↑ξ₀` becomes
   `↑μ`, `μ := (σ̂ 0).re * (ξ₀ / |ξ₀|)` (`rw` works under the binder: the term does not involve
   `z`).  The goal is now `opNorm (toeplitz d (taylorCoeff b)) = 1` with
   `q k = σ̂ k * ph (ξ k)` (inferred).
2. `hμ := phaseChoice_abs_mu_le h0 ξ₀`, `hq k := phaseChoice_norm_q_le (hk k hk') (ξ k)`,
   `hμ1 : |μ| < 1` from `hμ` and `h1` (`Complex.le_def`, `Complex.lt_def`, `Complex.ofReal_re`).
3. `≤ 1` from `opNorm_toeplitz_tan_le_one`; if `< 1`, `exists_re_le_of_opNorm_lt_one` gives `H`,
   `M < 1`; `weighted_sum_le_of_abs_re_le ξ₀ ξ hHd hMb hH0 hHk` (no `hk` since the fix pass, rv5
   F2) gives `S ≤ M ‖T‖`; `heq : ‖T‖ = S`; `‖T‖ > 0` (M01 `integral_abs_realTrig_pos hT`);
   `nlinarith` closes (rv5 G3).
*Tested* proof (all `sorry`-free except the sorried M08/M12 dependencies):
```lean
  rw [phaseChoice_mu_eq h0 ξ₀]
  have hμ := phaseChoice_abs_mu_le h0 ξ₀
  have hq : ∀ k ∈ Finset.Icc 1 d, (‖fourierCoeffR σ k * ph (ξ k)‖ : ℂ) ≤ fourierCoeffR σ k :=
    fun k hk' => phaseChoice_norm_q_le (hk k hk') (ξ k)
  have hμ1 : |(fourierCoeffR σ 0).re * (ξ₀ / |ξ₀|)| < 1 := by
    have a := (Complex.le_def.1 hμ).1
    have b := (Complex.lt_def.1 h1).1
    simp only [Complex.ofReal_re, Complex.one_re] at a b
    linarith
  refine le_antisymm (opNorm_toeplitz_tan_le_one hσm hσ h1 hμ hq) (not_lt.1 fun hlt => ?_)
  obtain ⟨H, hHd, ⟨M, hM1, hMb⟩, hH0, hHk⟩ := exists_re_le_of_opNorm_lt_one hμ1 _ hlt
  have hw := weighted_sum_le_of_abs_re_le ξ₀ ξ hHd hMb hH0 hHk
  rw [← heq] at hw
  have hpos : 0 < (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| :=
    mul_pos (by positivity) (integral_abs_realTrig_pos hT)
  nlinarith
```

### 2.6 `ae_of_ae_restrict_Ioc_of_periodic`

`P : ℝ → Prop`, `Function.Periodic P c` (i.e. `P (x + c) = P x`), `c > 0`, `P` a.e. on
`(0, c]` ⇒ `P` a.e. on `ℝ`.  Uses the fundamental domain `(0, c]` of `c ℤ`
(`isAddFundamentalDomain_Ioc`) and `MeasureTheory.IsAddFundamentalDomain.measure_zero_of_invariant
(h : IsAddFundamentalDomain G s μ) (t : Set α) (ht : ∀ g : G, g +ᵥ t = t) (hts : μ (t ∩ s) = 0) :
μ t = 0` (the instances `VAddInvariantMeasure`, `MeasurableConstVAdd`, `Countable` for
`AddSubgroup.zmultiples c` acting on `ℝ` are found automatically).  **Tested proof** (compiles
against the pinned Mathlib, both in a `module` file and in a plain `import Mathlib` file):

```lean
  have hfd := isAddFundamentalDomain_Ioc hc 0 (volume : Measure ℝ)
  rw [zero_add] at hfd
  rw [ae_iff]
  refine hfd.measure_zero_of_invariant _ ?_ ?_
  · rintro ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [Set.mem_ofPred_eq, AddSubgroup.vadd_def, vadd_eq_add]
    have : (↑(-(⟨n • c, hg⟩ : AddSubgroup.zmultiples c)) : ℝ) + x = x - n • c := by
      push_cast; ring
    rw [this, hP.sub_zsmul_eq n]
  · rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at h
    exact h
```

(`Set.mem_ofPred_eq` is the current name of the deprecated `Set.mem_setOf_eq`.)

### 2.7 `eqOn_Icc_of_ae_restrict_Ioo`

`Measure.eqOn_open_of_ae_eq (h : f =ᵐ[μ.restrict U] g) (hU : IsOpen U) (hf : ContinuousOn f U)
(hg : ContinuousOn g U) : EqOn f g U` with `U := Ioo a b` (`h` is literally
`f =ᵐ[volume.restrict (Ioo a b)] g`), `isOpen_Ioo`.  Then `Icc a b = closure (Ioo a b)`
(`closure_Ioo hab.ne`) `⊆ {t | f t = g t}` (`closure_minimal`, closed by `isClosed_eq hf hg`).

### 2.8 `ae_restrict_mul_eq_abs_of_integral_eq`

`φ t := |T t| − T t * g t ≥ 0` everywhere: `T t * g t ≤ |T t * g t| = |T t| |g t| ≤ |T t|`
(`le_abs_self`, `abs_mul`, `mul_le_of_le_one_right (abs_nonneg _) (hg1 t)`).  Integrability:
`|T|` continuous; `T * g` from `(intervalIntegrable_of_abs_le hg hg1 0 (2 * π)).continuousOn_mul
hT.continuousOn` (M01 and Mathlib `IntervalIntegrable.continuousOn_mul`, which gives exactly
`fun t => T t * g t`).
`∫₀^{2π} φ = ∫|T| − ∫ T g = 0` (`intervalIntegral.integral_sub`, `hTg`, `sub_self`).
`(intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by positivity) (ae_of_all _ hφ)
hφi).1 this : φ =ᵐ[volume.restrict (Ioc 0 (2π))] 0`; `filter_upwards [this] with t ht`;
`linarith [ht]` (after `Pi.zero_apply`).

### 2.9 `eq_zero_of_ae_mul_eq_abs`

Restrict the global a.e. equality: `ae_restrict_of_ae hTg` on `Ioo (t₀ − δ) t₀` and
`Ioo t₀ (t₀ + δ)`.  Case 1 (`g = 1` left, `g = −1` right):
* left: `filter_upwards [ae_restrict_of_ae hTg, hl] with t h1 h2` and `rw [h2, mul_one] at h1`
  gives `T t = |T t|` a.e. on `Ioo (t₀ − δ) t₀`; `eqOn_Icc_of_ae_restrict_Ioo hT
  (continuous_abs.comp hT) (by linarith) this t₀ ⟨by linarith, le_rfl⟩ : T t₀ = |T t₀|`;
* right: likewise `T t * (−1) = |T t|`, i.e. `−T t = |T t|` (`mul_neg_one`), and with
  `hT.neg` at `t₀ ∈ Icc t₀ (t₀ + δ)`: `(-T) t₀ = |T t₀|`, then `rw [Pi.neg_apply] at this`
  (needed before `linarith`, rv5 G2; *tested*):
  `have := eqOn_Icc_of_ae_restrict_Ioo hT.neg (continuous_abs.comp hT) hab h t₀ ht;
  rwa [Pi.neg_apply] at this`;
* `linarith`.
Case 2 is symmetric (left gives `−T t₀ = |T t₀|`, right `T t₀ = |T t₀|`).  (~30 lines.)

### 2.10 `lemmaB_4` (pinned)

`hP : Function.Periodic (fun t => T t * g t = |T t|) (2 * π) := fun t => by simp only [hTp t,
hgp t]` (both sides are propositions; `rw [hTp t, hgp t]`).
`have h1 := ae_of_ae_restrict_Ioc_of_periodic Real.two_pi_pos hP
(ae_restrict_mul_eq_abs_of_integral_eq hT hg hg1 hTg)`;
`exact ⟨h1, fun t₀ δ hδ hjump => eq_zero_of_ae_mul_eq_abs hT h1 hδ hjump⟩`.

## 3. Lean statements (verbatim from the scaffold)

Generated from the final Lean files by `scripts/sync_blueprint_statements.py`; proofs are elided (`:= …`).

### `WeightedL1/Rigidity.lean`

```lean
/-- First step of Lemma 3.3 (lines 996–997): `‖T_d(η)‖ ≤ 1` for the Taylor coefficients `η`
of `b = tan(π/4 · (μ + 2 ∑_{k=1}^d q_k z^k))` (Lemmas 2.5, 2.6, Proposition 2.3, Theorem 2.2). -/
theorem opNorm_toeplitz_tan_le_one {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {d : ℕ} {μ : ℝ} {q : ℕ → ℂ}
    (hμ : ((|μ| : ℝ) : ℂ) ≤ fourierCoeffR σ 0)
    (hq : ∀ k ∈ Finset.Icc 1 d, (‖q k‖ : ℂ) ≤ fourierCoeffR σ k) :
    opNorm (toeplitz d (taylorCoeff
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))))) ≤ 1 := …

/-- Scaled Carathéodory–Fejér (lines 1003–1014): if `‖T_d(c)‖ ≤ ρ`, there is `B` analytic on `𝔻`
with `|B| ≤ ρ` and Taylor coefficients `c_0, …, c_d` (`B = ρ F`, `F ∈ 𝒮` with coefficients `c/ρ`;
`B = 0` if `ρ = 0`). -/
theorem exists_bounded_of_opNorm_le {d : ℕ} {c : ℕ → ℂ} {ρ : ℝ}
    (hc : opNorm (toeplitz d c) ≤ ρ) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ ≤ ρ) ∧
      ∀ k ≤ d, taylorCoeff B k = c k := …

/-- The strict version of Proposition 2.4 (lines 999–1028): if `‖T_d(η)‖ < 1`, there is `H`
analytic on `𝔻` with `|Re H| ≤ M < 1` and Taylor coefficients `μ, 2q_1, …, 2q_d`. -/
theorem exists_re_le_of_opNorm_lt_one {μ : ℝ} (hμ : |μ| < 1) (q : ℕ → ℂ) {d : ℕ}
    (hlt : opNorm (toeplitz d (taylorCoeff
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))))) < 1) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
      (∃ M < 1, ∀ z ∈ ball (0 : ℂ) 1, |(H z).re| ≤ M) ∧
      taylorCoeff H 0 = μ ∧ ∀ k ∈ Finset.Icc 1 d, taylorCoeff H k = 2 * q k := …

/-- **Lemma 3.3** (p. 15): if `T = ξ₀ + 2 Re ∑_{k=1}^d ξ_k e^{ikt}` is nonzero and attains
equality in Corollary 2.7, then `‖T_d(η)‖ = 1`, where `η_k` are the Taylor coefficients of
`b(z) = tan((π/4)(μ + 2 ∑_{k=1}^d q_k z^k))`, `μ = σ̂(0) ph(ξ₀)`, `q_k = σ̂(k) ph(ξ_k)`. -/
theorem lemma3_3 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ) (ξ : ℕ → ℂ)
    (hT : ∃ t, realTrig d ξ₀ ξ t ≠ 0)
    (heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| =
      (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖) :
    opNorm (toeplitz d (taylorCoeff (fun z => Complex.tan (↑π / 4 *
      (fourierCoeffR σ 0 * ph ξ₀ +
        2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * ph (ξ k) * z ^ k))))) = 1 := …

/-- A property that is `c`-periodic and holds a.e. on `(0, c]` holds a.e. on `ℝ`. -/
theorem ae_of_ae_restrict_Ioc_of_periodic {P : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (hP : Function.Periodic P c) (h : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 c)), P t) :
    ∀ᵐ t, P t := …

/-- Two continuous functions that agree a.e. on `(a, b)` agree on `[a, b]`. -/
theorem eqOn_Icc_of_ae_restrict_Ioo {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a < b) (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), f t = g t) :
    ∀ t ∈ Set.Icc a b, f t = g t := …

/-- First half of Lemma B.4 on `(0, 2π]`: `∫ T g = ∫ |T|` and `|g| ≤ 1` force `T g = |T|` a.e. -/
theorem ae_restrict_mul_eq_abs_of_integral_eq {T g : ℝ → ℝ} (hT : Continuous T)
    (hg : Measurable g) (hg1 : ∀ t, |g t| ≤ 1)
    (hTg : ∫ t in (0 : ℝ)..2 * π, T t * g t = ∫ t in (0 : ℝ)..2 * π, |T t|) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (2 * π))), T t * g t = |T t| := …

/-- Second half of Lemma B.4: if `T g = |T|` a.e. and `g` jumps between `±1` at `t₀`, then
`T(t₀) = 0`. -/
theorem eq_zero_of_ae_mul_eq_abs {T g : ℝ → ℝ} (hT : Continuous T)
    (hTg : ∀ᵐ t, T t * g t = |T t|) {t₀ δ : ℝ} (hδ : 0 < δ)
    (hjump : ((∀ᵐ t ∂(volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = 1) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = -1)) ∨
      ((∀ᵐ t ∂(volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = -1) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = 1))) :
    T t₀ = 0 := …

/-- **Lemma B.4** (p. 27): let `T` be continuous, `g` measurable, both real and `2π`-periodic,
`|g| ≤ 1`, with `(2π)⁻¹ ∫₀^{2π} T g = ‖T‖_{L¹}`.  Then `T g = |T|` a.e., and `T(t₀) = 0` at
every point `t₀` where `g` jumps from `1` to `-1` or from `-1` to `1`. -/
theorem lemmaB_4 {T g : ℝ → ℝ} (hT : Continuous T) (hTp : Function.Periodic T (2 * π))
    (hg : Measurable g) (hgp : Function.Periodic g (2 * π)) (hg1 : ∀ t, |g t| ≤ 1)
    (hTg : ∫ t in (0 : ℝ)..2 * π, T t * g t = ∫ t in (0 : ℝ)..2 * π, |T t|) :
    (∀ᵐ t, T t * g t = |T t|) ∧
      ∀ t₀ δ : ℝ, 0 < δ →
        ((∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = 1) ∧
            (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = -1) ∨
          (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = -1) ∧
            (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = 1)) →
        T t₀ = 0 := …
```

## 4. NOTEBOOK candidates

* **N12-1 (G)** Line 1020.  *Printed (November 30, line 1042):* "Since `|B_ρ(z)| ≤ ρ < 1`,
  there exists a constant `M_ρ < 1` such that `|Re H(z)| ≤ M_ρ`."  *Correct:* true but not
  argued.  Explicitly,
  `Re arctan w = ½ arg((1 + iw)/(1 − iw)) = ½ arctan(2 Re w / (1 − |w|²))` for `|w| < 1`, and
  `2s/(1 − s²)` increases in `s`, so `|Re arctan w| ≤ ½ arctan(2ρ/(1 − ρ²)) = arctan ρ` for
  `|w| ≤ ρ`; thus `M_ρ = (4/π) arctan ρ < 1`.  (Formalization: M05 `exists_abs_re_arctan_le`,
  any proof.)  (Gap of the November 30 version, closed in the December 7 version, which adds at
  line 1020 that `w ↦ |Re (4/π) arctan w|` is continuous and `< 1` on the compact disc
  `|w| ≤ ρ`.)
* **N12-2 (T)** Line 1001.  "Choose `ρ` with `‖T_d(η)‖ < ρ < 1`" (November 30 wording): the
  scaling by `1/ρ` needs `ρ > 0`, automatic since `‖T_d(η)‖ ≥ 0` (formalization:
  `ρ = (‖T_d(η)‖ + 1)/2`).  (Fixed in the December 7 version, line 999: "Choose `ρ > 0`".)
* **N12-3 (G)** Lines 1025–1026: same gap as N08-8 (`arctan ∘ tan = id` only near `πμ/4`;
  `arctan` analytic at `B_ρ(0) = b(0)`).  (Gap of the November 30 version, closed in the
  December 7 version: line 1026 adds "as in the proof of Proposition 2.4, `(4/π) arctan b = h`
  near `0`, and `arctan` is analytic at `B_ρ(0) = b(0)`".)
* **N12-4 (S)** Line 1035: "Repeating the Fourier orthogonality argument in the proof of
  Corollary 2.7" — formalized once for both (`weighted_sum_le_of_abs_re_le` with a bound `M` on
  `|Re H|`).
* **N12-5 (D)** Lines 1810–1828 (Lemma B.4).  *Printed:* `T` continuous on `𝕋`, `g ∈ L^∞(𝕋)`,
  conclusion a.e. on `𝕋`.  *Formalization:* `T`, `g` are `2π`-periodic functions on `ℝ`, the
  integrals are over `[0, 2π]` (unnormalized, both sides), and `T g = |T|` holds a.e. on `ℝ`;
  it is first obtained on `(0, 2π]` and transported by periodicity (`(0, 2π]` is a fundamental
  domain of `2πℤ`, Mathlib `isAddFundamentalDomain_Ioc`).  The jump hypotheses are a.e. on the
  one-sided intervals, as printed.
* **N12-6 (G, minor)** Line 1961 of the November 30 version (the December 7 version omits the
  proof of Lemma B.4: "That is immediate", line 1833): "By continuity of `T`, we can pass from
  almost everywhere to every `t`" uses that a nonempty open set has positive Lebesgue measure (Mathlib
  `Measure.eqOn_open_of_ae_eq`).
* Checked, no issue: line 1051 (`T ≠ 0 ⇒ ‖T‖_{L¹} > 0` uses continuity of `T`;
  M01 `integral_abs_realTrig_pos`).

## 5. Requests

All dependencies are proved on main (7a45335) with the forms of "Depends on"; nothing is requested
from other owners.  No statement of `Rigidity.lean` changed in the fix pass; the M08 statement
change of `weighted_sum_le_of_abs_re_le` (hypothesis `hk` removed, rv5 F2) only affects the call
in §2.5.  **M13 (owner F)**: `lemma3_3`, `lemmaB_4` as pinned; the helpers of "Provides" are
available.

## Changes after the quality pass

The final quality pass (`QUALITY_PASS.md`) changed some helpers of this module; the proof sections above describe the original plan, the "Lean statements" section the final code.

- `opNorm_toeplitz_tan_le_one` no longer assumes `σ̂(0) < 1`; `exists_bounded_of_opNorm_le` no longer assumes `0 < ρ`.

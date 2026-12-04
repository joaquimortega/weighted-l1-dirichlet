# M12 — Rigidity of the interpolation (`WeightedL1/Rigidity.lean`)

Paper: Lemma 7.3 (`lem:interpolation_equality`), p. 15, TeX lines 989–1078; Lemma B.5
(`lem:sign_change_rigidity`), p. 28, lines 1916–1966.  Used by owner F in Lemma 7.5 (lines
1160–1266: `‖T_m(η)‖ = 1` at line 1206, sign changes at line 1257) and Lemma 7.7 (lines
1360–1489: lines 1423, 1477).

Owner: D.  One file, `WeightedL1/Rigidity.lean` (imports `WeightedL1.Herglotz`).

## Depends on

* **M00** `Defs.lean`: `ph`, `fourierCoeffR`, `realTrig`, `SchurClass`, `taylorCoeff`,
  `toeplitz`, `opNorm`.
* **M08** (this owner, `blueprint/M08_Herglotz.md`): `schurClass_tan_herglotz`, `lemma4_6`,
  `taylorCoeff_arctan_eq_of_taylorCoeff_eq`, `differentiableOn_arctan_comp`,
  `weighted_sum_le_of_abs_re_le`, `phaseChoice_mu_eq`, `phaseChoice_abs_mu_le`,
  `phaseChoice_norm_q_le`, `intervalIntegrable_mul_of_abs_le_one`.
* **M01** (owner A): `continuous_realTrig`, `periodic_realTrig` if exported (requested in M08
  Requests; inline fallback: M08 doc §3.0).
* **M03** (owner B): `opNorm_nonneg`, `opNorm_toeplitz_smul (d) (r : ℂ) (c) :
  opNorm (toeplitz d fun k => r * c k) = ‖r‖ * opNorm (toeplitz d c)` (B's current draft; fallback
  below).
* **M05** (owner C): `exists_abs_re_arctan_le (hρ : ρ < 1) : ∃ M < π / 4, ∀ z, ‖z‖ ≤ ρ →
  |(Complex.arctan z).re| ≤ M`.
* **M07** (owner B): `theorem4_2`, `proposition4_3` (pinned).
* Mathlib (all names verified with `#check`).

## Provides

* `lemma7_3`, `lemmaB_5` (pinned, README §5).
* Helpers that owner F may use: `integral_abs_pos_of_periodic`, `opNorm_toeplitz_tan_le_one`
  (`‖T_d(η)‖ ≤ 1`, the first step of Lemma 7.3), `exists_bounded_of_opNorm_le` (scaled
  Carathéodory–Fejér), `exists_re_le_of_opNorm_lt_one` (strict Proposition 4.4),
  `ae_of_ae_restrict_Ioc_of_periodic`, `eqOn_Icc_of_ae_restrict_Ioo`,
  `ae_restrict_mul_eq_abs_of_integral_eq`, `eq_zero_of_ae_mul_eq_abs`.

**Note for owner F.**  In `lemma7_3` the constant term of `b` is `fourierCoeffR σ 0 * ph ξ₀` (a
complex number, real because `σ̂(0) ≥ 0`); `phaseChoice_mu_eq h0 ξ₀` rewrites it to the real
`↑((σ̂ 0).re * (ξ₀ / |ξ₀|))`, the form used by `lemma4_6` and Proposition 4.4.  In Lemma 7.7
(`ξ₀ = 0`, `σ̂_n(k) = 0` for even `k`) the hypotheses `h0`, `hk` hold with equality and `ph 0 = 0`.

## 1. Overview

**Lemma 7.3.**  Under the hypotheses of Proposition 4.4 (`0 ≤ σ̂(0) < 1`, `σ̂(k) ≥ 0`), if a
nonzero real trigonometric polynomial `T = ξ₀ + 2 Re ∑_{k=1}^d ξ_k e^{ikt}` attains equality in
Corollary 4.7, then `‖T_d(η)‖ = 1`, `η` the Taylor coefficients of
`b = tan(π/4 · (σ̂(0) ph(ξ₀) + 2 ∑ σ̂(k) ph(ξ_k) z^k))`.  Route = paper:
`‖T_d(η)‖ ≤ 1` (Lemmas 4.5, 4.6, Proposition 4.3, Theorem 4.2); if `< 1`, scaled
Carathéodory–Fejér gives `B_ρ` with `|B_ρ| ≤ ρ < 1` and coefficients `η`; `H = (4/π) arctan B_ρ`
has `|Re H| ≤ M < 1` and the jet `μ, 2q_k`; pairing with `Re H(re^{it})` and `r → 1` give
`‖T‖ ≤ M ‖T‖` (`weighted_sum_le_of_abs_re_le`, the common core with Corollary 4.7), contradiction
with `‖T‖ > 0`.

**Lemma B.5.**  Pinned with `2π`-periodic `T` (continuous) and `g` (measurable, `|g| ≤ 1`) on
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

### 2.1 `integral_abs_pos_of_periodic`

`T` continuous, `2π`-periodic, `T t₀ ≠ 0` ⇒ `0 < ∫₀^{2π} |T|`.
1. `|T|` is `2π`-periodic (`hTp.comp (fun x => |x|)` / `Function.Periodic.comp`), so with
   `a := t₀ − π`: `∫₀^{2π} |T| = ∫_a^{a + 2π} |T|` (`Function.Periodic.intervalIntegral_add_eq
   (hf : Periodic f T) (t s : ℝ) : ∫ x in t..t + T, f x = ∫ x in s..s + T, f x` with `t := 0`,
   `s := a`, and `zero_add`).
2. `intervalIntegral.integral_pos_iff_support_of_nonneg_ae' (hf : 0 ≤ᵐ[μ.restrict (Ι a b)] f)
   (hfi : IntervalIntegrable f μ a b) : 0 < ∫ x in a..b, f x ∂μ ↔ a < b ∧ 0 < μ (support f ∩
   Ioc a b)`; `hf := ae_of_all _ fun t => abs_nonneg _`, `hfi := (continuous_abs.comp hT).
   intervalIntegrable _ _`; `a < a + 2π` (`Real.two_pi_pos`).
3. `U := {t | T t ≠ 0} ∩ Ioo a (a + 2π)` is open (`(isOpen_ne_fun hT continuous_const).inter
   isOpen_Ioo`), contains `t₀` (`t₀ − π < t₀ < t₀ + π`, `Real.pi_pos`), so
   `0 < volume U` (`IsOpen.measure_pos volume hU ⟨t₀, _⟩`); `U ⊆ support |T| ∩ Ioc a (a + 2π)`
   (`abs_ne_zero`/`abs_pos`, `Ioo_subset_Ioc_self`), `measure_mono`.
(~25 lines.)

### 2.2 `opNorm_toeplitz_tan_le_one`

`h0 := le_trans (Complex.zero_le_real.2 (abs_nonneg μ)) hμ`;
`hG := schurClass_tan_herglotz hσm hσ h0 h1`;
`hc : ∀ k ≤ d, (‖taylorCoeff b k‖ : ℂ) ≤ taylorCoeff G k := fun k hk => (lemma4_6 hσm hσ hμ hq k
hk).2`; `obtain ⟨B, hB, hBk⟩ := proposition4_3 hG hc`; `exact (theorem4_2 d _).1 ⟨B, hB, hBk⟩`.

### 2.3 `exists_bounded_of_opNorm_le`

`0 < ρ`, `opNorm (toeplitz d c) ≤ ρ` ⇒ `∃ B` analytic on `𝔻`, `|B| ≤ ρ`, `taylorCoeff B k = c k`
(`k ≤ d`).
1. `c' k := (↑ρ)⁻¹ * c k`.  `opNorm (toeplitz d c') = ‖(↑ρ)⁻¹‖ * opNorm (toeplitz d c)` (M03
   `opNorm_toeplitz_smul`) `= ρ⁻¹ * opNorm (…) ≤ ρ⁻¹ * ρ = 1` (`norm_inv`, `Complex.norm_real`,
   `abs_of_pos`, `inv_mul_cancel₀`, `mul_le_mul_of_nonneg_left`).  Fallback if M03's form differs:
   `toeplitz d (fun k => r * c k) = r • toeplitz d c` (`Matrix.ext`, unfold `toeplitz`, `split_ifs`,
   `smul_eq_mul`, `mul_zero`) and `opNorm (r • A) = ‖r‖ * opNorm A` (unfold `opNorm`, `map_smul`
   for `Matrix.toEuclideanCLM`, `norm_smul`).
2. `obtain ⟨F, hF, hFk⟩ := (theorem4_2 d c').2 this`.
3. `B := fun z => ↑ρ * F z`: `hF.1.const_mul _`; `‖B z‖ = ρ ‖F z‖ ≤ ρ` (`norm_mul`,
   `Complex.norm_real`, `abs_of_pos`, `hF.2 z hz`, `mul_le_of_le_one_right`);
   `taylorCoeff B k = ↑ρ * taylorCoeff F k` (unfold `taylorCoeff`, `iteratedDeriv_const_mul_field`,
   `mul_div_assoc`) `= ↑ρ * ((↑ρ)⁻¹ * c k) = c k` (`mul_inv_cancel_left₀`,
   `Complex.ofReal_ne_zero.2 hρ.ne'`).

### 2.4 `exists_re_le_of_opNorm_lt_one`

`|μ| < 1`, `‖T_d(η)‖ < 1` ⇒ `∃ H` analytic on `𝔻`, `∃ M < 1`, `|Re H| ≤ M`, jet `μ, 2q_k`.
1. `N := opNorm (toeplitz d η) ≥ 0` (M03 `opNorm_nonneg`, or `norm_nonneg _` after unfolding
   `opNorm`); `ρ := (N + 1) / 2`: `0 < ρ`, `N ≤ ρ`, `ρ < 1` (`linarith`).
2. `obtain ⟨B, hBd, hBρ, hBk⟩ := exists_bounded_of_opNorm_le hρ0 hNρ`;
   `hB1 : ∀ z ∈ ball 0 1, ‖B z‖ < 1 := fun z hz => (hBρ z hz).trans_lt hρ1`.
3. `obtain ⟨M, hM, hMb⟩ := exists_abs_re_arctan_le hρ1` (M05).
4. `refine ⟨fun z => 4 / ↑π * Complex.arctan (B z), differentiableOn_arctan_comp hBd hB1,
   ⟨4 / π * M, ?_, fun z hz => ?_⟩, taylorCoeff_arctan_eq_of_taylorCoeff_eq hμ q
   (hBd.analyticAt (Metric.ball_mem_nhds 0 one_pos)) hBk⟩` (the last term gives both jet
   conjuncts: use `.1`, `.2`).  `4/π · M < 4/π · π/4 = 1` (`mul_lt_mul_of_pos_left`,
   `div_mul_cancel₀`); `|Re H z| = 4/π |Re arctan (B z)| ≤ 4/π · M` (`(4 / ↑π : ℂ) =
   ((4 / π : ℝ) : ℂ)` by `push_cast`, `Complex.re_ofReal_mul`, `abs_mul`, `abs_of_pos`,
   `hMb _ (hBρ z hz)`).

### 2.5 `lemma7_3` (pinned)

1. `hμc : fourierCoeffR σ 0 * ph ↑ξ₀ = ↑μ := phaseChoice_mu_eq h0 ξ₀`; `rw [hμc]` (the term does
   not involve the bound variable `z`, so `rw` works under the binder; else `simp only [hμc]`).
   The goal is now `opNorm (toeplitz d (taylorCoeff b)) = 1` with `q k = σ̂ k * ph (ξ k)`
   (`fourierCoeffR σ ↑k * ph (ξ k) * z ^ k` is `q k * z ^ k` after beta reduction; `show` if
   needed).
2. `hμ : ↑|μ| ≤ σ̂ 0 := phaseChoice_abs_mu_le h0 ξ₀`;
   `hq := fun k hk' => phaseChoice_norm_q_le (hk k hk') (ξ k)`;
   `hμ1 : |μ| < 1` (`|μ| ≤ a₀` from `hμ` by `Complex.le_def`, `a₀ < 1` from `h1` by
   `Complex.lt_def`).
3. `refine le_antisymm (opNorm_toeplitz_tan_le_one hσm hσ h1 hμ hq) (not_lt.1 fun hlt => ?_)`.
4. `obtain ⟨H, hHd, ⟨M, hM1, hMb⟩, hH0, hHk⟩ := exists_re_le_of_opNorm_lt_one hμ1 q hlt`.
5. `hw := weighted_sum_le_of_abs_re_le hk ξ₀ ξ hHd hMb hH0 hHk :
   S ≤ M * ‖T‖` where `S` is the right side of `heq` (`hH0 : taylorCoeff H 0 = ↑μ` matches,
   `hHk` gives `2 * q k`).  With `heq : ‖T‖ = S`: `‖T‖ ≤ M ‖T‖`.
6. `0 < ‖T‖`: `mul_pos (by positivity) (integral_abs_pos_of_periodic hTc hTp hT)` with
   `hTc : Continuous (realTrig d ξ₀ ξ)`, `hTp : Function.Periodic (realTrig d ξ₀ ξ) (2 * π)`
   (M01 or inline, M08 doc §3.0).
7. `1 ≤ M` (`le_of_mul_le_mul_right` after `one_mul`), contradicting `hM1`: `linarith`/`nlinarith`.
(~40 lines.)

### 2.6 `ae_of_ae_restrict_Ioc_of_periodic`

`P : ℝ → Prop`, `Function.Periodic P c` (i.e. `P (x + c) = P x`), `c > 0`, `P` a.e. on
`(0, c]` ⇒ `P` a.e. on `ℝ`.  (Route validated in a scratch file.)
1. `hfd := isAddFundamentalDomain_Ioc hc 0 volume : IsAddFundamentalDomain
   (AddSubgroup.zmultiples c) (Ioc 0 (0 + c)) volume`; `rw [zero_add] at hfd`.
2. `rw [ae_iff]`; `refine hfd.measure_zero_of_invariant _ ?_ ?_`
   (`MeasureTheory.IsAddFundamentalDomain.measure_zero_of_invariant (h : IsAddFundamentalDomain G s
   μ) (t : Set α) (ht : ∀ g : G, g +ᵥ t = t) (hts : μ (t ∩ s) = 0) : μ t = 0`; the instances
   `VAddInvariantMeasure`, `MeasurableConstVAdd`, `Countable` for `zmultiples c` are found
   automatically).
3. Invariance: `rintro ⟨g, hg⟩`; `obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg`;
   `ext x`; `Set.mem_vadd_set_iff_neg_vadd_mem` (`x ∈ a +ᵥ A ↔ -a +ᵥ x ∈ A`); the action is
   `vadd_eq_add` on the coercion: `-(n • c) + x = x - n • c` (`neg_add_eq_sub`), and
   `hP.sub_zsmul_eq n : P (x - n • c) = P x` (`Function.Periodic.sub_zsmul_eq`); `simp` closes.
4. Null intersection: `rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at h; exact h`.

### 2.7 `eqOn_Icc_of_ae_restrict_Ioo`

`Measure.eqOn_open_of_ae_eq (h : f =ᵐ[μ.restrict U] g) (hU : IsOpen U) (hf : ContinuousOn f U)
(hg : ContinuousOn g U) : EqOn f g U` with `U := Ioo a b` (`h` is literally
`f =ᵐ[volume.restrict (Ioo a b)] g`), `isOpen_Ioo`.  Then `Icc a b = closure (Ioo a b)`
(`closure_Ioo hab.ne`) `⊆ {t | f t = g t}` (`closure_minimal`, closed by `isClosed_eq hf hg`).

### 2.8 `ae_restrict_mul_eq_abs_of_integral_eq`

`φ t := |T t| − T t * g t ≥ 0` everywhere: `T t * g t ≤ |T t * g t| = |T t| |g t| ≤ |T t|`
(`le_abs_self`, `abs_mul`, `mul_le_of_le_one_right (abs_nonneg _) (hg1 t)`).  Integrability:
`|T|` continuous; `T * g` from `intervalIntegrable_mul_of_abs_le_one hg hg1 hT.continuousOn`
(gives `fun t => g t * T t`; `mul_comm` via `IntervalIntegrable.congr` or `simpa only [mul_comm]`).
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
  `hT.neg` at `t₀ ∈ Icc t₀ (t₀ + δ)`: `−T t₀ = |T t₀|`;
* `linarith`.
Case 2 is symmetric (left gives `−T t₀ = |T t₀|`, right `T t₀ = |T t₀|`).  (~30 lines.)

### 2.10 `lemmaB_5` (pinned)

`hP : Function.Periodic (fun t => T t * g t = |T t|) (2 * π) := fun t => by simp only [hTp t,
hgp t]` (both sides are propositions; `rw [hTp t, hgp t]`).
`have h1 := ae_of_ae_restrict_Ioc_of_periodic Real.two_pi_pos hP
(ae_restrict_mul_eq_abs_of_integral_eq hT hg hg1 hTg)`;
`exact ⟨h1, fun t₀ δ hδ hjump => eq_zero_of_ae_mul_eq_abs hT h1 hδ hjump⟩`.

## 3. Lean statements (verbatim from the scaffold)

Generated from `WeightedL1/Rigidity.lean` (everything between `namespace WL1` and `end WL1`).

```lean
/-! ### Lemma 7.3 -/

/-- A continuous `2π`-periodic function that is not identically zero has
`∫₀^{2π} |T| > 0`. -/
theorem integral_abs_pos_of_periodic {T : ℝ → ℝ} (hT : Continuous T)
    (hTp : Function.Periodic T (2 * π)) (h : ∃ t, T t ≠ 0) :
    0 < ∫ t in (0 : ℝ)..2 * π, |T t| := by
  sorry

/-- First step of Lemma 7.3 (lines 1018–1019): `‖T_d(η)‖ ≤ 1` for the Taylor coefficients `η`
of `b = tan(π/4 · (μ + 2 ∑_{k=1}^d q_k z^k))` (Lemmas 4.5, 4.6, Proposition 4.3, Theorem 4.2). -/
theorem opNorm_toeplitz_tan_le_one {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {d : ℕ} (h1 : fourierCoeffR σ 0 < 1) {μ : ℝ} {q : ℕ → ℂ}
    (hμ : ((|μ| : ℝ) : ℂ) ≤ fourierCoeffR σ 0)
    (hq : ∀ k ∈ Finset.Icc 1 d, (‖q k‖ : ℂ) ≤ fourierCoeffR σ k) :
    opNorm (toeplitz d (taylorCoeff
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))))) ≤ 1 := by
  sorry

/-- Scaled Carathéodory–Fejér (lines 1025–1036): if `‖T_d(c)‖ ≤ ρ`, `ρ > 0`, there is `B`
analytic on `𝔻` with `|B| ≤ ρ` and Taylor coefficients `c_0, …, c_d` (`B = ρ F`, `F ∈ 𝒮` with
coefficients `c/ρ`). -/
theorem exists_bounded_of_opNorm_le {d : ℕ} {c : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : opNorm (toeplitz d c) ≤ ρ) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ ≤ ρ) ∧
      ∀ k ≤ d, taylorCoeff B k = c k := by
  sorry

/-- The strict version of Proposition 4.4 (lines 1021–1050): if `‖T_d(η)‖ < 1`, there is `H`
analytic on `𝔻` with `|Re H| ≤ M < 1` and Taylor coefficients `μ, 2q_1, …, 2q_d`. -/
theorem exists_re_le_of_opNorm_lt_one {μ : ℝ} (hμ : |μ| < 1) (q : ℕ → ℂ) {d : ℕ}
    (hlt : opNorm (toeplitz d (taylorCoeff
      (fun z => Complex.tan (↑π / 4 * (↑μ + 2 * ∑ k ∈ Finset.Icc 1 d, q k * z ^ k))))) < 1) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
      (∃ M < 1, ∀ z ∈ ball (0 : ℂ) 1, |(H z).re| ≤ M) ∧
      taylorCoeff H 0 = μ ∧ ∀ k ∈ Finset.Icc 1 d, taylorCoeff H k = 2 * q k := by
  sorry

/-- **Lemma 7.3** (p. 15): if `T = ξ₀ + 2 Re ∑_{k=1}^d ξ_k e^{ikt}` is nonzero and attains
equality in Corollary 4.7, then `‖T_d(η)‖ = 1`, where `η_k` are the Taylor coefficients of
`b(z) = tan((π/4)(μ + 2 ∑_{k=1}^d q_k z^k))`, `μ = σ̂(0) ph(ξ₀)`, `q_k = σ̂(k) ph(ξ_k)`. -/
theorem lemma7_3 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ) (ξ : ℕ → ℂ)
    (hT : ∃ t, realTrig d ξ₀ ξ t ≠ 0)
    (heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| =
      (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖) :
    opNorm (toeplitz d (taylorCoeff (fun z => Complex.tan (↑π / 4 *
      (fourierCoeffR σ 0 * ph ξ₀ +
        2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * ph (ξ k) * z ^ k))))) = 1 := by sorry

/-! ### Lemma B.5 -/

/-- A property that is `c`-periodic and holds a.e. on `(0, c]` holds a.e. on `ℝ`. -/
theorem ae_of_ae_restrict_Ioc_of_periodic {P : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (hP : Function.Periodic P c) (h : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 c)), P t) :
    ∀ᵐ t, P t := by
  sorry

/-- Two continuous functions that agree a.e. on `(a, b)` agree on `[a, b]`. -/
theorem eqOn_Icc_of_ae_restrict_Ioo {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a < b) (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), f t = g t) :
    ∀ t ∈ Set.Icc a b, f t = g t := by
  sorry

/-- First half of Lemma B.5 on `(0, 2π]`: `∫ T g = ∫ |T|` and `|g| ≤ 1` force `T g = |T|` a.e. -/
theorem ae_restrict_mul_eq_abs_of_integral_eq {T g : ℝ → ℝ} (hT : Continuous T)
    (hg : Measurable g) (hg1 : ∀ t, |g t| ≤ 1)
    (hTg : ∫ t in (0 : ℝ)..2 * π, T t * g t = ∫ t in (0 : ℝ)..2 * π, |T t|) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (2 * π))), T t * g t = |T t| := by
  sorry

/-- Second half of Lemma B.5: if `T g = |T|` a.e. and `g` jumps between `±1` at `t₀`, then
`T(t₀) = 0`. -/
theorem eq_zero_of_ae_mul_eq_abs {T g : ℝ → ℝ} (hT : Continuous T)
    (hTg : ∀ᵐ t, T t * g t = |T t|) {t₀ δ : ℝ} (hδ : 0 < δ)
    (hjump : ((∀ᵐ t ∂(volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = 1) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = -1)) ∨
      ((∀ᵐ t ∂(volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = -1) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = 1))) :
    T t₀ = 0 := by
  sorry

/-- **Lemma B.5** (p. 28): let `T` be continuous, `g` measurable, both real and `2π`-periodic,
`|g| ≤ 1`, with `(2π)⁻¹ ∫₀^{2π} T g = ‖T‖_{L¹}`.  Then `T g = |T|` a.e., and `T(t₀) = 0` at
every point `t₀` where `g` jumps from `1` to `-1` or from `-1` to `1`. -/
theorem lemmaB_5 {T g : ℝ → ℝ} (hT : Continuous T) (hTp : Function.Periodic T (2 * π))
    (hg : Measurable g) (hgp : Function.Periodic g (2 * π)) (hg1 : ∀ t, |g t| ≤ 1)
    (hTg : ∫ t in (0 : ℝ)..2 * π, T t * g t = ∫ t in (0 : ℝ)..2 * π, |T t|) :
    (∀ᵐ t, T t * g t = |T t|) ∧
      ∀ t₀ δ : ℝ, 0 < δ →
        ((∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = 1) ∧
            (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = -1) ∨
          (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = -1) ∧
            (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = 1)) →
        T t₀ = 0 := by sorry
```

## 4. NOTEBOOK candidates

* **N12-1 (G)** Line 1042.  *Printed:* "Since `|B_ρ(z)| ≤ ρ < 1`, there exists a constant
  `M_ρ < 1` such that `|Re H(z)| ≤ M_ρ`."  *Correct:* true but not argued.  Explicitly,
  `Re arctan w = ½ arg((1 + iw)/(1 − iw)) = ½ arctan(2 Re w / (1 − |w|²))` for `|w| < 1`, and
  `2s/(1 − s²)` increases in `s`, so `|Re arctan w| ≤ ½ arctan(2ρ/(1 − ρ²)) = arctan ρ` for
  `|w| ≤ ρ`; thus `M_ρ = (4/π) arctan ρ < 1`.  (Formalization: M05 `exists_abs_re_arctan_le`,
  any proof.)
* **N12-2 (T)** Line 1023.  "Choose `ρ` with `‖T_d(η)‖ < ρ < 1`": the scaling by `1/ρ` needs
  `ρ > 0`, automatic since `‖T_d(η)‖ ≥ 0` (formalization: `ρ = (‖T_d(η)‖ + 1)/2`).
* **N12-3 (G)** Lines 1047–1048: same gap as N08-8 (`arctan ∘ tan = id` only near `πμ/4`;
  `arctan` analytic at `B_ρ(0) = b(0)`).
* **N12-4 (S)** Line 1057: "Repeating the Fourier orthogonality argument in the proof of
  Corollary 4.7" — formalized once for both (`weighted_sum_le_of_abs_re_le` with a bound `M` on
  `|Re H|`).
* **N12-5 (D)** Lines 1916–1934 (Lemma B.5).  *Printed:* `T` continuous on `𝕋`, `g ∈ L^∞(𝕋)`,
  conclusion a.e. on `𝕋`.  *Formalization:* `T`, `g` are `2π`-periodic functions on `ℝ`, the
  integrals are over `[0, 2π]` (unnormalized, both sides), and `T g = |T|` holds a.e. on `ℝ`;
  it is first obtained on `(0, 2π]` and transported by periodicity (`(0, 2π]` is a fundamental
  domain of `2πℤ`, Mathlib `isAddFundamentalDomain_Ioc`).  The jump hypotheses are a.e. on the
  one-sided intervals, as printed.
* **N12-6 (G, minor)** Line 1961: "By continuity of `T`, we can pass from almost everywhere to
  every `t`" uses that a nonempty open set has positive Lebesgue measure (Mathlib
  `Measure.eqOn_open_of_ae_eq`).
* Checked, no issue: line 1073 (`T ≠ 0 ⇒ ‖T‖_{L¹} > 0` uses continuity of `T`;
  `integral_abs_pos_of_periodic`).

## 5. Requests

* **M01 (owner A)**: `continuous_realTrig`, `periodic_realTrig` (see M08 doc, Requests 3).
* **M03 (owner B)**: `opNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ opNorm A` and
  `opNorm_toeplitz_smul (d : ℕ) (r : ℂ) (c : ℕ → ℂ) : opNorm (toeplitz d fun k => r * c k) =
  ‖r‖ * opNorm (toeplitz d c)` with these exact forms (they are in B's current draft).
* **M05 (owner C)**: `exists_abs_re_arctan_le (hρ : ρ < 1) : ∃ M < π / 4, ∀ z, ‖z‖ ≤ ρ →
  |(Complex.arctan z).re| ≤ M` (README §5 form; `M = arctan ρ` works, N12-1).
* **M13 (owner F)**: the helpers of §"Provides" are available; `lemma7_3` expects the constant term
  `fourierCoeffR σ 0 * ph ξ₀` exactly as pinned.

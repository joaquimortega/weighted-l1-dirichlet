# M13 — The equality cases (`WeightedL1/Equality.lean` and `WeightedL1/Equality/*.lean`)

Blueprint owner: F.  Paper §7.2 "Characterizing equality", pp. 14–23: Lemma 7.5 (pp. 17–19,
TeX lines 1160–1266), Lemma 7.7 (pp. 20–22, TeX lines 1360–1489), proof of Corollary 1.2
(pp. 22–23, TeX lines 1491–1616).  Statements of Corollary 1.2: TeX lines 107–115 (p. 2).

**Files.**  `Equality.lean` only imports the parts:
* `Equality/Common.lean` — §§1–7 below (tools shared by the even and odd cases);
* `Equality/Even.lean` — §8, Lemma 7.5 (`lemma7_5`, pinned);
* `Equality/Odd.lean` — §9, Lemma 7.7 (`lemma7_7`, pinned);
* `Equality/Corollary.lean` — §10, Corollary 1.2 (`corollary1_2_eq_iff`, `corollary1_2_unique`,
  pinned).

**Depends on** (exact forms needed: see §12 "Requests").
* M00: `ph`, `l1Norm`, `beta`, `conjRecip`, `dirichlet`, `fourierCoeffR`, `realTrig`,
  `SchurClass`, `taylorCoeff`, `toeplitz`, `opNorm`, `IsRefPoly`.
* M01 (A): `integral_realTrig_mul`, `fourierCoeffR_shift`, `norm_fourierCoeffR_le`,
  `coeff_conjRecip`, `l1Norm_C_mul`, `l1Norm_neg`, `l1Norm_pos`, `l1Norm_comp_rotate`; requested
  extras: `ph` API (`norm_ph_le_one`, `ph_zero`, `ph_ofReal_of_pos`, `mul_conj_ph`),
  `continuous_realTrig`, `periodic_realTrig`, `im_fourierCoeffR_zero`.
* M02 (A, pinned): none directly (through M11's `beta_dirichlet_symm`).
* M03/M07 (B): `toeplitz` domination `opNorm_toeplitz_le_of_norm_le`; pinned `lemmaB_3`,
  `lemma7_6`, `theorem4_2`.
* M04/M05/M06 (C): pinned `lemmaB_2`, `lemma7_4`; `taylorCoeff_zero`, jets of polynomials
  (`hasJet_polynomial`, `AnalyticAt.hasJet_taylorCoeff`, `HasJet.unique`), analyticity of
  `Complex.tan` at real points of `(-π/2, π/2)`.
* M08 (D): `lemma4_5` (Schur property of `G`, analyticity and Taylor coefficients of `H_*`),
  `lemma4_6`, `lemma4_6_pos`; M12 (D, pinned): `lemma7_3`, `lemmaB_5`.
* M09 (E): `sigmaEven`/`sigmaOdd` measurability, bounds, periodicity, antiperiodicity of
  `sigmaOdd`, Fourier coefficients `fourierCoeffR_sigmaEven`, `fourierCoeffR_sigmaOdd`, centred
  polynomials `realTrig_centeredEven`, `realTrig_centeredOdd`; pinned `proposition5_1`.
* M10 (E): `Qθ` (definition), `conjRecip_Qθ`, `natDegree_Qθ_le`, `coeff_Qθ`,
  `continuous_l1Norm_Qθ`; pinned `lemma6_1`, `lemmaB_4`.
* M11 (F): `isRefPoly_dirichlet`, `lemma7_1`, `lemma7_1_pos`, `re_beta_dirichlet_pos`,
  `ofReal_re_beta_dirichlet`, `l1Norm_dirichlet_eq_sum`, `sum_beta_dirichlet_mul_le`,
  `beta_dirichlet_symm`, `sigmaEven_dirichlet_jump`, `sigmaOdd_dirichlet_jump`, `coeff_dirichlet_comp`,
  `natDegree_dirichlet_comp_le`, `eval_dirichlet`, `eval_dirichlet_zero`, `eval_dirichlet_one`,
  `dirichlet_eval_exp_two_pi`, `injective_exp_two_pi_mul_div`.

Every use of another owner's lemma whose exact form is fixed by that owner is isolated in one
bridge declaration of this module (marked **bridge**), so that a change of form affects one proof.

**Provides** (README §5): **`lemma7_5`**, **`lemma7_7`**, **`corollary1_2_eq_iff`**,
**`corollary1_2_unique`** (pinned).  Nothing else is used by other modules.

## 0. Overview and route

**Notation.**  `α_k = taylorCoeff (tanHerglotz σ) k` (Taylor coefficients of
`G = tan(π H_*/4)`), `η_k = taylorCoeff (tanTrigPhase σ d ξ₀ ξ) k` (Taylor coefficients of
`b = tan(π h/4)`, `h = σ̂(0) ph(ξ₀) + 2 ∑_{k=1}^d σ̂(k) ph(ξ_k) z^k`), `T = realTrig d ξ₀ ξ`.

**Even case (Lemma 7.5, `n = 2m`, `m ≥ 1`).**  `σ = sigmaEven m (dirichlet (2m))`, `ξ₀ = Re a_m`,
`ξ_k = a_{m+k}`, `d = m`.  (1) Equality transfers to `‖T‖_{L¹} = σ̂(0)|ξ₀| + 2∑σ̂(k)|ξ_k|`.
(2) Lemma 7.3 gives `‖T_m(η)‖ = 1`; `G ∈ 𝒮` and Theorem 4.2 give `‖T_m(α)‖ ≤ 1`; Lemma 4.6 gives
`|η_k| ≤ α_k`; `α_k > 0` (Lemma 4.6 positivity, since `σ̂(k) = β_{m+k}(D_{2m}) > 0`); domination
and Lemma B.3 give `|η_k| = α_k`, `k ≤ m`.  (3) `k = 0` gives `a_m ≠ 0`; replacing `p` by `-p`
we may assume `a_m > 0` (formalized as `lemma7_5_of_pos` applied to `p` or `-p`).  (4) Truncation
(Lemma B.2): the `α_k`, `k ≤ m`, are the coefficients of `tan(x + ∑ v_i z^i)`; `b = tan(x + ∑ u_i
z^i)`; Lemma 7.4 gives `ph(a_{m+k}) = e^{ikθ}`.  (5) With `g(t) = σ(t+θ)`, `∫ T g = ∫ |T|`
(Fourier computation); Lemma B.5 at the sign changes `2πj/(2m+1)` of `σ` gives
`T(2πj/(2m+1) - θ) = 0`, `1 ≤ j ≤ 2m`, hence `p` vanishes at the zeros of `D_{2m}(e^{iθ} z)`.
(6) `p = c D_{2m}(e^{iθ} z)`.

**Odd case (Lemma 7.7, `n = 2m+1`).**  `σ = sigmaOdd n (dirichlet n)`, `ξ₀ = 0`,
`ξ_k = a_{m+1+⌊k/2⌋}` for odd `k`, `0` for even `k` (so `ξ_{2ℓ+1} = a_{m+1+ℓ} = a_{(n+k)/2}`),
`d = n`.  Same steps; the even coefficients of `α` and `η` vanish because `G` and `b` are odd
functions (`σ(t+π) = -σ(t)` makes `H_*` odd); Lemma 7.6 reduces to `T_m(α_1, α_3, …)`; Lemma 7.4
with `x = 0`; sign changes of `σ` at `πj/(n+1)`, `1 ≤ j ≤ n` (only those in `(0, π)`).

**Corollary 1.2.**  As in the paper with simplifications: `|a_j| = 1` first; then
`∫₀^{2π} E = 0` is computed exactly (equality case of Lemma B.4 for every `j` since
`|a_j| = |a_{n-j}| = 1`); `E = 0` on `(0, 2π]` by continuity; `j = 0` for the vanishing
coefficient; evaluation at `z = 0` instead of comparing coefficients.

**Divergences from the paper** (NOTEBOOK D/S items in §11): WLOG `a_m > 0` via an auxiliary
lemma; oddness of `G` from a direct substitution in the Herglotz integral; `T ≠ 0` justified;
`α_k > 0` justified (Lemma 4.6 positivity, owner D); final step `p = c D_n(e^{iθ}·)` by counting
`n + 1` common points of `p` and `c D_n(e^{iθ}·)` (`e^{-iθ}` and the `n` zeros).

Casts used throughout: `((r : ℝ) : ℂ)` for real numbers inside `exp`, `fourierCoeffR σ k` with
`k : ℕ` coerced to `ℤ`; real-valuedness of Fourier coefficients is recorded through
`0 ≤ fourierCoeffR σ k` (`ComplexOrder`: `0 ≤ z ↔ 0 ≤ z.re ∧ 0 = z.im`, `Complex.nonneg_iff`) or
`(fourierCoeffR σ k).im = 0`; from `0 < z` one gets `z = ↑z.re` (`Complex.pos_iff`,
`Complex.ext`).

**Mathlib version notes** (pinned Mathlib): `if_pos`/`if_neg` are deprecated — use
`ite_eq_left h`/`ite_eq_right h`, `simp [h]` or `split_ifs`; `Fin.lt_iff_val_lt_val` is
deprecated (`Fin.lt_def`, `Fin.le_def`); `continuous_finsetSum`; `Even.zero` (there is no
`even_zero`); `MeasureTheory.ae_of_all`.  Every Mathlib name cited below was checked with
`#check`.  `λ` is a keyword: name the unimodular factor `lam`.

**Compose check.**  The assembly proofs of `norm_eq_of_opNorm_toeplitz`,
`norm_eq_of_opNorm_toeplitz_odd`, `alpha_eta_of_equality` (items 1–2), `even_norm_eta_eq_alpha`,
the `lemma7_4` calls of `even_phase` and `odd_phase`, `even_roots`/`odd_roots` (jump step),
`odd_norm_eta_eq_alpha`, `lemma7_5_of_pos`, `lemma7_5`, `lemma7_7`,
`eq_const_mul_dirichlet_of_conjRecip`, `integral_defect_eq_zero`, `defect_eq_zero`,
`corollary1_2_forward_of_pos` (skeleton), `corollary1_2_eq_iff` and `corollary1_2_unique` were
compiled against the scaffold (with the pinned statements of other owners as `sorry` stubs and
arithmetic side goals as `sorry`).  The verified Lean of the key steps is reproduced in §13.

---

## 1. `Common.lean`: the functions `G` and `b`

* `tanHerglotz σ z = Complex.tan (↑π / 4 * herglotz σ z)`.
* `tanTrigPhase σ d ξ₀ ξ z = Complex.tan (↑π / 4 * (fourierCoeffR σ 0 * ph ξ₀ + 2 * ∑ k ∈ Icc 1 d,
  fourierCoeffR σ k * ph (ξ k) * z ^ k))`: the body is the function in the statement of
  `lemma7_3`, verbatim, so `lemma7_3 …` has type `opNorm (toeplitz d (taylorCoeff
  (tanTrigPhase σ d ξ₀ ξ))) = 1` up to `δ/η`-conversion (`exact` works; else
  `simpa only [tanTrigPhase] using`).

## 2. `Common.lean`: odd functions

### 2.1 `taylorCoeff_eq_zero_of_odd` (`f(-z) = -f(z)`, `k` even ⇒ `taylorCoeff f k = 0`)
Let `D = iteratedDeriv k f 0`; it suffices `D = 0` (`taylorCoeff`, `zero_div`).
`iteratedDeriv_comp_neg k f 0 : iteratedDeriv k (fun x => f (-x)) 0 = (-1) ^ k • iteratedDeriv k f (-0)`
(no hypotheses).  The left side: `(fun x => f (-x)) = fun x => -f x` (`funext hf`) and
`iteratedDeriv_fun_neg` give `-D`.  The right side: `neg_zero`, `Even.neg_one_pow hk`,
`one_smul` give `D`.  `-D = D ⇒ D = 0` (`neg_eq_iff_add_eq_zero`/`linear_combination`, or
`CharZero`: `two_ne_zero`).

### 2.2 `herglotz_neg` (`σ(t+π) = -σ(t)` ⇒ `H_*(-z) = -H_*(z)`, all `z`)
Let `F w t = (σ t : ℂ) * ((exp (t I) + w) / (exp (t I) - w))` (the integrand of `herglotz σ w`).
1. `σ` is `2π`-periodic: `σ(t + 2π) = σ((t + π) + π) = -σ(t + π) = σ t` (`hanti` twice,
   `ring_nf` on the argument).
2. `F z` is `2π`-periodic: `exp (((t + 2π : ℝ) : ℂ) I) = exp (t I)` (`push_cast`, `add_mul`,
   `Complex.exp_add`, `Complex.exp_two_pi_mul_I`, `mul_one`) and step 1.
3. `∫₀^{2π} F z = ∫_π^{π+2π} F z` (`Function.Periodic.intervalIntegral_add_eq h2 0 π`, after
   `zero_add`) `= ∫₀^{2π} F z (t + π) dt` (`intervalIntegral.integral_comp_add_right`, gives
   `∫_{0+π}^{2π+π}`; `add_comm`, `zero_add`).  No integrability is needed for either lemma.
4. Pointwise `F z (t + π) = -F (-z) t`: `σ(t+π) = -σ t`, `exp (((t+π) : ℂ) I) = -exp (t I)`
   (`Complex.exp_add`, `Complex.exp_pi_mul_I`), and
   `(-e + z)/(-e - z) = (e + (-z))/(e - (-z))` (`neg_div_neg_eq` after `-e + z = -(e - z)`,
   `-e - z = -(e + z)`; `ring_nf`).
5. `intervalIntegral.integral_neg`.  Hence `herglotz σ z = -herglotz σ (-z)`, i.e. the claim
   (`neg_eq_iff_eq_neg`).

### 2.3 `tanHerglotz_neg`
Unfold; `herglotz_neg`, `mul_neg`, `Complex.tan_neg`.

### 2.4 `tanTrigPhase_neg` (`σ̂(0) ph(ξ₀) = 0`, `σ̂(k) ph(ξ_k) = 0` for even `k`)
Unfold.  Inner sum at `-z`: termwise `q_k (-z)^k = -(q_k z^k)` for `k ∈ Icc 1 d`
(`Finset.sum_congr`): even `k`: `q_k = 0` by `hev`, both sides `0`; odd `k`
(`Nat.not_even_iff_odd`): `Odd.neg_pow`.  So the sum is `-S` (`Finset.sum_neg_distrib`); with
`h0`, `↑π/4 (0 + 2(-S)) = -(↑π/4 (0 + 2 S))` (`ring`), then `Complex.tan_neg`.

## 3. `Common.lean`: Toeplitz rigidity

### 3.1 `norm_eq_of_opNorm_toeplitz`
`A = toeplitz d α`, `B = toeplitz d η`.  Entries: `toeplitz d c i j = if (j : ℕ) ≤ i then
c (i - j) else 0` (`toeplitz`, `Matrix.of_apply`); `j ≤ i` in `Fin` is `(j : ℕ) ≤ i`
(`Fin.le_def`); `(i : ℕ) ≤ d` (`Fin.is_le`).
1. `opNorm B ≤ opNorm A` by B's domination lemma `opNorm_toeplitz_le_of_norm_le` with
   `∀ k ≤ d, (‖η k‖ : ℂ) ≤ α k` (`hle`) (**bridge**, see Requests for the form).
2. `1 = opNorm B ≤ opNorm A ≤ 1`, so `opNorm A = opNorm B` (`le_antisymm`, `hη`, `hα`).
3. `lemmaB_3` (pinned) with `hA i j hji : 0 < A i j` (`Fin.le_def`, `ite_true`,
   `hpos (i - j) (by omega)`), `hAu`, `hBu` (`i < j ⇒ ¬ (j : ℕ) ≤ i`, `simp [toeplitz, not_le.mpr hij]`),
   `hBA i j hji` (`hle`), `hnorm` from 2.
4. Evaluate at `i = ⟨k, by omega⟩`, `j = 0`: `(‖η (k - 0)‖ : ℂ) = α (k - 0)`, `Nat.sub_zero`.

### 3.2 `norm_eq_of_opNorm_toeplitz_odd`
`lemma7_6 hη0 : opNorm (toeplitz (2m+1) η) = opNorm (toeplitz m fun k => η (2k+1))`, same for
`α` with `hα0`.  Rewrite `hη`, `hα`, then `norm_eq_of_opNorm_toeplitz` with `d = m`,
`α' k = α (2k+1)`, `η' k = η (2k+1)`, `hpos`, `hle`, at `j ≤ m`.

## 4. `Common.lean`: bridges to §4 and Lemma 7.3

### 4.1 `alpha_eta_of_equality` (**bridge** to D and B)
1. `opNorm (toeplitz d η) = 1`: `lemma7_3 hσm hσ h0 h1 hk ξ₀ ξ hT heq` (pinned; same function).
2. `opNorm (toeplitz d α) ≤ 1`: `(theorem4_2 d α).mp ⟨tanHerglotz σ, hG, fun k _ => rfl⟩`
   (pinned), `hG : SchurClass (tanHerglotz σ)` from D's Lemma 4.5 (4) with `hσm hσ h0 h1`.
3. `∀ k ≤ d, (‖η_k‖ : ℂ) ≤ α_k`: D's `lemma4_6` with `μ = σ̂(0) ph(ξ₀)`, `q_k = σ̂(k) ph(ξ_k)`:
   `‖μ‖ ≤ σ̂(0)` and `‖q_k‖ ≤ σ̂(k)`: `norm_mul`, `‖σ̂(k)‖ = (σ̂(k)).re` (`0 ≤ σ̂(k)`), A's
   `norm_ph_le_one`, `mul_le_of_le_one_right`.  The `b` of `lemma4_6` is `tanTrigPhase σ d ξ₀ ξ`
   (same expression, `q k * z ^ k = σ̂(k) * ph (ξ k) * z ^ k` by left associativity).  If
   `lemma4_6` takes a real `μ` (as `proposition4_4` does), use `μ = (σ̂(0)).re * (ph ξ₀).re` and
   `↑μ = σ̂(0) * ph ↑ξ₀` (`σ̂(0)` real; `ph ↑ξ₀ = ↑(Real.sign ξ₀)` is real).

### 4.2 `taylorCoeff_tanHerglotz_pos` (**bridge** to D)
D's `lemma4_6_pos` with the same hypotheses (`σ̂(k) > 0 ⇒ α_k > 0`, `k ≤ d`; for `k = 0` the
hypothesis `σ̂(0) > 0`).  Mathematical content (paper gap, NOTEBOOK N13-2): in the nonnegative
expansion `α_k = ∑_r t_r(πσ̂(0)/4) [z^k] (π/4 (H_* - σ̂(0)))^r` the `r = 1` term is
`t_1 · (π/2) σ̂(k)` with `t_1 = 1 + tan²(πσ̂(0)/4) ≥ 1`, and the other terms are `≥ 0`.

### 4.3 Truncation: `taylorCoeff_const_add_sum_pow` (private), `analyticAt_tan_ofReal` (private),
### `taylorCoeff_mul_herglotz` (**bridge** to D), `taylorCoeff_tanHerglotz_eq` (**bridge** to C)
* `taylorCoeff_const_add_sum_pow` (`k ≤ N`): the function `F₂ z = x + ∑_{i ∈ Icc 1 N} c_i z^i` has
  the exact jet `e` with `e 0 = x`, `e i = c i` (`1 ≤ i ≤ N`): `F₂ z - ∑_{k ≤ N} e_k z^k = 0`
  identically (`Finset.sum_range_succ'` to split off `k = 0`; `Finset.range_eq_Ico`,
  `Finset.sum_Ico_eq_sum_range` and `Finset.Ico_add_one_right_eq_Icc` to reindex `Icc 1 N`), so
  `HasJet F₂ N e` (`Asymptotics.isBigO_zero` after `simp`), and `HasJet.unique` with C's
  `AnalyticAt.hasJet_taylorCoeff` (`F₂` is entire: `Differentiable.analyticAt`, `fun_prop`) gives
  `taylorCoeff F₂ k = e k`.  (If C provides the Taylor coefficients of polynomial functions,
  use that instead.)  Alternative without jets: `F₂ = fun z => P.eval z` for
  `P = C x + ∑ C (c i) * X ^ i`, and `iteratedDeriv` of `Polynomial.eval` via
  `Polynomial.iterate_derivative` lemmas; the jet route is shorter.
* `analyticAt_tan_ofReal` (`|x| < π/2`): `Complex.cos ↑x = ↑(Real.cos x) ≠ 0`
  (`Complex.ofReal_cos`, `Real.cos_pos_of_mem_Ioo`), `Complex.tan z = sin z / cos z` (definition,
  `Complex.tan_eq_sin_div_cos`), `(Complex.analyticOnNhd_sin _ (Set.mem_univ _)).div
  (Complex.analyticOnNhd_cos _ (Set.mem_univ _)) hcos` (`AnalyticAt.div`), or C's lemma.
* `taylorCoeff_mul_herglotz`: `taylorCoeff (fun z => ↑π/4 * herglotz σ z) k =
  ↑π/4 * taylorCoeff (herglotz σ) k` (`taylorCoeff`, `iteratedDeriv_const_mul_field`,
  `mul_div_assoc`) and D's Taylor coefficients of `H_*` (Lemma 4.5:
  `σ̂(0)` for `k = 0`, `2σ̂(k)` for `k ≥ 1`); `↑π/4 * (2 * σ̂ k) = ↑π/2 * σ̂ k` (`ring`).
* `taylorCoeff_tanHerglotz_eq`: `F₁ z = ↑π/4 * herglotz σ z`, `F₂ z = ↑x + ∑_{i ∈ Icc 1 N}
  ↑(π/2 · (σ̂ i).re) * z^i`; `tanHerglotz σ = Complex.tan ∘ F₁` and the right-hand function is
  `Complex.tan ∘ F₂` (definitional; `show`).  `lemmaB_2` (pinned) with `ψ = Complex.tan`, `d = N`:
  - `h₁ : AnalyticAt ℂ F₁ 0`: D's analyticity of `herglotz σ` on `ball 0 1` (Lemma 4.5 (1);
    `DifferentiableOn.analyticAt` with `Metric.ball_mem_nhds 0 one_pos`), then
    `analyticAt_const.mul`;
  - `h₂ : AnalyticAt ℂ F₂ 0`: `Differentiable.analyticAt` (`fun_prop`) or
    `AnalyticOnNhd.eval_polynomial`;
  - `h k hk`: `taylorCoeff_mul_herglotz` and `taylorCoeff_const_add_sum_pow`; for `k = 0`,
    `↑π/4 * σ̂(0) = ↑x` by `hx` and `σ̂(0) = ↑(σ̂(0)).re` (A's `im_fourierCoeffR_zero`, or
    `intervalIntegral.integral_ofReal` on the definition); for `k ≥ 1`,
    `↑π/2 * σ̂(k) = ↑(π/2 · (σ̂ k).re)` since `σ̂(k)` is real (`hk`, `Complex.nonneg_iff`);
  - `hψ : AnalyticAt ℂ Complex.tan (F₁ 0)`: `F₁ 0 = taylorCoeff F₁ 0 = ↑x` (`taylorCoeff f 0 = f 0`,
    `iteratedDeriv_zero`), `|x| ≤ π/4 < π/2` (`|σ̂(0).re| ≤ ‖σ̂(0)‖ ≤ 1`, A's
    `norm_fourierCoeffR_le`, `hσ`), `analyticAt_tan_ofReal`.

### 4.4 `tanTrigPhase_eq`
`funext z`; unfold; `congr 1`; `mul_add`, `hx`, `Finset.mul_sum`, and termwise
`↑π/4 * (2 * (q_i * z^i)) = (↑π/2 * q_i) * z^i` (`ring`).

## 5. `Common.lean`: from the phases to the zeros

### 5.1 `integral_realTrig_mul_shift_eq`
`g t = σ (t + θ)`: measurable (`hσm.comp (measurable_add_const θ)`), `|g| ≤ 1`.
1. A's `integral_realTrig_mul` for `g`: `(2π)⁻¹ ∫ T g = ξ₀ (ĝ 0).re + 2 ∑_{k ∈ Icc 1 d}
   Re(ξ_k conj(ĝ k))`.
2. A's `fourierCoeffR_shift hσp θ k`: `ĝ k = exp (k θ I) σ̂(k)` (`k : ℤ`; push the cast
   `((k : ℕ) : ℤ) : ℂ = (k : ℂ)` with `push_cast`); for `k = 0`, `ĝ 0 = σ̂(0)`
   (`Complex.exp_zero`).
3. For `k ∈ Icc 1 d`: `Re(ξ_k conj(e_k σ̂_k)) = (σ̂_k).re ‖ξ_k‖`, `e_k = exp (k θ I)`, by the
   private helper `re_mul_conj_of_phase` (`hreal k hk`, `hphase k hk`).  Its proof: if `s = 0`
   both sides vanish; otherwise `ph ξ = e` (`mul_left_cancel₀`), `s = ↑s.re` (`hs`), so
   `conj (e * s) = conj (ph ξ) * ↑s.re` (`map_mul`, `Complex.conj_ofReal`) and
   `ξ * conj (ph ξ) = ‖ξ‖` (A's `mul_conj_ph`; fallback: `ph ξ = ξ/‖ξ‖`, `Complex.mul_conj`,
   `Complex.normSq_eq_norm_sq`, `ξ = 0` separately); take real parts (`Complex.re_ofReal_mul`).
4. `ξ₀ (σ̂(0)).re = (σ̂(0)).re |ξ₀|` (`abs_of_nonneg hξ₀`).
5. So `(2π)⁻¹ ∫ T g = (2π)⁻¹ ∫ |T|` (`heq`); multiply by `2π`
   (`mul_left_cancel₀ (inv_ne_zero (by positivity))`).

### 5.2 `realTrig_eq_zero_of_jump` (**bridge** to D's `lemmaB_5`)
`T = realTrig d ξ₀ ξ`, `g t = σ(t + θ)`.  Apply `lemmaB_5` (pinned) with
* `hT : Continuous T` (A's `continuous_realTrig`; fallback `fun_prop`/`continuity` on the
  formula: `continuous_const.add (continuous_const.mul (Complex.continuous_re.comp
  (continuous_finsetSum _ fun k _ => continuous_const.mul (Complex.continuous_exp.comp
  (by fun_prop)))))`),
* `hTp : Function.Periodic T (2π)` (A's `periodic_realTrig`; fallback: unfold; `exp (k (t+2π) I)
  = exp (k t I)` by `Complex.exp_add`, `Complex.exp_nat_mul_two_pi_mul_I` after `push_cast;
  ring_nf`),
* `hg` measurable, `hgp : Function.Periodic g (2π)` (`g (t + 2π) = σ((t + θ) + 2π)`, `hσp`),
  `hg1`, and `hTg = hint`.
Take the second conjunct at `t₀ = s - θ`, `δ`: for `t ∈ Ioo (t₀ - δ) t₀`, `t + θ ∈ Ioo (s - δ) s`,
so `g t = ε` (`hleft`); for `t ∈ Ioo t₀ (t₀ + δ)`, `g t = -ε` (`hright`).  Pointwise ⇒ a.e.:
`MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo`.  `hε`: `ε = 1` gives the first
disjunct, `ε = -1` the second (`neg_neg`).

## 6. `Common.lean`: from the zeros to the rotated Dirichlet kernel

### 6.1 `exists_eq_const_mul_dirichlet`
`f : Fin (n+1) → ℂ`, `f j = exp (((2πj/(n+1) - θ : ℝ) : ℂ) I)` — note `f 0 = exp (-θ I)`.
`q = (dirichlet n).comp (C (exp (θ I)) * X)`, `q.eval z = D_n(exp(θI) z)` (`Polynomial.eval_comp`,
`eval_mul`, `eval_C`, `eval_X`).  `exp (θ I) * f j = exp (((2πj/(n+1) : ℝ) : ℂ) I)`
(`← Complex.exp_add`, `push_cast`, `ring_nf`).  `c = p.eval (f 0) / ((n : ℂ) + 1)`.
* `heval : ∀ j, p.eval (f j) = (C c * q).eval (f j)`: `j = 0`: `q.eval (f 0) = D_n(1) = n + 1`
  (`eval_dirichlet_one`; the exponent is `0`), so `c (n+1) = p.eval (f 0)` (`div_mul_cancel₀`,
  `(n : ℂ) + 1 ≠ 0` by `Nat.cast_add_one_ne_zero`); `j ≠ 0`: `1 ≤ j ≤ n`, `p.eval (f j) = 0`
  (`hroot`, `Finset.mem_Icc`, `Fin.is_le`) and `q.eval (f j) = 0`
  (`dirichlet_eval_exp_two_pi`).
* `Polynomial.eq_of_natDegree_lt_card_of_eval_eq p (C c * q) (injective_exp_two_pi_mul_div n θ)
  heval hcard`, `hcard : max p.natDegree (C c * q).natDegree < Fintype.card (Fin (n+1))`
  (`Fintype.card_fin`, `hp`, `Polynomial.natDegree_C_mul_le`, `natDegree_dirichlet_comp_le`).
* So `∀ z, p.eval z = c * D_n(exp(θI) z)`; `c ≠ 0` since `c = 0 ⇒ p = C 0 * q = 0`.

## 7. `Common.lean`: conjugate reciprocal polynomials

### 7.1 `coeff_eq_conj_of_conjRecip_eq`
`p.coeff j = (conjRecip n p).coeff j = conj (p.coeff (n - j))` (`hpc ▸`, A's `coeff_conjRecip`
for `j ≤ n`; fallback from the definition: `Polynomial.finsetSum_coeff`,
`Polynomial.coeff_C_mul_X_pow`, `Finset.sum_ite_eq'`, `Finset.mem_range`).

### 7.1' `norm_coeff_sub_of_conjRecip_eq`
7.1 at `n - j` (`n - (n - j) = j`, `Nat.sub_sub_self hj`) and `Complex.norm_conj`.

### 7.2 `conjRecip_C_mul_eq_conj_mul`
Unfold `conjRecip`; `Polynomial.coeff_C_mul`, `map_mul`, `Polynomial.C_mul`, `mul_assoc`,
`Finset.mul_sum`.  (A may provide `conjRecip_C_mul`; then this is a one-liner.)

---

## 8. `Even.lean`: Lemma 7.5

Notation: `σ = sigmaEven m (dirichlet (2 * m))`, `ξ₀ = (p.coeff m).re`,
`ξ = fun i => p.coeff (m + i)`, `T = realTrig m ξ₀ ξ`; the standing hypotheses of the lemma are
`hm hp0 hp hpc heq`.

### 8.1 `fourierCoeffR_sigmaEven_dirichlet` (**bridge** to E)
E's `fourierCoeffR_sigmaEven (isRefPoly_dirichlet (2 * m)) hk` (form in Requests).

### 8.2 `fourierCoeffR_sigmaEven_dirichlet_pos`, `fourierCoeffR_sigmaEven_dirichlet_lt_one`
* `rw [fourierCoeffR_sigmaEven_dirichlet hk]; exact lemma7_1_pos (by omega)`.
* `k = 0` (`Nat.zero_le`), `add_zero`, `lemma7_1 (by omega : m ≤ 2m)`, `ite_eq_left rfl`
  (`2 * m = 2 * m`): `↑(((2m : ℕ) : ℝ) + 1)⁻¹ < 1`: `← Complex.ofReal_one`,
  `Complex.real_lt_real`, `inv_lt_one_of_one_lt₀`, `1 < 2m + 1` from `hm` (`push_cast`,
  `linarith`/`exact_mod_cast`).

### 8.3 `sum_range_two_mul_add_one_of_symm` (private), `sum_beta_dirichlet_even`
* `sum_range_two_mul_add_one_of_symm` (`f (2m - j) = f j` for `j ≤ 2m`):
  `∑_{j<2m+1} f j = f m + 2 ∑_{k ∈ Icc 1 m} f (m + k)`.  `2m + 1 = m + (m + 1)` and
  `Finset.sum_range_add f m (m+1)`; the second block is `∑_{x<m} f (m + (x+1)) + f m`
  (`Finset.sum_range_succ'`); the first block `∑_{j<m} f j = ∑_{x<m} f (m - 1 - x)`
  (`Finset.sum_range_reflect`, symm.) `= ∑_{x<m} f (m + 1 + x)` (`hf` with
  `2m - (m - 1 - x) = m + 1 + x`, `omega`).  Both blocks equal `S = ∑_{x<m} f (m + 1 + x)`, and
  `∑_{k ∈ Icc 1 m} f (m + k) = S` (`← Finset.Ico_add_one_right_eq_Icc`,
  `Finset.sum_Ico_eq_sum_range`, `add_comm`/`add_assoc`).
* `sum_beta_dirichlet_even`: `f j = (β_j(D_{2m})).re * ‖a_j‖` is symmetric: `beta_dirichlet_symm`
  (M11) and `norm_coeff_sub_of_conjRecip_eq hpc`.  Then identify: `f m = (σ̂(0)).re |a_m.re|`
  (`fourierCoeffR_sigmaEven_dirichlet` at `0`, `add_zero`; `a_m` is real:
  `coeff_eq_conj_of_conjRecip_eq hpc` at `m` (`2m - m = m`) and `Complex.conj_eq_iff_im`, then
  `Complex.abs_re_eq_norm`), and `f (m + k) = (σ̂(k)).re ‖a_{m+k}‖` for `k ∈ Icc 1 m`
  (`Finset.sum_congr`).

### 8.4 `even_realTrig_eq` (**bridge** to E), `even_integral_abs_realTrig`, `even_exists_realTrig_ne_zero`
* `even_realTrig_eq`: E's `realTrig_centeredEven hp hpc t` (identity (2.1)).
* `even_integral_abs_realTrig`: by `even_realTrig_eq`, `|T t| = ‖(T t : ℂ)‖ = ‖p.eval (exp (t I))‖`
  (`Complex.norm_real`, `norm_mul`, `‖exp (-(m t I))‖ = 1`: rewrite as `exp (((-(m t)) : ℝ) I)`
  and `Complex.norm_exp_ofReal_mul_I`); then `intervalIntegral.integral_congr` and unfold
  `l1Norm`.  (E may provide it; either way.)
* `even_exists_realTrig_ne_zero`: by contradiction `∀ t, T t = 0` ⇒ the integral is `0`
  (`simp`), so `l1Norm p = 0` (`even_integral_abs_realTrig`), contradicting A's `l1Norm_pos hp0`.

### 8.5 `even_norm_eta_eq_alpha` (claim (7.10), TeX lines 1206–1213)
Facts: `hσm`, `hσ` (E), `h0 : 0 ≤ σ̂(0)` (8.2 `.le`), `h1 : σ̂(0) < 1` (8.2, `hm`),
`hk : ∀ k ∈ Icc 1 m, 0 ≤ σ̂(k)` (8.2), `hT` (8.4), and
`heq' : (2π)⁻¹ ∫ |T| = (σ̂(0)).re |ξ₀| + 2 ∑ (σ̂(k)).re ‖ξ k‖`
(`rw [even_integral_abs_realTrig hp hpc, heq, sum_beta_dirichlet_even hpc]`).
`obtain ⟨hη, hα, hle⟩ := alpha_eta_of_equality hσm hσ h0 h1 hk ξ₀ ξ hT heq'`, then
`norm_eq_of_opNorm_toeplitz (fun k hk => taylorCoeff_tanHerglotz_pos hσm hσ h0 h1 hk' hk
(fourierCoeffR_sigmaEven_dirichlet_pos hk)) hle hη hα hk`.

### 8.6 `even_coeff_ne_zero` (TeX line 1215)
Assume `a_m = 0`.  Apply 8.5 at `k = 0`.  `taylorCoeff f 0 = f 0` (C's `taylorCoeff_zero`, or
`iteratedDeriv_zero`, `Nat.factorial_zero`, `Nat.cast_one`, `div_one`).  At `z = 0` the sum in
`tanTrigPhase` vanishes (`zero_pow` for `k ∈ Icc 1 m`, `k ≠ 0`), `ξ₀ = (0 : ℂ).re = 0`,
`ph ↑0 = 0` (`ph`, `zero_div`), `Complex.tan 0 = 0`: so `(‖0‖ : ℂ) = α_0`, i.e. `α_0 = 0`, against
`taylorCoeff_tanHerglotz_pos … (k := 0) (fourierCoeffR_sigmaEven_dirichlet_pos (zero_le m))`.

### 8.7 `even_phase` (TeX lines 1217–1232)
`x = π/4 · (σ̂(0)).re`, `u i = ↑π/2 * (σ̂(i) * ph (ξ i))`, `v i = π/2 · (σ̂(i)).re`.
* `0 < (σ̂(0)).re ≤ 1`: `Complex.pos_iff` on 8.2; `≤ 1` from `‖σ̂(0)‖ ≤ 1` (A's
  `norm_fourierCoeffR_le`, `hσ`) or from `lemma7_1` (`1/(2m+1) ≤ 1`).  So `0 < x < π/2`.
* `ph ↑ξ₀ = 1` (`ξ₀ = a_m.re > 0`: A's `ph_ofReal_of_pos`, or unfold `ph`, `Complex.norm_real`,
  `abs_of_pos`, `div_self`), hence `hxB : (π : ℂ)/4 * (σ̂(0) * ph ↑ξ₀) = ↑x`
  (`σ̂(0) = ↑(σ̂(0)).re`, `push_cast`).
* `lemma7_4` (pinned) with `N = m`, `x`, `u`, `v`:
  - `hx0 : 0 ≤ x`, `hx : x < π/2`;
  - `huv k hk : ‖u k‖ ≤ v k`: `norm_mul`, `‖(π : ℂ)/2‖ = π/2`, `‖σ̂(k)‖ = (σ̂(k)).re`
    (real, nonneg), `norm_ph_le_one`;
  - `hv1 : 0 < v 1`: `1 ≤ m` (`hm`), `σ̂(1) > 0` (8.2);
  - `hpar`: `x = 0` is false (`x > 0`);
  - `heq k hk`: rewrite the first function by `← tanTrigPhase_eq hxB` and the second by
    `(taylorCoeff_tanHerglotz_eq hσm hσ hk' rfl (k ≤ m)).symm` (the `v i` casts match
    syntactically: `((π / 2 * (σ̂ i).re : ℝ) : ℂ)`), then `even_norm_eta_eq_alpha … (k ≤ m)`.
* From `u k = ↑(v k) * exp (k θ I)`: `↑π/2 * (σ̂(k) ph(ξ_k)) = ↑π/2 * (σ̂(k) exp (k θ I))`
  (`σ̂(k) = ↑(σ̂(k)).re`, `push_cast`, `ring`); cancel `↑π/2 ≠ 0` (`mul_left_cancel₀`).

### 8.8 `even_roots` (TeX lines 1234–1260)
`hint : ∫ T(t) σ(t + θ) = ∫ |T|` by `integral_realTrig_mul_shift_eq hσm hσp hσ hpos hreal hθ
heq'` (`hσp` from E, `hreal` from 8.2, `heq'` as in 8.5).  For `j ∈ Icc 1 (2m)` write `j = i + 1`
(`obtain ⟨i, rfl⟩ : ∃ i, j = i + 1`), `i < 2m`.  `realTrig_eq_zero_of_jump hσm hσp hσ hint
(by positivity) (neg_one_pow_eq_or ℝ i) (sigmaEven_dirichlet_jump hi).1
(sigmaEven_dirichlet_jump hi).2` gives `T (s - θ) = 0` with `s = 2π(i+1)/(2m+1)`.
`even_realTrig_eq hp hpc (s - θ)` gives `exp (…) * p.eval (exp ((s - θ) I)) = 0`
(`Complex.ofReal_zero`), and `Complex.exp_ne_zero`, `mul_eq_zero` give `p.eval … = 0`.  Match the
argument with `((2 * π * j / ((2 * m : ℕ) + 1) - θ : ℝ) : ℂ)` by `convert … using 4; push_cast;
ring` (verified, §13).

### 8.9 `lemma7_5_of_pos`
`obtain ⟨θ, hθ⟩ := even_phase hm hp0 hp hpc heq hpos`;
`obtain ⟨c, hc, h⟩ := exists_eq_const_mul_dirichlet hp0 hp θ (fun j hj =>
even_roots hp hpc heq hpos.le hθ hj)` (with `n = 2 * m` the root expressions coincide
syntactically); `exact ⟨c, hc, θ, h⟩`.

### 8.10 `lemma7_5` (pinned)
`a_m` is real: `(p.coeff m).im = 0` (7.1 at `m`, `Complex.conj_eq_iff_im`).
`rcases lt_trichotomy (p.coeff m).re 0 with h | h | h`:
* `h : re > 0`: `lemma7_5_of_pos`.
* `h : re = 0`: `p.coeff m = 0` (`Complex.ext`), contradicting `even_coeff_ne_zero`.
* `h : re < 0`: apply `lemma7_5_of_pos` to `-p`: `neg_ne_zero.mpr hp0`;
  `Polynomial.natDegree_neg`; `conjRecip (2m) (-p) = -p` (`-p = C (-1) * p`,
  `conjRecip_C_mul_eq_conj_mul`, `map_neg`, `map_one`, `hpc`; `Polynomial.C_neg`,
  `Polynomial.C_1`, `neg_one_mul`); `heq` for `-p`: `l1Norm_neg` (A), `Polynomial.coeff_neg`,
  `norm_neg`; `0 < ((-p).coeff m).re` (`Polynomial.coeff_neg`, `Complex.neg_re`, `neg_pos`).
  From `(-p).eval z = c D(…)` get `p.eval z = (-c) D(…)` (`Polynomial.eval_neg`, `neg_mul`,
  `neg_eq_iff_eq_neg`), `-c ≠ 0`.

## 9. `Odd.lean`: Lemma 7.7

Notation: `n = 2m + 1`, `σ = sigmaOdd n (dirichlet n)`,
`ξ = fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)`, `T = realTrig n 0 ξ`.  Index
arithmetic: for `k = 2ℓ + 1`, `k / 2 = ℓ`, `m + 1 + k/2 = m + 1 + ℓ = (n + k)/2` (`omega`).

### 9.1 `fourierCoeffR_sigmaOdd_dirichlet` (**bridge** to E), `…_nonneg`, `…_odd_pos`
* E's `fourierCoeffR_sigmaOdd` for `R = D_n` (`isRefPoly_dirichlet`); if E's index is
  `(n + k)/2`, rewrite with `omega` for odd `k`.
* `_nonneg`: `split_ifs`; `le_rfl` or `(lemma7_1_pos (by omega)).le` (`m + 1 + k/2 ≤ 2m + 1`
  since `k ≤ 2m + 1`).
* `_odd_pos`: `ite_eq_right (Nat.not_even_two_mul_add_one ℓ)`, `(2ℓ+1)/2 = ℓ` (`omega`),
  `lemma7_1_pos (by omega)`.

### 9.2 `sum_range_two_mul_add_two_of_symm`, `sum_Icc_eq_sum_odd` (private), `sum_beta_dirichlet_odd`
* (9.2a) `sum_Icc_eq_sum_odd` (`g k = 0` for even `k`): `∑_{k ∈ Icc 1 (2m+1)} g k =
  ∑_{ℓ<m+1} g (2ℓ+1)`.  Induction on `m`: `m = 0`: `Finset.Icc_self`, `Finset.sum_singleton`,
  `Finset.sum_range_one`; step: `Finset.sum_Icc_succ_top` twice (`1 ≤ 2m+2`, `1 ≤ 2m+3`; the
  term `g (2m+2) = 0`), `Finset.sum_range_succ`, and `2(m+1)+1 = 2m+3` (`ring_nf`/`omega` in the
  index).
* (9.2b) `sum_range_two_mul_add_two_of_symm` (`f (2m+1-j) = f j` for `j ≤ 2m+1`):
  `∑_{j<2m+2} f j = 2 ∑_{ℓ<m+1} f (m+1+ℓ)`.  `2m + 2 = (m+1) + (m+1)`,
  `Finset.sum_range_add f (m+1) (m+1)`; the first block `∑_{j<m+1} f j = ∑_{j<m+1} f (m - j)`
  (`Finset.sum_range_reflect`) `= ∑ f (m + 1 + j)` (`hf`, `2m+1 - (m - j) = m + 1 + j`, `omega`);
  `two_mul`.
* `sum_beta_dirichlet_odd`: (9.2b) with `f j = (β_j(D_n)).re ‖a_j‖` (symmetric:
  `beta_dirichlet_symm`, `norm_coeff_sub_of_conjRecip_eq hpc`), and (9.2a) with
  `g k = (σ̂(k)).re ‖ξ k‖` (`g k = 0` for even `k` since `ξ k = 0`: `ite_eq_left`, `norm_zero`,
  `mul_zero`; `g (2ℓ+1) = f (m+1+ℓ)` by `fourierCoeffR_sigmaOdd_dirichlet` (`2ℓ+1 ≤ 2m+1`),
  `ite_eq_right (Nat.not_even_two_mul_add_one ℓ)` and `(2ℓ+1)/2 = ℓ` (`omega`)).

### 9.3 `odd_realTrig_eq` (**bridge** to E), `odd_integral_abs_realTrig`, `odd_exists_realTrig_ne_zero`
* `odd_realTrig_eq`: E's `realTrig_centeredOdd` (identity (5.2)).
* `odd_integral_abs_realTrig`: `|T t| = ‖p.eval (exp (2 t I))‖` (as 8.4).  Then
  `∫₀^{2π} F(2t) dt = 2⁻¹ ∫₀^{4π} F = ∫₀^{2π} F` for `F u = ‖p.eval (exp (u I))‖`
  (`intervalIntegral.integral_comp_mul_left`, `2π`-periodicity of `F`:
  `Function.Periodic.intervalIntegral_add_zsmul_eq` with `n = 2`, or
  `intervalIntegral.integral_add_adjacent_intervals` + `Function.Periodic.intervalIntegral_add_eq`,
  `Continuous.intervalIntegrable`).  This is (5.3); E may provide it.
* `odd_exists_realTrig_ne_zero`: as 8.4.

### 9.4 `odd_norm_eta_eq_alpha` (claim (7.15), TeX lines 1418–1434, all `k ≤ n`)
Facts: `hσm`, `hσ`, `hσp` (E); `h0 : 0 ≤ σ̂(0)` (9.1 nonneg), `h1 : σ̂(0) < 1` (`σ̂(0) = 0`,
`ite_eq_left Even.zero`, `zero_lt_one`), `hk` (9.1 nonneg), `hT` (9.3), and
`heq' : (2π)⁻¹ ∫|T| = (σ̂(0)).re |0| + 2 ∑ (σ̂(k)).re ‖ξ k‖` (`odd_integral_abs_realTrig`, `heq`,
`sum_beta_dirichlet_odd`, `abs_zero`, `mul_zero`, `zero_add`).
`obtain ⟨hη, hα, hle⟩ := alpha_eta_of_equality … 0 ξ hT heq'`.
* `α (2j) = 0`: `taylorCoeff_eq_zero_of_odd (tanHerglotz_neg hanti) (even_two_mul j)` with
  `hanti : ∀ t, σ (t + π) = -σ t` (E's `sigmaOdd_add_pi`, `Odd (2m+1)`).
* `η (2j) = 0`: `taylorCoeff_eq_zero_of_odd (tanTrigPhase_neg h0' hev) …` with
  `h0' : σ̂(0) * ph ↑0 = 0` (`σ̂(0) = 0`) and `hev : Even k → σ̂(k) * ph (ξ k) = 0` (`σ̂(k) = 0` by
  9.1, `k ≤ n` from `Finset.mem_Icc`).
* Even `k`: both sides are `0` (`norm_zero`, `Complex.ofReal_zero`).  Odd `k = 2j + 1`,
  `j ≤ m` (`omega`): `norm_eq_of_opNorm_toeplitz_odd` with `hpos j hj :=
  taylorCoeff_tanHerglotz_pos hσm hσ h0 h1 hk (by omega) (fourierCoeffR_sigmaOdd_dirichlet_odd_pos hj)`
  (cast `((2j+1 : ℕ) : ℤ)` matches), `hle` restricted, `hη`, `hα`.

### 9.5 `odd_phase` (TeX lines 1436–1453)
`lemma7_4` with `N = n`, `x = 0`, `u i = ↑π/2 * (σ̂(i) * ph (ξ i))`, `v i = π/2 · (σ̂(i)).re`:
`hx0 : 0 ≤ 0`, `hx : 0 < π/2`, `huv` as 8.7, `hv1 : 0 < v 1` (`σ̂(1) = β_{m+1} > 0`:
`…_odd_pos (ℓ := 0)`), `hpar : 0 = 0 → ∀ k ∈ Icc 1 n, Even k → v k = 0` (`σ̂(k) = 0`), and `heq`
via `tanTrigPhase_eq` with `hx : (π : ℂ)/4 * (σ̂(0) * ph ↑(0 : ℝ)) = ↑(0 : ℝ)` (`ph 0 = 0`,
`mul_zero`) and `taylorCoeff_tanHerglotz_eq` with `hx : π/4 * (σ̂(0)).re = 0` (`σ̂(0) = 0`), then
`odd_norm_eta_eq_alpha`.  Conclude as in 8.7 (cancel `↑π/2`).

### 9.6 `odd_roots` (TeX lines 1455–1482)
`hint` by `integral_realTrig_mul_shift_eq … (le_refl 0) hreal hτ heq'`.  For `j = i + 1`,
`i < n = 2m+1`: `realTrig_eq_zero_of_jump … (sigmaOdd_dirichlet_jump hi).1
(sigmaOdd_dirichlet_jump hi).2` gives `T (s - τ) = 0`, `s = π(i+1)/(n+1)`; `odd_realTrig_eq hp hpc
(s - τ)` gives `exp (…) * p.eval (exp (2 * ↑(s - τ) * I)) = 0`, so
`p.eval (exp (((2πj/(n+1) - 2τ : ℝ) : ℂ) I)) = 0` (`convert … using 3; push_cast; ring`,
verified).  (Only the sign changes in `(0, π)` are used; NOTEBOOK C-12.)

### 9.7 `lemma7_7` (pinned)
`obtain ⟨τ, hτ⟩ := odd_phase hp0 hp hpc heq`;
`obtain ⟨c, hc, h⟩ := exists_eq_const_mul_dirichlet hp0 hp (2 * τ) (fun j hj => odd_roots hp hpc
heq hτ hj)`; `exact ⟨c, hc, 2 * τ, h⟩`.

## 10. `Corollary.lean`: Corollary 1.2

Write `W(p) = ∑_{j<n+1} (β_j(D_n)).re ‖a_j‖` and `E(θ) = l1Norm (Qθ n p θ) - ∑_{j<n+1}
(β_j(D_n)).re ‖(Qθ n p θ).coeff j‖`.

### 10.1 `l1Norm_eq_of_eval_eq_rotate`
`p = C (exp (γ I)) * (dirichlet n).comp (C (exp (τ I)) * X)` by `Polynomial.funext` (evaluate with
`eval_mul`, `eval_C`, `eval_comp`, `eval_X`, `h z`).  Then A's `l1Norm_C_mul`
(`l1Norm (C a * q) = ‖a‖ * l1Norm q`), `Complex.norm_exp_ofReal_mul_I`, `one_mul`, and A's
`l1Norm_comp_rotate τ`.

### 10.2 `norm_coeff_eq_one_of_l1Norm_eq` (TeX lines 1502–1511)
`S = ∑ b_j = l1Norm D_n` (`l1Norm_dirichlet_eq_sum`); `S ≤ W(p)` (`Finset.sum_le_sum`,
`le_mul_of_one_le_right`, `re_beta_dirichlet_pos`, `ha`); `W(p) ≤ l1Norm p`
(`sum_beta_dirichlet_mul_le hp`); `l1Norm p = S` (`h`).  Hence `W(p) = S = l1Norm p`
(`le_antisymm`).  Then `∑ b_j (‖a_j‖ - 1) = W - S = 0` (`Finset.sum_sub_distrib`,
`mul_sub`, `mul_one`) with nonnegative terms, so each term is `0`
(`Finset.sum_eq_zero_iff_of_nonneg`), and `b_j > 0` gives `‖a_j‖ = 1` (`mul_eq_zero`,
`sub_eq_zero`).

### 10.3 `eq_const_mul_dirichlet_of_conjRecip`
`obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n`: `n = 2m`, `1 ≤ m` (`omega`): `lemma7_5`;
`n = 2m + 1`: `lemma7_7` (`Finset.range (2 * m + 1 + 1)` and `Finset.range (2 * m + 2)` are
definitionally equal: `exact`, or `simpa using`).

### 10.4 `coeff_Qθ_eq_mul` (**bridge** to E's `coeff_Qθ`), `norm_coeff_Qθ` (TeX line 783)
* `coeff_Qθ_eq_mul`: `(Qθ n p θ).coeff j = exp (-(↑θ/2 I))/2 * a_j + exp (↑θ/2 I)/2 * conj (a_{n-j})`
  (`Qθ`, `Polynomial.coeff_add`, `Polynomial.coeff_C_mul`, A's `coeff_conjRecip` at `j ≤ n`; or E's
  `coeff_Qθ`); then `exp (↑θ/2 I) = exp (-(↑(θ/2) I)) * exp (θ I)` (`← Complex.exp_add`,
  `push_cast`, `ring_nf`) and `ring`.
* `norm_coeff_Qθ`: `coeff_Qθ_eq_mul`, `norm_mul`, `norm_div`, `‖exp (-(↑(θ/2) I))‖ = 1` (rewrite as
  `exp (↑(-(θ/2)) * I)`, `Complex.norm_exp_ofReal_mul_I`), `Complex.norm_two` (or
  `RCLike.norm_ofNat`).

### 10.5 `continuous_defect`, `defect_nonneg`
* `continuous_defect`: E's `continuous_l1Norm_Qθ n p` minus a finite sum
  (`continuous_finsetSum`) of `const * ‖coeff‖`; `θ ↦ (Qθ n p θ).coeff j =
  exp (-(θ/2 I))/2 * a_j + exp (θ/2 I)/2 * (conjRecip n p).coeff j` is continuous
  (`Qθ`, `Polynomial.coeff_add`, `Polynomial.coeff_C_mul`; `fun_prop`).  Fallback for E's lemma:
  the estimate of TeX lines 1543–1550 with A's `l1Norm_sub_le`, `l1Norm_add_le`, `l1Norm_C_mul`,
  `l1Norm_conjRecip`.
* `defect_nonneg`: `sub_nonneg.mpr (proposition5_1 (isRefPoly_dirichlet n) (fun j hj =>
  (lemma7_1_pos hj).le) (natDegree_Qθ_le hp θ) (conjRecip_Qθ hp θ))` (E; pinned `proposition5_1`).

### 10.6 `integral_l1Norm_Qθ`, `integral_norm_coeff_Qθ`, `integral_defect_eq_zero` (TeX lines 1513–1536)
* `integral_l1Norm_Qθ`: `lemma6_1 hp` (pinned; its integrand is `Qθ n p θ` unfolded: `simp only
  [Qθ]` or `show`) gives `(2π)⁻¹ ∫ = 2/π l1Norm p`; multiply by `2π` (`field_simp`,
  `Real.pi_ne_zero`, `ring`).
* `integral_norm_coeff_Qθ` (`j ≤ n`, `‖a_j‖ = ‖a_{n-j}‖ = 1`): `norm_coeff_Qθ`,
  `intervalIntegral.integral_congr` (pointwise), `intervalIntegral.integral_div`, and
  `(lemmaB_4 a_j a_{n-j}).2.mpr (by rw [h1, h2])` (pinned):
  `(2π)⁻¹ ∫ ‖a_j + e^{iθ} conj a_{n-j}‖ = 2/π (1 + 1)`, so the integral is
  `(2π · 4/π)/2 = 4` (`field_simp`, `ring`).
* `integral_defect_eq_zero` (verified, §13): `intervalIntegral.integral_sub` (both continuous:
  `continuous_l1Norm_Qθ`, `continuous_finsetSum`), `intervalIntegral.integral_finsetSum` (give
  `(f := fun j θ => b_j * ‖(Qθ n p θ).coeff j‖)` explicitly), `integral_l1Norm_Qθ hp`,
  `intervalIntegral.integral_const_mul`, `integral_norm_coeff_Qθ` (with `h1 j`, `h1 (n - j)`),
  then `← Finset.mul_sum`, `← heq` (after `h1`), `sub_self`.

### 10.7 `continuous_eq_zero_of_intervalIntegral_eq_zero`, `defect_eq_zero`
* `(intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by positivity) (MeasureTheory.ae_of_all _ hf0)
  (hf.intervalIntegrable 0 (2π))).mp hint : f =ᵐ[volume.restrict (Ioc 0 (2π))] 0`, then
  `MeasureTheory.Measure.eqOn_Ioc_of_ae_eq volume this hf.continuousOn continuousOn_const hθ`.
* `defect_eq_zero`: `sub_eq_zero.mp` of the previous lemma with `continuous_defect`,
  `defect_nonneg hp`, `integral_defect_eq_zero hp h1 heq`.

### 10.8 `exists_mem_Ioc_exp_eq`
`θ = Complex.arg (-w) + π ∈ (0, 2π]` (`Complex.neg_pi_lt_arg`, `Complex.arg_le_pi`).
`exp (θ I) = exp (arg(-w) I) · exp (π I) = (-w)(-1) = w`: `push_cast`, `add_mul`,
`Complex.exp_add`, `Complex.exp_pi_mul_I`, and `Complex.norm_mul_exp_arg_mul_I (-w)` with
`‖-w‖ = 1` (`norm_neg`, `hw`, `Complex.ofReal_one`, `one_mul`).

### 10.9 `exists_Qθ_eq_zero` (TeX lines 1557–1572, with `j = 0`)
`a₀ = p.coeff 0`, `aₙ = p.coeff n`, `‖a₀‖ = ‖aₙ‖ = 1`, `conj aₙ ≠ 0`.
`w = -a₀ / conj aₙ`, `‖w‖ = 1` (`norm_neg`, `norm_div`, `Complex.norm_conj`).  `obtain ⟨θ₀, hθ₀,
hexp⟩ := exists_mem_Ioc_exp_eq`.  Claim `Qθ n p θ₀ = 0`; by contradiction `hQ : Q ≠ 0`:
* `Q` is conjugate reciprocal and of degree `≤ n` (E's `conjRecip_Qθ hp`, `natDegree_Qθ_le hp`),
  and `l1Norm Q = ∑ b_j ‖Q.coeff j‖` (`defect_eq_zero hp h1 heq hθ₀`), so
  `eq_const_mul_dirichlet_of_conjRecip hn hQ …` gives `Q.eval z = c D_n(e^{iτ} z)`, `c ≠ 0`.  At
  `z = 0`: `Q.coeff 0 = Q.eval 0 = c · D_n(0) = c ≠ 0` (`Polynomial.coeff_zero_eq_eval_zero`,
  `mul_zero`, `eval_dirichlet_zero`).
* But `Q.coeff 0 = exp (-(θ₀/2) I)/2 · (a₀ + exp (θ₀ I) conj aₙ)` (10.4's computation at
  `j = 0`, `n - 0 = n`) and `a₀ + w conj aₙ = a₀ - a₀ = 0` (`div_mul_cancel₀`).  Contradiction.

### 10.10 `conjRecip_eq_of_Qθ_eq_zero`, `conjRecip_rotate_of_Qθ_eq_zero` (TeX lines 1574–1584)
* With `e₊ = exp (θ₀/2 I)`, `e₋ = exp (-(θ₀/2 I))`, `h : C (e₋/2) * p + C (e₊/2) * p* = 0`
  (`Qθ`).  Then `C (e₊/2) * p* = -(C (e₋/2) * p)` (`eq_neg_of_add_eq_zero_right`/`add_eq_zero_iff_eq_neg'`);
  multiply by `C (2/e₊)` (`← mul_assoc`, `← Polynomial.C_mul`, `(2/e₊)(e₊/2) = 1`,
  `Polynomial.C_1`, `one_mul`): `p* = C (-(e₋/e₊)) * p`, and `e₋/e₊ = exp (-(θ₀ I))`
  (`← Complex.exp_sub`, `ring_nf`).
* `λ = exp (((π - θ₀)/2 : ℝ) I)`.  `conjRecip_C_mul_eq_conj_mul`, the previous item and
  `← mul_assoc`, `← Polynomial.C_mul`: it remains `conj λ · (-exp (-(θ₀ I))) = λ`.
  `conj λ = exp (-(((π - θ₀)/2) I))` (`← Complex.exp_conj`, `map_mul`, `Complex.conj_ofReal`,
  `Complex.conj_I`), `-exp (-(θ₀ I)) = exp (π I) exp (-(θ₀ I))` (`Complex.exp_pi_mul_I`,
  `neg_one_mul`), and the exponents add up to `((π - θ₀)/2) I` (`← Complex.exp_add`, `push_cast`,
  `ring_nf`).

### 10.11 `exists_unimodular_of_eval_eq`, `corollary1_2_forward_zero`
* `h 0`: `p.eval 0 = c · D_n(0) = c` (`mul_zero`, `eval_dirichlet_zero`, `mul_one`), and
  `p.eval 0 = a₀` (`Polynomial.coeff_zero_eq_eval_zero`), so `‖c‖ = 1`; `γ = Complex.arg c`,
  `exp (γ I) = c` (`Complex.norm_mul_exp_arg_mul_I c`, `‖c‖ = 1`).
* `n = 0`: `p = C a₀` (`Polynomial.eq_C_of_natDegree_le_zero hp`), `p.eval z = a₀ = exp (arg a₀ I)`
  and `(dirichlet 0).eval _ = 1` (`eval_dirichlet`, `Finset.sum_range_one`, `pow_zero`);
  `⟨arg a₀, 0, …⟩`.

### 10.12 `corollary1_2_forward_of_pos` (TeX lines 1574–1600)
`obtain ⟨θ₀, hQ⟩ := exists_Qθ_eq_zero hn hp h1 heq`.  `λ = exp (((π - θ₀)/2 : ℝ) I)`, `‖λ‖ = 1`,
`λ ≠ 0`.  `q = C λ * p`:
* `q ≠ 0` (`p ≠ 0` since `‖a₀‖ = 1`; `mul_ne_zero`, `Polynomial.C_ne_zero`);
* `q.natDegree ≤ n` (`Polynomial.natDegree_C_mul_le`);
* `conjRecip n q = q` (`conjRecip_rotate_of_Qθ_eq_zero hQ`);
* `l1Norm q = ∑ b_j ‖q.coeff j‖`: `l1Norm_C_mul` (A), `‖λ‖ = 1`, `heq`, and
  `‖q.coeff j‖ = ‖λ‖ ‖a_j‖ = ‖a_j‖` (`Polynomial.coeff_C_mul`, `norm_mul`).
`eq_const_mul_dirichlet_of_conjRecip hn …` gives `q.eval z = c D_n(e^{iτ} z)`; since
`q.eval z = λ p.eval z`, `p.eval z = (λ⁻¹ c) D_n(e^{iτ} z)` (`eq_inv_mul_iff_mul_eq₀`, `mul_assoc`).
`exists_unimodular_of_eval_eq (h1 0 (Nat.zero_le n))` concludes.

### 10.13 `corollary1_2_eq_iff` (pinned)
`→`: `obtain ⟨h1, heq⟩ := norm_coeff_eq_one_of_l1Norm_eq hp ha h`; `rcases Nat.eq_zero_or_pos n`:
`n = 0`: `corollary1_2_forward_zero hp (h1 0 le_rfl)`; `n ≥ 1`: `corollary1_2_forward_of_pos`.
`←`: `l1Norm_eq_of_eval_eq_rotate`.

### 10.14 `eq_dirichlet_of_eval_eq`, `corollary1_2_unique` (pinned) (TeX lines 1608–1615)
`p = C (exp (γ I)) * (dirichlet n).comp (C (exp (τ I)) * X)` (`Polynomial.funext`).  Coefficient
`0`: `a₀ = exp (γ I) · 1` (`Polynomial.coeff_C_mul`, `coeff_dirichlet_comp`, `ite_eq_left`, `pow_zero`),
so `exp (γ I) = 1` (`h0`); coefficient `1` (`1 ≤ n`): `a₁ = exp (γ I) · exp (τ I)`, so
`exp (τ I) = 1` (`h1`).  Then `p = C 1 * (dirichlet n).comp (C 1 * X) = dirichlet n`
(`Polynomial.C_1`, `one_mul`, `Polynomial.comp_X`).
`corollary1_2_unique`: `→` by `corollary1_2_eq_iff` and `eq_dirichlet_of_eval_eq`; `←`:
`rintro rfl; rfl`.

## 11. NOTEBOOK candidates

* **N13-1 (G).** TeX lines 1206 and 1423 apply Lemma 7.3, which requires `T` **nonzero**; this is
  not checked.  *Correct:* `‖T‖_{L¹} = ‖p‖_{L¹} > 0` for `p ≠ 0` (`even/odd_exists_realTrig_ne_zero`).
* **N13-2 (G)** (= C-11).  TeX lines 1197 and 1430: "Since `σ̂_*(k) = β_{m+k}(D_{2m}) > 0`, we
  have `α_k > 0`" / "Since `α_k > 0` for every odd `k`" — not justified by Lemma 4.6, which only
  gives `α_k ≥ 0`.  *Correct:* in the nonnegative expansion of `tan(π H_*/4)` around
  `πσ̂(0)/4` the linear term contributes `(1 + tan²(πσ̂(0)/4)) (π/2) σ̂(k) > 0` to `α_k`
  (`k ≥ 1`), and `α_0 = tan(πσ̂(0)/4) > 0` iff `σ̂(0) > 0`.  Needed because Lemma B.3 requires
  strictly positive entries.
* **N13-3 (G).** TeX line 1403: "Since `H_*` is odd" — `H_*` odd needs `σ̂_n(k) = 0` for **all** even
  `k ∈ ℤ`, while (5.6) records it only for `0 ≤ k ≤ n`.  *Correct:* the computation of TeX lines
  689–695 is valid for every `k`; the formalization proves directly
  `H_*(-z) = -H_*(z)` from `σ_n(t + π) = -σ_n(t)` by the substitution `t ↦ t + π` in the Herglotz
  integral (`herglotz_neg`), and deduces `α_{2j} = 0` from `f^{(k)}(0) = 0` for odd `f` and even
  `k` (`taylorCoeff_eq_zero_of_odd`).  Same for `η_{2j} = 0` (line 1413).
* **N13-4 (G).** TeX lines 1446–1449: Lemma 7.4 requires `|η_k| = α_k` for all `1 ≤ k ≤ n`,
  including even `k`; only odd `k` is established (7.15).  *Correct:* for even `k` both vanish
  (N13-3).
* **N13-5 (D).** TeX line 1215: "By replacing `p` by `-p` if necessary … we can assume
  `a_m > 0`".  The claim `|η_k| = α_k` was derived for `p` and `η` depends on the sign of `a_m`
  (`μ = β_m ph(a_m)`); it must be re-derived for `-p` (all hypotheses are invariant).  The
  formalization proves `lemma7_5_of_pos` (with `a_m > 0`) from scratch and applies it to `p` or
  `-p`.
* **N13-6 (G, minor).** TeX lines 1261–1265 and 1484–1488: "`p` vanishes at the `n` zeros of
  `D_n(e^{iθ} z)` … Since `p` is nonzero and has degree at most `n`, `p = c D_n(e^{iθ} z)`".
  *Correct:* `q(z) = D_n(e^{iθ} z)` has degree `n` and the same `n` simple zeros, so
  `p - (p(z₀)/q(z₀)) q` (any `z₀` with `q(z₀) ≠ 0`, e.g. `z₀ = e^{-iθ}`) has `n + 1` zeros and
  degree `≤ n`, hence vanishes; `c ≠ 0` because `p ≠ 0`.
* **N13-7 (S)** (= C-12).  TeX lines 1469–1482: the `2n` sign changes of `σ_n` on `(0, 2π)` are
  listed, but only the `n` in `(0, π)` (`πj/(n+1)`, `1 ≤ j ≤ n`) are needed: they already give the
  `n` distinct zeros `e^{2i(πj/(n+1) - τ)}`.
* **N13-8 (S)** (= C-2).  TeX lines 1522–1525: `|a_j| = |a_{n-j}|` follows from `|a_j| = 1`
  (line 1506); the equality case of Lemma B.4 is not needed for it.  Moreover, with `|a_j| = 1`
  the mean of `E` is computed exactly: `(2π)⁻¹∫₀^{2π} |a_j + e^{iθ} conj(a_{n-j})| dθ = 4/π` for
  every `j` (equality case of Lemma B.4), so the chain (7.21) need not be revisited.
* **N13-9 (S).** TeX line 1557: "Choose `j` with `a_j ≠ 0`" — every `a_j` is unimodular; take
  `j = 0`.  The contradiction at line 1572 then uses `Q_{θ₀}(0) = c D_n(0) = c ≠ 0` (no
  coefficient comparison).
* **N13-10 (T, minor).** TeX lines 1602–1605: "Since `|a_j| = 1` for every `j`, and by rotation
  invariance of the `L¹` norm, `‖p‖ = ‖D_n‖`" — the relevant facts are `|e^{iγ}| = 1` and the
  rotation invariance; `|a_j| = 1` plays no role in the converse.
* **N13-11 (S).** TeX lines 1557–1558: `θ₀ ∈ [0, 2π)`; the formalization takes `θ₀ ∈ (0, 2π]`
  (`arg(-w) + π`), which is where `E = 0` is obtained from `eqOn_Ioc_of_ae_eq`.  Immaterial.

## 12. Requests

Exact forms used by the bridges of this module.  If an owner prefers another form, the bridge
proof changes, not the M13 statements.

**M01 (A).**
* `integral_realTrig_mul {σ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) (d ξ₀ ξ) :
  (2 * π)⁻¹ * ∫ t in 0..2π, realTrig d ξ₀ ξ t * σ t =
  ξ₀ * (fourierCoeffR σ 0).re + 2 * ∑ k ∈ Icc 1 d, (ξ k * conj (fourierCoeffR σ k)).re`.
* `fourierCoeffR_shift`, `norm_fourierCoeffR_le`, `coeff_conjRecip`, `l1Norm_C_mul`
  (`l1Norm (C a * p) = ‖a‖ * l1Norm p`), `l1Norm_neg`, `l1Norm_pos`, `l1Norm_comp_rotate` as in
  README §5.
* **New (small, generic):** `continuous_realTrig (d ξ₀ ξ) : Continuous (realTrig d ξ₀ ξ)`,
  `periodic_realTrig (d ξ₀ ξ) : Function.Periodic (realTrig d ξ₀ ξ) (2 * π)`,
  `im_fourierCoeffR_zero (σ) : (fourierCoeffR σ 0).im = 0`, and a `ph` API:
  `ph_zero : ph 0 = 0`, `norm_ph_le_one (z) : ‖ph z‖ ≤ 1`,
  `ph_ofReal_of_pos (hr : 0 < r) : ph (r : ℂ) = 1`, `mul_conj_ph (z) : z * conj (ph z) = ‖z‖`,
  and `conjRecip_C_mul (n a p) : conjRecip n (C a * p) = C (conj a) * conjRecip n p` (E needs it
  for `conjRecip_Qθ` too).  Fallback proofs are in §§5, 7 above; M13 does not declare these
  names (it declares `conjRecip_C_mul_eq_conj_mul`, to be replaced by A's lemma if provided).

**M03/M07 (B).**
* `opNorm_toeplitz_le_of_norm_le {d} {c a : ℕ → ℂ} (h : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ a k) :
  opNorm (toeplitz d c) ≤ opNorm (toeplitz d a)` (`ComplexOrder` encodes "`a k` real `≥ ‖c k‖`").
  Any equivalent form (`‖c k‖ ≤ (a k).re`, `(a k).im = 0`) is fine.
* `theorem4_2`, `lemmaB_3`, `lemma7_6` as pinned.

**M04/M05/M06 (C).**
* `lemmaB_2`, `lemma7_4` as pinned.
* `taylorCoeff_zero (f) : taylorCoeff f 0 = f 0`.
* The jet of a polynomial function: `hasJet_polynomial` (any form from which
  `taylorCoeff (fun z => ↑x + ∑ i ∈ Icc 1 N, v i * z ^ i) k = if k = 0 then ↑x else v k` for
  `k ≤ N` follows), `AnalyticAt.hasJet_taylorCoeff`, `HasJet.unique`.
* `analyticAt_tan {w : ℂ} (hw : Complex.cos w ≠ 0) : AnalyticAt ℂ Complex.tan w` (or the strip
  version of M05).

**M08 (D).**
* Lemma 4.5: `differentiableOn_herglotz (hσm) (hσ) : DifferentiableOn ℂ (herglotz σ) (ball 0 1)`;
  `taylorCoeff_herglotz (hσm) (hσ) (k) : taylorCoeff (herglotz σ) k =
  if k = 0 then fourierCoeffR σ 0 else 2 * fourierCoeffR σ k`; and
  `schurClass_tan_herglotz (hσm) (hσ) (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1) :
  SchurClass (fun z => Complex.tan (↑π / 4 * herglotz σ z))`.
* `lemma4_6 (hσm hσ h0 h1 hk) {μ : ℂ} {q : ℕ → ℂ} (hμ : ‖μ‖ ≤ (fourierCoeffR σ 0).re)
  (hq : ∀ k ∈ Icc 1 d, (‖q k‖ : ℂ) ≤ fourierCoeffR σ k) : ∀ k ≤ d,
  0 ≤ taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) k ∧
  (‖taylorCoeff (fun z => Complex.tan (↑π / 4 * (μ + 2 * ∑ k ∈ Icc 1 d, q k * z ^ k))) k‖ : ℂ) ≤
  taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) k` (D needs exactly this inside
  `lemma7_3`; a real `μ` is also fine).
* `lemma4_6_pos (hσm hσ h0 h1 hk) {k} (hkd : k ≤ d) (hpos : 0 < fourierCoeffR σ k) :
  0 < taylorCoeff (fun z => Complex.tan (↑π / 4 * herglotz σ z)) k` (hypotheses as in
  `lemma7_3`; NOTEBOOK N13-2).
* `lemma7_3`, `lemmaB_5` as pinned.

**M09 (E).**
* `measurable_sigmaEven`, `abs_sigmaEven_le_one`, `periodic_sigmaEven`; same for `sigmaOdd`;
  `sigmaOdd_add_pi (hn : Odd n) (R) (t) : sigmaOdd n R (t + π) = -sigmaOdd n R t`.
* `fourierCoeffR_sigmaEven (hR : IsRefPoly (2 * m) R) (hk : k ≤ m) :
  fourierCoeffR (sigmaEven m R) k = beta R (m + k)`;
  `fourierCoeffR_sigmaOdd (hR : IsRefPoly (2 * m + 1) R) (hk : k ≤ 2 * m + 1) :
  fourierCoeffR (sigmaOdd (2 * m + 1) R) k = if Even k then 0 else beta R (m + 1 + k / 2)` (or
  with `(2 * m + 1 + k) / 2`).
* `realTrig_centeredEven (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p) (t) :
  ((realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t : ℝ) : ℂ) =
  exp (-(↑m * ↑t * I)) * p.eval (exp (↑t * I))`;
  `realTrig_centeredOdd (hp : p.natDegree ≤ 2 * m + 1) (hpc : conjRecip (2 * m + 1) p = p) (t) :
  ((realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t : ℝ) : ℂ) =
  exp (-(↑(2 * m + 1) * ↑t * I)) * p.eval (exp (2 * ↑t * I))` (any equivalent coefficient
  function is fine), and their `L¹` identities (5.3) if provided.
* Optional: the weighted-sum identities used in Proposition 5.1 (then `sum_beta_dirichlet_even`
  and `sum_beta_dirichlet_odd` become one-liners).

**M10 (E).**
* `Qθ` (definition, already in the skeleton), `conjRecip_Qθ (hp : p.natDegree ≤ n) (θ) :
  conjRecip n (Qθ n p θ) = Qθ n p θ`, `natDegree_Qθ_le (hp) (θ) : (Qθ n p θ).natDegree ≤ n`,
  `coeff_Qθ`, `continuous_l1Norm_Qθ (n p) : Continuous fun θ => l1Norm (Qθ n p θ)` (no degree
  hypothesis needed), `lemma6_1`, `lemmaB_4`, `proposition5_1`, `theorem1_1_weighted`,
  `theorem1_1_eq` as pinned.

**Defs.lean.**  No change.

**Module layout.**  `Equality.lean` now additionally imports its four parts
`WeightedL1.Equality.{Common,Even,Odd,Corollary}` (README §3 allows the split; the original two
imports are kept).  Please acknowledge (the guide asks for imports to change only on request).

**Hypothesis lists of the D-bridges.**  `taylorCoeff_tanHerglotz_pos` carries `h0 h1 hk` exactly
as `lemma7_3`; mathematically only `h0` (and `hk`) are needed (`σ̂(0) ≤ 1` holds automatically).
If D's final `lemma4_6_pos` does not take `h1`, drop `h1` from this wrapper at the review stage
(all callers have it), otherwise the unused-hypothesis linter fires on a frozen statement.  Same
remark for `alpha_eta_of_equality` (its hypotheses are exactly those of the pinned `lemma7_3`,
so they are all used).

**Tau Ceti.**  Nothing relevant found at `v4.36.0` (`TauCeti/Analysis/Polynomial/*`,
`…/Trigonometric/*`, `…/Fourier/*`); no vendoring requested.

## 13. Verified assembly snippets

The following Lean compiled against the scaffold (other owners' pinned lemmas stubbed with
`sorry`; `l1Norm_neg'` / `opNorm_toeplitz_le_of_norm_le'` / `sigmaOdd_add_pi'` stand for the
requested M01/M03/M09 lemmas).  Implementers may start from it.

```lean
-- norm_eq_of_opNorm_toeplitz
  have h1 : opNorm (toeplitz d η) ≤ opNorm (toeplitz d α) := opNorm_toeplitz_le_of_norm_le' hle
  have h2 : opNorm (toeplitz d α) = opNorm (toeplitz d η) := le_antisymm (hα.trans hη.ge) h1
  have := lemmaB_3 (A := toeplitz d α) (B := toeplitz d η)
    (fun i j hji => by
      simp only [toeplitz, Matrix.of_apply, Fin.le_def.mp hji, ite_true]
      exact hpos _ (by have := i.is_le; omega))
    (fun i j hij => by simp [toeplitz, not_le.mpr hij])
    (fun i j hij => by simp [toeplitz, not_le.mpr hij])
    (fun i j hji => by
      simp only [toeplitz, Matrix.of_apply, Fin.le_def.mp hji, ite_true]
      exact hle _ (by have := i.is_le; omega)) h2 ⟨k, by omega⟩ 0 (Fin.zero_le _)
  simpa [toeplitz] using this

-- norm_eq_of_opNorm_toeplitz_odd
  rw [lemma7_6 hη0] at hη
  rw [lemma7_6 hα0] at hα
  exact norm_eq_of_opNorm_toeplitz (α := fun k => α (2 * k + 1)) (η := fun k => η (2 * k + 1))
    hpos hle hη hα hj

-- alpha_eta_of_equality, items 1 and 2
  lemma7_3 hσm hσ h0 h1 hk ξ₀ ξ hT heq
  (theorem4_2 d _).mp ⟨tanHerglotz σ, hG, fun _ _ => rfl⟩

-- even_norm_eta_eq_alpha (after the facts hσm hσ h0 h1 hk' heq')
  obtain ⟨hη, hα, hle⟩ := alpha_eta_of_equality hσm hσ h0 h1 hk' _ _
    (even_exists_realTrig_ne_zero hp0 hp hpc) heq'
  exact norm_eq_of_opNorm_toeplitz (fun j hj => taylorCoeff_tanHerglotz_pos hσm hσ h0 h1 hk' hj
    (fourierCoeffR_sigmaEven_dirichlet_pos hj)) hle hη hα hk
  -- where heq' is proved by
  --   rw [even_integral_abs_realTrig hp hpc, heq, sum_beta_dirichlet_even hpc]

-- even_phase: the call of lemma7_4 (hx0 hx hxB proved separately; huv hv1 hpar as in §8.7)
  obtain ⟨θ, hθ⟩ := lemma7_4 (N := m)
    (x := π / 4 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re)
    (u := fun i => (π : ℂ) / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) i *
      ph (p.coeff (m + i))))
    (v := fun i => π / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) i).re)
    hx0 hx huv hv1 hpar (by
      intro k hk
      rw [← tanTrigPhase_eq (d := m) (ξ := fun i => p.coeff (m + i)) hxB,
        ← taylorCoeff_tanHerglotz_eq hσm hσ hk' rfl (Finset.mem_Icc.mp hk).2]
      exact even_norm_eta_eq_alpha hm hp0 hp hpc heq (Finset.mem_Icc.mp hk).2)

-- even_roots, the jump step (j = i + 1, hi : i < 2 * m, hint from integral_realTrig_mul_shift_eq)
  have hz := realTrig_eq_zero_of_jump hσm hσp hσ hint (by positivity) (neg_one_pow_eq_or ℝ i)
    (sigmaEven_dirichlet_jump hi).1 (sigmaEven_dirichlet_jump hi).2
  have := even_realTrig_eq hp hpc (2 * π * (i + 1) / (2 * m + 1) - θ)
  rw [hz, Complex.ofReal_zero] at this
  have h2 := (mul_eq_zero.mp this.symm).resolve_left (Complex.exp_ne_zero _)
  convert h2 using 4
  push_cast
  ring

-- odd_norm_eta_eq_alpha (after the facts; h00 : σ̂(0) = 0)
  obtain ⟨hη, hα, hle⟩ := alpha_eta_of_equality hσm hσ h0 h1 hk' _ _
    (odd_exists_realTrig_ne_zero hp0 hp hpc) heq'
  have hα0 : ∀ j ≤ m,
      taylorCoeff (tanHerglotz (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1)))) (2 * j) = 0 :=
    fun j _ => taylorCoeff_eq_zero_of_odd (tanHerglotz_neg (sigmaOdd_add_pi' m _))
      (even_two_mul j)
  have hη0 : ∀ j ≤ m, taylorCoeff (tanTrigPhase (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1)))
      (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2))) (2 * j) = 0 :=
    fun j _ => taylorCoeff_eq_zero_of_odd (tanTrigPhase_neg (by simp [h00]) (fun k hk hke => by
      rw [fourierCoeffR_sigmaOdd_dirichlet (Finset.mem_Icc.mp hk).2, ite_eq_left hke, zero_mul]))
      (even_two_mul j)
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨j, rfl⟩ := he
    have : j ≤ m := by omega
    rw [← two_mul, hα0 j this, hη0 j this]; simp
  · obtain ⟨j, rfl⟩ := ho
    exact norm_eq_of_opNorm_toeplitz_odd hα0 hη0
      (fun j hj => taylorCoeff_tanHerglotz_pos hσm hσ h0 h1 hk' (by omega)
        (fourierCoeffR_sigmaOdd_dirichlet_odd_pos hj))
      (fun j hj => hle _ (by omega)) hη hα (by omega)
  -- where heq' : … = (σ̂ 0).re * |(0 : ℝ)| + 2 * ∑ … * ‖(fun i => …) k‖ is proved by
  --   rw [odd_integral_abs_realTrig hp hpc, heq, sum_beta_dirichlet_odd hpc]; simp

-- lemma7_5_of_pos
  obtain ⟨θ, hθ⟩ := even_phase hm hp0 hp hpc heq hpos
  obtain ⟨c, hc, h⟩ := exists_eq_const_mul_dirichlet hp0 hp θ
    (fun j hj => even_roots hp hpc heq hpos.le hθ hj)
  exact ⟨c, hc, θ, h⟩

-- lemma7_5
  have hre : (p.coeff m).im = 0 := by
    have := coeff_eq_conj_of_conjRecip_eq hpc (j := m) (by omega)
    rw [show 2 * m - m = m by omega] at this
    exact Complex.conj_eq_iff_im.mp this.symm
  rcases lt_trichotomy (p.coeff m).re 0 with h | h | h
  · have hpc' : conjRecip (2 * m) (-p) = -p := by
      have := conjRecip_C_mul_eq_conj_mul (2 * m) (-1) p
      simpa [hpc] using this
    obtain ⟨c, hc, θ, hθ⟩ := lemma7_5_of_pos hm (neg_ne_zero.mpr hp0)
      (by rwa [Polynomial.natDegree_neg]) hpc' (by simpa [l1Norm_neg'] using heq)
      (by simpa using h)
    refine ⟨-c, neg_ne_zero.mpr hc, θ, fun z => ?_⟩
    have := hθ z
    simp only [Polynomial.eval_neg] at this
    linear_combination -this
  · exact absurd (Complex.ext h hre) (even_coeff_ne_zero hm hp0 hp hpc heq)
  · exact lemma7_5_of_pos hm hp0 hp hpc heq h

-- lemma7_7
  obtain ⟨τ, hτ⟩ := odd_phase hp0 hp hpc heq
  obtain ⟨c, hc, h⟩ := exists_eq_const_mul_dirichlet hp0 hp (2 * τ)
    (fun j hj => odd_roots hp hpc heq hτ hj)
  exact ⟨c, hc, 2 * τ, h⟩

-- eq_const_mul_dirichlet_of_conjRecip
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact lemma7_5 (by omega) hp0 hp hpc heq
  · exact lemma7_7 hp0 hp hpc heq

-- integral_defect_eq_zero (hc, hcj: continuity of θ ↦ l1Norm (Qθ n p θ), θ ↦ ‖coeff_j‖)
  have hs : Continuous fun θ : ℝ => ∑ j ∈ Finset.range (n + 1),
      (beta (dirichlet n) j).re * ‖(Qθ n p θ).coeff j‖ :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (hcj j)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun j θ => (beta (dirichlet n) j).re *
      ‖(Qθ n p θ).coeff j‖) (fun j _ => (continuous_const.mul (hcj j)).intervalIntegrable _ _),
    integral_l1Norm_Qθ hp]
  simp_rw [intervalIntegral.integral_const_mul]
  have hI : ∀ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re *
      ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).coeff j‖ =
        4 * ((beta (dirichlet n) j).re * ‖p.coeff j‖) := by
    intro j hj
    have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [integral_norm_coeff_Qθ hjn (h1 j hjn) (h1 _ (Nat.sub_le _ _)), h1 j hjn]; ring
  rw [Finset.sum_congr rfl hI, ← Finset.mul_sum, ← heq, sub_self]

-- defect_eq_zero
  sub_eq_zero.mp (continuous_eq_zero_of_intervalIntegral_eq_zero (continuous_defect n p)
    (defect_nonneg hp) (integral_defect_eq_zero hp h1 heq) hθ)

-- corollary1_2_eq_iff
  constructor
  · intro h
    obtain ⟨h1, heq⟩ := norm_coeff_eq_one_of_l1Norm_eq hp ha h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact corollary1_2_forward_zero hp (h1 0 le_rfl)
    · exact corollary1_2_forward_of_pos hn hp h1 heq
  · rintro ⟨γ, τ, h⟩
    exact l1Norm_eq_of_eval_eq_rotate h

-- corollary1_2_unique
  constructor
  · intro h
    obtain ⟨γ, τ, hz⟩ := (corollary1_2_eq_iff hp ha).mp h
    exact eq_dirichlet_of_eval_eq hn hz h0 h1
  · rintro rfl; rfl
```

## 14. Lean statements

Verbatim copies of the scaffold files (statements with `sorry`).

### `WeightedL1/Equality.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Dirichlet
public import WeightedL1.Rigidity
public import WeightedL1.Equality.Common
public import WeightedL1.Equality.Even
public import WeightedL1.Equality.Odd
public import WeightedL1.Equality.Corollary

/-!
# M13. The equality cases

Lemmas 7.5 and 7.7 and Corollary 1.2 (blueprint M13).  The module is split into
`Equality/Common.lean` (shared tools), `Equality/Even.lean` (Lemma 7.5), `Equality/Odd.lean`
(Lemma 7.7) and `Equality/Corollary.lean` (Corollary 1.2).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1


end WL1
```

### `WeightedL1/Equality/Common.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Dirichlet
public import WeightedL1.Rigidity

/-!
# M13, part 1. Common tools for the equality cases

Tools shared by the proofs of Lemma 7.5 (even degree) and Lemma 7.7 (odd degree)
(blueprint M13, §§1–5):

* the functions `G = tan(π H_*/4)` (`tanHerglotz`) and `b = tan(π h/4)` of Lemma 7.3
  (`tanTrigPhase`), whose Taylor coefficients are the `α_k` and `η_k` of the paper;
* odd functions have vanishing even Taylor coefficients (`taylorCoeff_eq_zero_of_odd`), and the
  oddness of `G` and `b` in the odd case (`tanHerglotz_neg`, `tanTrigPhase_neg`);
* the Toeplitz rigidity step `‖T_d(η)‖ = 1 ≥ ‖T_d(α)‖ ⇒ |η_k| = α_k`
  (`norm_eq_of_opNorm_toeplitz`, `norm_eq_of_opNorm_toeplitz_odd`);
* bridges to Lemmas 4.5, 4.6, 7.3 and B.2 (`alpha_eta_of_equality`,
  `taylorCoeff_tanHerglotz_pos`, `taylorCoeff_tanHerglotz_eq`, `tanTrigPhase_eq`);
* from the phases to the zeros of `T` (`integral_realTrig_mul_shift_eq`,
  `realTrig_eq_zero_of_jump`, using Lemma B.5);
* from `n` zeros to `p = c D_n(e^{iθ} z)` (`exists_eq_const_mul_dirichlet`).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### §1. The functions `G` and `b` -/

/-- The Schur function `G = tan(π H_* / 4)` of (4.7), `H_* = herglotz σ`; its Taylor coefficients
are the `α_k` of Lemma 4.6. -/
def tanHerglotz (σ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.tan (↑π / 4 * herglotz σ z)

/-- The function `b = tan(π h / 4)` of Lemma 7.3, `h = μ + 2 ∑_{k=1}^d q_k z^k`,
`μ = σ̂(0) ph(ξ₀)`, `q_k = σ̂(k) ph(ξ_k)`; its Taylor coefficients are the `η_k`.  The body is the
function of the statement of `lemma7_3`, verbatim. -/
def tanTrigPhase (σ : ℝ → ℝ) (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) (z : ℂ) : ℂ :=
  Complex.tan (↑π / 4 * (fourierCoeffR σ 0 * ph ξ₀ +
    2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * ph (ξ k) * z ^ k))

/-! ### §2. Odd functions -/

/-- An odd function has vanishing even Taylor coefficients at `0`. -/
theorem taylorCoeff_eq_zero_of_odd {f : ℂ → ℂ} (hf : ∀ z, f (-z) = -f z) {k : ℕ}
    (hk : Even k) : taylorCoeff f k = 0 := by
  sorry

/-- If `σ(t + π) = -σ(t)`, then the Herglotz integral `H_*` of `σ` is odd (TeX line 1403). -/
theorem herglotz_neg {σ : ℝ → ℝ} (hanti : ∀ t, σ (t + π) = -σ t) (z : ℂ) :
    herglotz σ (-z) = -herglotz σ z := by
  sorry

/-- If `σ(t + π) = -σ(t)`, then `G = tan(π H_*/4)` is odd. -/
theorem tanHerglotz_neg {σ : ℝ → ℝ} (hanti : ∀ t, σ (t + π) = -σ t) (z : ℂ) :
    tanHerglotz σ (-z) = -tanHerglotz σ z := by
  sorry

/-- If `μ = 0` and `q_k = 0` for even `k`, then `b` is odd (TeX line 1413). -/
theorem tanTrigPhase_neg {σ : ℝ → ℝ} {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    (h0 : fourierCoeffR σ 0 * ph ξ₀ = 0)
    (hev : ∀ k ∈ Finset.Icc 1 d, Even k → fourierCoeffR σ k * ph (ξ k) = 0) (z : ℂ) :
    tanTrigPhase σ d ξ₀ ξ (-z) = -tanTrigPhase σ d ξ₀ ξ z := by
  sorry

/-! ### §3. Toeplitz rigidity -/

/-- If `|η_k| ≤ α_k`, `α_k > 0` (`k ≤ d`), `‖T_d(η)‖ = 1` and `‖T_d(α)‖ ≤ 1`, then `|η_k| = α_k`
(TeX lines 1206–1213: domination and Lemma B.3). -/
theorem norm_eq_of_opNorm_toeplitz {d : ℕ} {α η : ℕ → ℂ} (hpos : ∀ k ≤ d, 0 < α k)
    (hle : ∀ k ≤ d, (‖η k‖ : ℂ) ≤ α k) (hη : opNorm (toeplitz d η) = 1)
    (hα : opNorm (toeplitz d α) ≤ 1) {k : ℕ} (hk : k ≤ d) : (‖η k‖ : ℂ) = α k := by
  sorry

/-- The odd version (TeX lines 1423–1434: Lemma 7.6, domination and Lemma B.3): if the even
coefficients of `α` and `η` vanish, `|η_{2j+1}| ≤ α_{2j+1}`, `α_{2j+1} > 0` (`j ≤ m`),
`‖T_{2m+1}(η)‖ = 1` and `‖T_{2m+1}(α)‖ ≤ 1`, then `|η_{2j+1}| = α_{2j+1}`. -/
theorem norm_eq_of_opNorm_toeplitz_odd {m : ℕ} {α η : ℕ → ℂ}
    (hα0 : ∀ j ≤ m, α (2 * j) = 0) (hη0 : ∀ j ≤ m, η (2 * j) = 0)
    (hpos : ∀ j ≤ m, 0 < α (2 * j + 1))
    (hle : ∀ j ≤ m, (‖η (2 * j + 1)‖ : ℂ) ≤ α (2 * j + 1))
    (hη : opNorm (toeplitz (2 * m + 1) η) = 1) (hα : opNorm (toeplitz (2 * m + 1) α) ≤ 1)
    {j : ℕ} (hj : j ≤ m) : (‖η (2 * j + 1)‖ : ℂ) = α (2 * j + 1) := by
  sorry

/-! ### §4. Bridges to §4 and Lemma 7.3 -/

/-- Lemmas 4.5, 4.6, 7.3 and Theorem 4.2 in the form used by Lemmas 7.5 and 7.7: under the
hypotheses of Lemma 7.3, `‖T_d(η)‖ = 1`, `‖T_d(α)‖ ≤ 1` and `|η_k| ≤ α_k` for `k ≤ d`. -/
theorem alpha_eta_of_equality {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ) (ξ : ℕ → ℂ)
    (hT : ∃ t, realTrig d ξ₀ ξ t ≠ 0)
    (heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| =
      (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖) :
    opNorm (toeplitz d (taylorCoeff (tanTrigPhase σ d ξ₀ ξ))) = 1 ∧
      opNorm (toeplitz d (taylorCoeff (tanHerglotz σ))) ≤ 1 ∧
      ∀ k ≤ d, (‖taylorCoeff (tanTrigPhase σ d ξ₀ ξ) k‖ : ℂ) ≤ taylorCoeff (tanHerglotz σ) k := by
  sorry

/-- Positivity of the Taylor coefficients of `G` (`lemma4_6_pos`; TeX lines 1197 and 1430, a gap
of the paper): `α_k > 0` whenever `σ̂(k) > 0`, `k ≤ d`. -/
theorem taylorCoeff_tanHerglotz_pos {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {d : ℕ} (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) {k : ℕ} (hkd : k ≤ d)
    (hpos : 0 < fourierCoeffR σ k) : 0 < taylorCoeff (tanHerglotz σ) k := by
  sorry

/-- Taylor coefficients of the polynomial function `x + ∑_{i=1}^N c_i z^i`. -/
private theorem taylorCoeff_const_add_sum_pow (x : ℂ) (c : ℕ → ℂ) {N k : ℕ} (hk : k ≤ N) :
    taylorCoeff (fun z => x + ∑ i ∈ Finset.Icc 1 N, c i * z ^ i) k = if k = 0 then x else c k := by
  sorry

/-- `tan` is analytic at real points of `(-π/2, π/2)`. -/
private theorem analyticAt_tan_ofReal {x : ℝ} (hx : |x| < π / 2) :
    AnalyticAt ℂ Complex.tan (x : ℂ) := by
  sorry

/-- The Taylor coefficients of `π H_* / 4` (Lemma 4.5; **bridge** to M08): `π σ̂(0)/4` and
`π σ̂(k)/2` for `k ≥ 1`. -/
theorem taylorCoeff_mul_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    (k : ℕ) :
    taylorCoeff (fun z => ↑π / 4 * herglotz σ z) k =
      if k = 0 then ↑π / 4 * fourierCoeffR σ 0 else ↑π / 2 * fourierCoeffR σ k := by
  sorry

/-- Truncation (TeX lines 1221–1224 and 1442–1445, via Lemma B.2): for `k ≤ N`, `α_k` is the
`k`-th Taylor coefficient of `tan(x + ∑_{i=1}^N v_i z^i)`, `x = π σ̂(0)/4`, `v_i = π σ̂(i)/2`. -/
theorem taylorCoeff_tanHerglotz_eq {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {N : ℕ} (hk : ∀ k ∈ Finset.Icc 1 N, 0 ≤ fourierCoeffR σ k) {x : ℝ}
    (hx : π / 4 * (fourierCoeffR σ 0).re = x) {k : ℕ} (hkN : k ≤ N) :
    taylorCoeff (tanHerglotz σ) k =
      taylorCoeff (fun z => Complex.tan ((x : ℂ) +
        ∑ i ∈ Finset.Icc 1 N, ((π / 2 * (fourierCoeffR σ i).re : ℝ) : ℂ) * z ^ i)) k := by
  sorry

/-- `b` in the form `tan(x + ∑_{i=1}^d u_i z^i)` of Lemma 7.4, `u_i = π q_i / 2`, when
`π μ / 4 = x` is real. -/
theorem tanTrigPhase_eq {σ : ℝ → ℝ} {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ} {x : ℝ}
    (hx : (π : ℂ) / 4 * (fourierCoeffR σ 0 * ph ξ₀) = x) :
    tanTrigPhase σ d ξ₀ ξ = fun z => Complex.tan ((x : ℂ) +
      ∑ i ∈ Finset.Icc 1 d, (π / 2 * (fourierCoeffR σ i * ph (ξ i))) * z ^ i) := by
  sorry

/-! ### §5. From the phases to the zeros -/

/-- If `s` is real and `s ph(ξ) = s e`, then `Re(ξ conj(e s)) = Re(s) |ξ|`. -/
private theorem re_mul_conj_of_phase {ξ s e : ℂ} (hs : s.im = 0) (h : s * ph ξ = s * e) :
    (ξ * conj (e * s)).re = s.re * ‖ξ‖ := by
  sorry

/-- The computation (7.12) / (7.16) (TeX lines 1234–1247 and 1455–1463): if the phases of the
`ξ_k` are `e^{ikθ}` (where `σ̂(k) ≠ 0`), `ξ₀ ≥ 0` and `T = realTrig d ξ₀ ξ` attains equality,
then `∫ T(t) σ(t + θ) dt = ∫ |T|`. -/
theorem integral_realTrig_mul_shift_eq {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσp : Function.Periodic σ (2 * π)) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    (hξ₀ : 0 ≤ ξ₀) (hreal : ∀ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).im = 0) {θ : ℝ}
    (hphase : ∀ k ∈ Finset.Icc 1 d,
      fourierCoeffR σ k * ph (ξ k) = fourierCoeffR σ k * exp ((k : ℂ) * θ * I))
    (heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| =
      (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖) :
    ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * σ (t + θ) =
      ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  sorry

/-- Lemma B.5 for `g(t) = σ(t + θ)`: if `∫ T g = ∫ |T|` and `σ` jumps between `±1` at `s`, then
`T(s - θ) = 0` (TeX lines 1257 and 1477). -/
theorem realTrig_eq_zero_of_jump {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσp : Function.Periodic σ (2 * π)) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    {θ : ℝ} (hint : ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * σ (t + θ) =
      ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t|)
    {s δ ε : ℝ} (hδ : 0 < δ) (hε : ε = 1 ∨ ε = -1)
    (hleft : ∀ t ∈ Set.Ioo (s - δ) s, σ t = ε) (hright : ∀ t ∈ Set.Ioo s (s + δ), σ t = -ε) :
    realTrig d ξ₀ ξ (s - θ) = 0 := by
  sorry

/-! ### §6. From the zeros to the rotated Dirichlet kernel -/

/-- A nonzero `p` of degree at most `n` vanishing at `e^{i(2πj/(n+1) - θ)}`, `1 ≤ j ≤ n` (the
zeros of `D_n(e^{iθ} z)`), is `c D_n(e^{iθ} z)` with `c ≠ 0` (TeX lines 1261–1265 and
1484–1488). -/
theorem exists_eq_const_mul_dirichlet {n : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ n)
    (θ : ℝ) (hroot : ∀ j ∈ Finset.Icc 1 n,
      p.eval (exp (((2 * π * j / (n + 1) - θ : ℝ) : ℂ) * I)) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, p.eval z = c * (dirichlet n).eval (exp ((θ : ℂ) * I) * z) := by
  sorry

/-! ### §7. Conjugate reciprocal polynomials -/

/-- The coefficients of a conjugate reciprocal `p`: `a_j = conj(a_{n-j})` for `j ≤ n`. -/
theorem coeff_eq_conj_of_conjRecip_eq {n : ℕ} {p : ℂ[X]} (hpc : conjRecip n p = p) {j : ℕ}
    (hj : j ≤ n) : p.coeff j = conj (p.coeff (n - j)) := by
  sorry

/-- `|a_{n-j}| = |a_j|` for a conjugate reciprocal `p` and `j ≤ n`. -/
theorem norm_coeff_sub_of_conjRecip_eq {n : ℕ} {p : ℂ[X]} (hpc : conjRecip n p = p) {j : ℕ}
    (hj : j ≤ n) : ‖p.coeff (n - j)‖ = ‖p.coeff j‖ := by
  sorry

/-- `(a p)^* = conj(a) p^*`. -/
theorem conjRecip_C_mul_eq_conj_mul (n : ℕ) (a : ℂ) (p : ℂ[X]) :
    conjRecip n (C a * p) = C (conj a) * conjRecip n p := by
  sorry

end WL1
```

### `WeightedL1/Equality/Even.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Equality.Common

/-!
# M13, part 2. The even case: Lemma 7.5

Equality in Proposition 5.1 for `R = D_{2m}`, `m ≥ 1`, and a conjugate reciprocal `p` forces
`p = c D_{2m}(e^{iθ} z)` (blueprint M13, §8).  Throughout, `σ = sigmaEven m (dirichlet (2 * m))`
is the sign `σ_*` of (4.2), `ξ₀ = Re a_m`, `ξ_k = a_{m+k}` and `T = realTrig m ξ₀ ξ` is the
centred trigonometric polynomial (2.1) `e^{-imt} p(e^{it})`.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The sign `σ_*` of `D_{2m}` -/

/-- `σ̂_*(k) = β_{m+k}(D_{2m})` for `0 ≤ k ≤ m` ((4.3) with `R = D_{2m}`). -/
theorem fourierCoeffR_sigmaEven_dirichlet {m k : ℕ} (hk : k ≤ m) :
    fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k = beta (dirichlet (2 * m)) (m + k) := by
  sorry

/-- `σ̂_*(k) > 0` for `0 ≤ k ≤ m` (Lemma 7.1; TeX line 1192). -/
theorem fourierCoeffR_sigmaEven_dirichlet_pos {m k : ℕ} (hk : k ≤ m) :
    0 < fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k := by
  sorry

/-- `σ̂_*(0) = 1/(2m+1) < 1` for `m ≥ 1` (TeX line 1192). -/
theorem fourierCoeffR_sigmaEven_dirichlet_lt_one {m : ℕ} (hm : 1 ≤ m) :
    fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0 < 1 := by
  sorry

/-! ### The centred polynomial `T` -/

/-- A sum over `0 ≤ j ≤ 2m` of a function symmetric about `m`:
`∑_{j=0}^{2m} f_j = f_m + 2 ∑_{k=1}^m f_{m+k}`. -/
private theorem sum_range_two_mul_add_one_of_symm {m : ℕ} (f : ℕ → ℝ)
    (hf : ∀ j ≤ 2 * m, f (2 * m - j) = f j) :
    ∑ j ∈ Finset.range (2 * m + 1), f j = f m + 2 * ∑ k ∈ Finset.Icc 1 m, f (m + k) := by
  sorry

/-- The weighted sum of Proposition 5.1 in centred form (TeX lines 1182–1185):
`∑_j β_j |a_j| = σ̂_*(0)|a_m| + 2 ∑_{k=1}^m σ̂_*(k)|a_{m+k}|`. -/
theorem sum_beta_dirichlet_even {m : ℕ} {p : ℂ[X]} (hpc : conjRecip (2 * m) p = p) :
    ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖ =
      (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re * |(p.coeff m).re| +
        2 * ∑ k ∈ Finset.Icc 1 m,
          (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).re * ‖p.coeff (m + k)‖ := by
  sorry

/-- `T(t) = e^{-imt} p(e^{it})` (2.1). -/
theorem even_realTrig_eq {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) (t : ℝ) :
    ((realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t : ℝ) : ℂ) =
      exp (-((m : ℂ) * t * I)) * p.eval (exp ((t : ℂ) * I)) := by
  sorry

/-- `‖T‖_{L¹} = ‖p‖_{L¹}` (2.2). -/
theorem even_integral_abs_realTrig {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t| =
      l1Norm p := by
  sorry

/-- `T` is not identically zero when `p ≠ 0` (needed for Lemma 7.3; implicit in the paper). -/
theorem even_exists_realTrig_ne_zero {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p) :
    ∃ t, realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t ≠ 0 := by
  sorry

/-! ### The proof of Lemma 7.5 -/

/-- The claim `|η_k| = α_k`, `0 ≤ k ≤ m` (7.10) (TeX lines 1206–1213). -/
theorem even_norm_eta_eq_alpha {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    {k : ℕ} (hk : k ≤ m) :
    (‖taylorCoeff (tanTrigPhase (sigmaEven m (dirichlet (2 * m))) m (p.coeff m).re
        (fun i => p.coeff (m + i))) k‖ : ℂ) =
      taylorCoeff (tanHerglotz (sigmaEven m (dirichlet (2 * m)))) k := by
  sorry

/-- `a_m ≠ 0` (TeX line 1215). -/
theorem even_coeff_ne_zero {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖) :
    p.coeff m ≠ 0 := by
  sorry

/-- The phases (7.11) (TeX lines 1217–1232): if moreover `a_m > 0`, then
`σ̂_*(k) ph(a_{m+k}) = σ̂_*(k) e^{ikθ}`, `1 ≤ k ≤ m`, for some `θ` (Lemma 7.4). -/
theorem even_phase {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    (hpos : 0 < (p.coeff m).re) :
    ∃ θ : ℝ, ∀ k ∈ Finset.Icc 1 m,
      fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * ph (p.coeff (m + k)) =
        fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * exp ((k : ℂ) * θ * I) := by
  sorry

/-- The zeros (TeX lines 1234–1260): with the phases of `even_phase`, `p` vanishes at
`e^{i(2πj/(2m+1) - θ)}`, `1 ≤ j ≤ 2m`. -/
theorem even_roots {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    (hpos : 0 ≤ (p.coeff m).re) {θ : ℝ}
    (hθ : ∀ k ∈ Finset.Icc 1 m,
      fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * ph (p.coeff (m + k)) =
        fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * exp ((k : ℂ) * θ * I))
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (2 * m)) :
    p.eval (exp (((2 * π * j / ((2 * m : ℕ) + 1) - θ : ℝ) : ℂ) * I)) = 0 := by
  sorry

/-- Lemma 7.5 when `a_m > 0` (the paper's normalization, TeX line 1215). -/
theorem lemma7_5_of_pos {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    (hpos : 0 < (p.coeff m).re) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m)).eval (exp (↑θ * I) * z) := by
  sorry

/-- **Lemma 7.5** (p. 17): a nonzero conjugate reciprocal `p` of degree at most `2m`, `m ≥ 1`,
attaining equality in Proposition 5.1 for `R = D_{2m}` is `c D_{2m}(e^{iθ} z)`, `c ≠ 0`. -/
theorem lemma7_5 {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m)).eval (exp (↑θ * I) * z) := by sorry

end WL1
```

### `WeightedL1/Equality/Odd.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Equality.Common

/-!
# M13, part 3. The odd case: Lemma 7.7

Equality in Proposition 5.1 for `R = D_n`, `n = 2m + 1`, and a conjugate reciprocal `p` forces
`p = c D_n(e^{iθ} z)` (blueprint M13, §9).  Throughout, `σ = sigmaOdd (2 * m + 1)
(dirichlet (2 * m + 1))` is the sign `σ_n` of (5.4), `ξ_k = a_{m+1+⌊k/2⌋}` for odd `k` and
`ξ_k = 0` for even `k` (so that `ξ_{2ℓ+1} = a_{m+1+ℓ}`), and `T = realTrig (2 * m + 1) 0 ξ` is
`V(t) = e^{-int} p(e^{2it})` of (5.2).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### The sign `σ_n` of `D_n` -/

/-- `σ̂_n(k) = β_{(n+k)/2}(D_n)` for odd `k ≤ n` and `0` for even `k ≤ n` ((5.6) with
`R = D_n`, `(n + k)/2 = m + 1 + ⌊k/2⌋`). -/
theorem fourierCoeffR_sigmaOdd_dirichlet {m k : ℕ} (hk : k ≤ 2 * m + 1) :
    fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k =
      if Even k then 0 else beta (dirichlet (2 * m + 1)) (m + 1 + k / 2) := by
  sorry

/-- `σ̂_n(k) ≥ 0` for `0 ≤ k ≤ n`. -/
theorem fourierCoeffR_sigmaOdd_dirichlet_nonneg {m k : ℕ} (hk : k ≤ 2 * m + 1) :
    0 ≤ fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k := by
  sorry

/-- `σ̂_n(2ℓ+1) = β_{m+1+ℓ}(D_n) > 0` for `ℓ ≤ m`. -/
theorem fourierCoeffR_sigmaOdd_dirichlet_odd_pos {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    0 < fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) ((2 * ℓ + 1 : ℕ) : ℤ) := by
  sorry

/-! ### The polynomial `T = V` -/

/-- A sum over `0 ≤ j ≤ 2m+1` of a function symmetric about `m + 1/2`:
`∑_{j=0}^{2m+1} f_j = 2 ∑_{ℓ=0}^m f_{m+1+ℓ}`. -/
private theorem sum_range_two_mul_add_two_of_symm {m : ℕ} (f : ℕ → ℝ)
    (hf : ∀ j ≤ 2 * m + 1, f (2 * m + 1 - j) = f j) :
    ∑ j ∈ Finset.range (2 * m + 2), f j = 2 * ∑ ℓ ∈ Finset.range (m + 1), f (m + 1 + ℓ) := by
  sorry

/-- A sum over `1 ≤ k ≤ 2m+1` of a function vanishing at even `k` is the sum over `k = 2ℓ+1`. -/
private theorem sum_Icc_eq_sum_odd {m : ℕ} (g : ℕ → ℝ) (hg : ∀ k, Even k → g k = 0) :
    ∑ k ∈ Finset.Icc 1 (2 * m + 1), g k = ∑ ℓ ∈ Finset.range (m + 1), g (2 * ℓ + 1) := by
  sorry

/-- The weighted sum of Proposition 5.1 in the odd centred form (TeX lines 1418–1421):
`∑_j β_j |a_j| = 2 ∑_{k=1}^n σ̂_n(k) |ξ_k|`. -/
theorem sum_beta_dirichlet_odd {m : ℕ} {p : ℂ[X]} (hpc : conjRecip (2 * m + 1) p = p) :
    ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖ =
      2 * ∑ k ∈ Finset.Icc 1 (2 * m + 1),
        (fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k).re *
          ‖if Even k then 0 else p.coeff (m + 1 + k / 2)‖ := by
  sorry

/-- `T(t) = e^{-int} p(e^{2it})` (5.2). -/
theorem odd_realTrig_eq {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p) (t : ℝ) :
    ((realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t : ℝ) :
        ℂ) =
      exp (-(((2 * m + 1 : ℕ) : ℂ) * t * I)) * p.eval (exp (2 * (t : ℂ) * I)) := by
  sorry

/-- `‖T‖_{L¹} = ‖p‖_{L¹}` (5.3). -/
theorem odd_integral_abs_realTrig {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        |realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t| =
      l1Norm p := by
  sorry

/-- `T` is not identically zero when `p ≠ 0` (needed for Lemma 7.3; implicit in the paper). -/
theorem odd_exists_realTrig_ne_zero {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m + 1) (hpc : conjRecip (2 * m + 1) p = p) :
    ∃ t, realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t ≠ 0 := by
  sorry

/-! ### The proof of Lemma 7.7 -/

/-- The claim `|η_k| = α_k`, `1 ≤ k ≤ n` (7.15) (TeX lines 1418–1434), and also for even `k`
(both sides vanish), as needed by Lemma 7.4. -/
theorem odd_norm_eta_eq_alpha {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m + 1) (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖)
    {k : ℕ} (hk : k ≤ 2 * m + 1) :
    (‖taylorCoeff (tanTrigPhase (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) (2 * m + 1) 0
        (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2))) k‖ : ℂ) =
      taylorCoeff (tanHerglotz (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1)))) k := by
  sorry

/-- The phases (7.16) (TeX lines 1436–1453): `σ̂_n(k) ph(ξ_k) = σ̂_n(k) e^{ikτ}`, `1 ≤ k ≤ n`,
for some `τ` (Lemma 7.4 with `x = 0`). -/
theorem odd_phase {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖) :
    ∃ τ : ℝ, ∀ k ∈ Finset.Icc 1 (2 * m + 1),
      fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          ph (if Even k then 0 else p.coeff (m + 1 + k / 2)) =
        fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          exp ((k : ℂ) * τ * I) := by
  sorry

/-- The zeros (TeX lines 1455–1482): with the phases of `odd_phase`, `p` vanishes at
`e^{i(2πj/(n+1) - 2τ)}`, `1 ≤ j ≤ n` (only the sign changes of `σ_n` in `(0, π)` are used). -/
theorem odd_roots {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖)
    {τ : ℝ}
    (hτ : ∀ k ∈ Finset.Icc 1 (2 * m + 1),
      fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          ph (if Even k then 0 else p.coeff (m + 1 + k / 2)) =
        fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k *
          exp ((k : ℂ) * τ * I))
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (2 * m + 1)) :
    p.eval (exp (((2 * π * j / ((2 * m + 1 : ℕ) + 1) - 2 * τ : ℝ) : ℂ) * I)) = 0 := by
  sorry

/-- **Lemma 7.7** (p. 20): a nonzero conjugate reciprocal `p` of odd degree bound `n = 2m + 1`
attaining equality in Proposition 5.1 for `R = D_n` is `c D_n(e^{iθ} z)`, `c ≠ 0`. -/
theorem lemma7_7 {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m + 1)).eval (exp (↑θ * I) * z) := by sorry

end WL1
```

### `WeightedL1/Equality/Corollary.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Equality.Even
public import WeightedL1.Equality.Odd

/-!
# M13, part 4. Corollary 1.2

The equality case and the uniqueness statement of Corollary 1.2 (blueprint M13, §10; TeX lines
1495–1616).  The inequality (1.4) is `corollary7_2` (M11).  With `|a_j| ≥ 1`, equality
`‖p‖_{L¹} = ‖D_n‖_{L¹}` forces `|a_j| = 1` and equality in (1.3); then the defect
`E(θ) = ‖Q_θ‖_{L¹} - ∑_j β_j(D_n) |coeff_j Q_θ|` is continuous, nonnegative, with zero mean, so
it vanishes; at the `θ₀` killing the constant coefficient of `Q_{θ₀}`, Lemmas 7.5/7.7 force
`Q_{θ₀} = 0`, i.e. `p^* = -e^{-iθ₀} p`, and Lemmas 7.5/7.7 applied to `λ p`, `λ² = -e^{-iθ₀}`,
conclude.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### Preliminaries -/

/-- The converse direction: `p(z) = e^{iγ} D_n(e^{iτ} z)` has the `L¹` norm of `D_n`
(TeX lines 1602–1606). -/
theorem l1Norm_eq_of_eval_eq_rotate {n : ℕ} {p : ℂ[X]} {γ τ : ℝ}
    (h : ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet n).eval (exp ((τ : ℂ) * I) * z)) :
    l1Norm p = l1Norm (dirichlet n) := by
  sorry

/-- Equality in (1.4) forces `|a_j| = 1` (7.17) and equality in (1.3) (7.18)
(TeX lines 1502–1511). -/
theorem norm_coeff_eq_one_of_l1Norm_eq {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) (h : l1Norm p = l1Norm (dirichlet n)) :
    (∀ j ≤ n, ‖p.coeff j‖ = 1) ∧
      l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖ := by
  sorry

/-- Lemmas 7.5 and 7.7 together: for `n ≥ 1`, a nonzero conjugate reciprocal `p` attaining
equality in Proposition 5.1 for `R = D_n` is `c D_n(e^{iθ} z)`, `c ≠ 0`. -/
theorem eq_const_mul_dirichlet_of_conjRecip {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet n).eval (exp ((θ : ℂ) * I) * z) := by
  sorry

/-! ### The defect `E(θ)` -/

/-- `coeff_j Q_θ = e^{-iθ/2} (a_j + e^{iθ} conj(a_{n-j})) / 2` for `j ≤ n` (TeX line 783). -/
theorem coeff_Qθ_eq_mul {n : ℕ} (p : ℂ[X]) {j : ℕ} (hj : j ≤ n) (θ : ℝ) :
    (Qθ n p θ).coeff j = exp (-(((θ / 2 : ℝ) : ℂ) * I)) / 2 *
      (p.coeff j + exp ((θ : ℂ) * I) * conj (p.coeff (n - j))) := by
  sorry

/-- `|coeff_j Q_θ| = |a_j + e^{iθ} conj(a_{n-j})| / 2` for `j ≤ n` (TeX line 783). -/
theorem norm_coeff_Qθ {n : ℕ} (p : ℂ[X]) {j : ℕ} (hj : j ≤ n) (θ : ℝ) :
    ‖(Qθ n p θ).coeff j‖ = ‖p.coeff j + exp ((θ : ℂ) * I) * conj (p.coeff (n - j))‖ / 2 := by
  sorry

/-- `E` is continuous (TeX lines 1538–1550). -/
theorem continuous_defect (n : ℕ) (p : ℂ[X]) :
    Continuous fun θ : ℝ => l1Norm (Qθ n p θ) -
      ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖(Qθ n p θ).coeff j‖ := by
  sorry

/-- `E ≥ 0`: Proposition 5.1 for `Q_θ` and `R = D_n` (TeX line 1532). -/
theorem defect_nonneg {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ : ℝ) :
    0 ≤ l1Norm (Qθ n p θ) -
      ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖(Qθ n p θ).coeff j‖ := by
  sorry

/-- `∫₀^{2π} ‖Q_θ‖_{L¹} dθ = 4 ‖p‖_{L¹}` (Lemma 6.1). -/
theorem integral_l1Norm_Qθ {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∫ θ in (0 : ℝ)..2 * π, l1Norm (Qθ n p θ) = 4 * l1Norm p := by
  sorry

/-- `∫₀^{2π} |coeff_j Q_θ| dθ = 4` when `|a_j| = |a_{n-j}| = 1` (equality case of Lemma B.4). -/
theorem integral_norm_coeff_Qθ {n : ℕ} {p : ℂ[X]} {j : ℕ} (hj : j ≤ n)
    (h1 : ‖p.coeff j‖ = 1) (h2 : ‖p.coeff (n - j)‖ = 1) :
    ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).coeff j‖ = 4 := by
  sorry

/-- `∫₀^{2π} E = 0` when `|a_j| = 1` and equality holds in (1.3) (TeX lines 1513–1536, computed
exactly with the equality case of Lemma B.4). -/
theorem integral_defect_eq_zero {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (h1 : ∀ j ≤ n, ‖p.coeff j‖ = 1)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∫ θ in (0 : ℝ)..2 * π, (l1Norm (Qθ n p θ) -
      ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖(Qθ n p θ).coeff j‖) = 0 := by
  sorry

/-- A continuous nonnegative function with zero integral over `[0, 2π]` vanishes on `(0, 2π]`. -/
theorem continuous_eq_zero_of_intervalIntegral_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ θ, 0 ≤ f θ) (hint : ∫ θ in (0 : ℝ)..2 * π, f θ = 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc 0 (2 * π)) : f θ = 0 := by
  sorry

/-- `E(θ) = 0` for `θ ∈ (0, 2π]` (TeX lines 1551–1555). -/
theorem defect_eq_zero {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (h1 : ∀ j ≤ n, ‖p.coeff j‖ = 1)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 (2 * π)) :
    l1Norm (Qθ n p θ) =
      ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖(Qθ n p θ).coeff j‖ := by
  sorry

/-! ### The vanishing `Q_{θ₀} = 0` -/

/-- Every unimodular `w` is `e^{iθ}` with `θ ∈ (0, 2π]`. -/
theorem exists_mem_Ioc_exp_eq {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ θ ∈ Set.Ioc 0 (2 * π), exp ((θ : ℂ) * I) = w := by
  sorry

/-- `Q_{θ₀} = 0` for `e^{iθ₀} = -a_0 / conj(a_n)` (TeX lines 1557–1572, with `j = 0`). -/
theorem exists_Qθ_eq_zero {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (h1 : ∀ j ≤ n, ‖p.coeff j‖ = 1)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∃ θ₀ : ℝ, Qθ n p θ₀ = 0 := by
  sorry

/-- `Q_{θ₀} = 0` means `p^* = -e^{-iθ₀} p` (7.19). -/
theorem conjRecip_eq_of_Qθ_eq_zero {n : ℕ} {p : ℂ[X]} {θ₀ : ℝ} (h : Qθ n p θ₀ = 0) :
    conjRecip n p = C (-exp (-((θ₀ : ℂ) * I))) * p := by
  sorry

/-- With `λ = e^{i(π - θ₀)/2}` (so `λ² = -e^{-iθ₀}`), `λ p` is conjugate reciprocal
(TeX lines 1579–1584). -/
theorem conjRecip_rotate_of_Qθ_eq_zero {n : ℕ} {p : ℂ[X]} {θ₀ : ℝ} (h : Qθ n p θ₀ = 0) :
    conjRecip n (C (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) * p) =
      C (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) * p := by
  sorry

/-! ### Corollary 1.2 -/

/-- If `p(z) = c D_n(e^{iτ} z)` and `|a_0| = 1`, then `|c| = 1` (TeX line 1597). -/
theorem exists_unimodular_of_eval_eq {n : ℕ} {p : ℂ[X]} {c : ℂ} {τ : ℝ}
    (h0 : ‖p.coeff 0‖ = 1)
    (h : ∀ z, p.eval z = c * (dirichlet n).eval (exp ((τ : ℂ) * I) * z)) :
    ∃ γ : ℝ, ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet n).eval (exp ((τ : ℂ) * I) * z) := by
  sorry

/-- The forward direction of the equality case for `n = 0`. -/
theorem corollary1_2_forward_zero {p : ℂ[X]} (hp : p.natDegree ≤ 0) (h1 : ‖p.coeff 0‖ = 1) :
    ∃ γ τ : ℝ, ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet 0).eval (exp ((τ : ℂ) * I) * z) := by
  sorry

/-- The forward direction of the equality case for `n ≥ 1` (TeX lines 1502–1600). -/
theorem corollary1_2_forward_of_pos {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (h1 : ∀ j ≤ n, ‖p.coeff j‖ = 1)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∃ γ τ : ℝ, ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet n).eval (exp ((τ : ℂ) * I) * z) := by
  sorry

/-- **Corollary 1.2** (p. 2), equality case: if `|a_j| ≥ 1` for `0 ≤ j ≤ n`, then
`‖p‖_{L¹} = ‖D_n‖_{L¹}` if and only if `p(z) = e^{iγ} D_n(e^{iτ} z)` for some `γ, τ ∈ ℝ`. -/
theorem corollary1_2_eq_iff {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) :
    l1Norm p = l1Norm (dirichlet n) ↔
      ∃ γ τ : ℝ, ∀ z, p.eval z = exp (↑γ * I) * (dirichlet n).eval (exp (↑τ * I) * z) := by
  sorry

/-- If `p(z) = e^{iγ} D_n(e^{iτ} z)`, `n ≥ 1` and `a_0 = a_1 = 1`, then `p = D_n`
(TeX lines 1608–1615). -/
theorem eq_dirichlet_of_eval_eq {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} {γ τ : ℝ}
    (h : ∀ z, p.eval z = exp ((γ : ℂ) * I) * (dirichlet n).eval (exp ((τ : ℂ) * I) * z))
    (h0 : p.coeff 0 = 1) (h1 : p.coeff 1 = 1) : p = dirichlet n := by
  sorry

/-- **Corollary 1.2** (p. 2), uniqueness: for `n ≥ 1`, if `|a_j| ≥ 1` and `a_0 = a_1 = 1`, the
Dirichlet kernel is the only minimizer. -/
theorem corollary1_2_unique {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) (h0 : p.coeff 0 = 1) (h1 : p.coeff 1 = 1) :
    l1Norm p = l1Norm (dirichlet n) ↔ p = dirichlet n := by sorry

end WL1
```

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

**Depends on.**  All forms below were checked by compiling the bridges of this module against
`main` at `7a45335` (all owners' scaffolds and fix passes; §13).
* M00: `ph`, `l1Norm`, `beta`, `conjRecip`, `dirichlet`, `fourierCoeffR`, `realTrig`,
  `SchurClass`, `taylorCoeff`, `toeplitz`, `opNorm`, `IsRefPoly`.
* M01/M02 (A): `integral_realTrig_mul`, `intervalIntegrable_of_abs_le`, `fourierCoeffR_shift`,
  `l1Norm_eq_of_eval_eq`, `coeff_reflect_of_conjRecip_eq`,
  `fourierCoeffR_zero`, `norm_fourierCoeffR_le`, `coeff_conjRecip`, `conjRecip_C_mul`,
  `l1Norm_C_mul`, `l1Norm_neg`, `l1Norm_pos`, `l1Norm_comp_rotate`, `continuous_realTrig`,
  `periodic_realTrig`, `ph_zero`, `norm_ph_le_one`, `mul_conj_ph`, `ph_ofReal`,
  `IsRefPoly.im_coeff`.
* M03/M07 (B): `opNorm_toeplitz_le_of_norm_le`, `norm_eq_of_opNorm_toeplitz_eq`; pinned
  `lemma7_6`, `theorem4_2` (Lemma B.3 enters through `norm_eq_of_opNorm_toeplitz_eq`).
* M04/M05/M06 (C): pinned `lemmaB_2`, `lemma7_4`; `taylorCoeff_zero`, `hasJet_polynomial`,
  `hasJet_iff_taylorCoeff`, `AnalyticAt.hasJet_taylorCoeff`, `HasJet.unique`, `analyticAt_tan`.
* M08 (D): `differentiableOn_herglotz`, `taylorCoeff_herglotz`, `herglotz_zero`,
  `schurClass_tan_herglotz`, `lemma4_6`, `lemma4_6_pos`; M12 (D, pinned): `lemma7_3`,
  `lemmaB_5`.
* M09 (E): `measurable_sigmaEven`, `abs_sigmaEven_le`, `sigmaEven_periodic`,
  `measurable_sigmaOdd`, `abs_sigmaOdd_le`, `sigmaOdd_periodic`, `sigmaOdd_antiperiodic`,
  `fourierCoeffR_sigmaEven`, `fourierCoeffR_sigmaOdd`, `oddCoeff`, `realTrig_centeredEven`,
  `realTrig_centeredOdd`, `l1Norm_eq_integral_abs_realTrig_even`,
  `l1Norm_eq_integral_abs_realTrig_odd`, `sum_beta_mul_norm_eq_even`,
  `sum_beta_mul_norm_eq_odd`; pinned `proposition5_1`.
* M10 (E): `Qθ`, `conjRecip_Qθ`, `natDegree_Qθ_le`, `coeff_Qθ_eq_mul`,
  `l1Norm_Qθ_eq_weightedCoeff_of_eq`, `conjRecip_eq_of_Qθ_eq_zero`; pinned `theorem1_1_weighted`,
  `theorem1_1_eq` (through M11).
* M11 (F): `isRefPoly_dirichlet`, `natDegree_dirichlet_le`, `lemma7_1`, `lemma7_1_pos`,
  `re_beta_dirichlet_pos`, `ofReal_re_beta_dirichlet`, `l1Norm_dirichlet_eq_sum`,
  `sum_beta_dirichlet_mul_le`, `sigmaEven_dirichlet_jump`, `sigmaOdd_dirichlet_jump`,
  `coeff_dirichlet_comp`, `natDegree_dirichlet_comp_le`, `eval_dirichlet`, `eval_dirichlet_zero`,
  `eval_dirichlet_one`, `dirichlet_eval_exp_two_pi`, `injective_exp_two_pi_mul_div`.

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

**Corollary 1.2.**  As in the paper: `|a_j| = 1` and equality in (1.3) first; `E(θ) = 0` for
every `θ` is M10's `l1Norm_Qθ_eq_weightedCoeff_of_eq`; `j = 0` for the vanishing coefficient
(`θ₀ = arg(-a₀/conj aₙ)`); evaluation at `z = 0` instead of comparing coefficients.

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

**Compose check.**  Everything in §13 compiles in this tree (fast-forwarded to `main` at
`7a45335`, which contains all the other owners' scaffolds) in a test file with the module header
`module` / `public import WeightedL1` / `@[expose] public section`, with no warning and no
`sorry`:
* §13.1 (owner F's file): the bridges `fourierCoeffR_sigmaEven_dirichlet`,
  `fourierCoeffR_sigmaOdd_dirichlet`, `sum_beta_dirichlet_even/odd`, `even/odd_realTrig_eq`,
  `even/odd_integral_abs_realTrig`, `taylorCoeff_tanHerglotz_pos`, item 3 of
  `alpha_eta_of_equality`, the helper `oddCoeff_eq`; the assemblies of
  `norm_eq_of_opNorm_toeplitz_odd` (via M03), `even_norm_eta_eq_alpha` (via M03), the `lemma7_4`
  call of `even_phase`, `lemma7_5_of_pos`, `lemma7_5` (via M01's `coeff_reflect_of_conjRecip_eq`),
  `lemma7_7`, `eq_const_mul_dirichlet_of_conjRecip`, `exists_Qθ_eq_zero`,
  `conjRecip_rotate_of_Qθ_eq_zero`, `corollary1_2_eq_iff` (via M01's `l1Norm_eq_of_eval_eq`),
  `corollary1_2_unique` (side facts that are pure arithmetic appear as hypotheses);
* §13.2 (the referee's Appendix B of `reviews/rv6_M11-M13.md`, re-compiled here): the even and
  odd jump steps through `sigmaEven_dirichlet_jump`/`sigmaOdd_dirichlet_jump` (B.1),
  `taylorCoeff_eq_zero_of_odd` and `herglotz_neg` (B.2), `exists_eq_const_mul_dirichlet` and the
  `λ` identity (B.3), the truncation bridge `taylorCoeff_tanHerglotz_eq` with
  `taylorCoeff_mul_herglotz` and `taylorCoeff_const_add_sum_pow` (B.4), `re_mul_conj_of_phase`
  and `integral_realTrig_mul_shift_eq` (B.5).  These are complete proofs (tested recipes).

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

The even step (`|η_k| ≤ α_k`, `α_k > 0`, `‖T_d(η)‖ = 1 ≥ ‖T_d(α)‖ ⇒ |η_k| = α_k`, TeX lines
1206–1213) is M03's `norm_eq_of_opNorm_toeplitz_eq` (domination + Lemma B.3) after the sandwich
`opNorm (toeplitz d α) = opNorm (toeplitz d η)`; it is used directly in §8.5 (no M13
declaration).  The odd step is declared here.

### 3.1 `norm_eq_of_opNorm_toeplitz_odd` (tested, §13)
`rw [lemma7_6 hη0] at hη; rw [lemma7_6 hα0] at hα` (`lemma7_6 hc : opNorm (toeplitz (2m+1) c) =
opNorm (toeplitz m fun k => c (2k+1))`), then with `η' k = η (2k+1)`, `α' k = α (2k+1)`:
`h1 := opNorm_toeplitz_le_of_norm_le (d := m) (c := η') (a := α') hle` (M03) and
`norm_eq_of_opNorm_toeplitz_eq (a := α') (c := η') hpos hle (le_antisymm (hα.trans hη.ge) h1) j hj`
(M03).

## 4. `Common.lean`: bridges to §4 and Lemma 7.3

### 4.1 `alpha_eta_of_equality` (**bridge** to D and B)
1. `opNorm (toeplitz d η) = 1`: `lemma7_3 hσm hσ h0 h1 hk ξ₀ ξ hT heq` (pinned; same function).
2. `opNorm (toeplitz d α) ≤ 1`: `(theorem4_2 d α).mp ⟨tanHerglotz σ, hG, fun k _ => rfl⟩`
   (pinned), `hG : SchurClass (tanHerglotz σ) := schurClass_tan_herglotz hσm hσ h0 h1` (D).
3. `∀ k ≤ d, (‖η_k‖ : ℂ) ≤ α_k`: D's `lemma4_6 hσm hσ hμ hq k hk` (its `μ` is **real**) with
   `μ = (σ̂(0)).re * Real.sign ξ₀` and `q_k = σ̂(k) * ph (ξ k)`.  `hμr : ((μ : ℝ) : ℂ) =
   σ̂(0) * ph ↑ξ₀` (A's `fourierCoeffR_zero` or `h0` for `σ̂(0) = ↑(σ̂(0)).re`, A's `ph_ofReal`,
   `push_cast`); `hμ : ((|μ| : ℝ) : ℂ) ≤ σ̂(0)` (`abs_mul`, `|sign| ≤ 1`, `(σ̂(0)).re ≥ 0`,
   `Complex.real_le_real`/`Complex.le_def`); `hq : (‖q_k‖ : ℂ) ≤ σ̂(k)` (`norm_mul`,
   `‖σ̂(k)‖ = (σ̂(k)).re` since `0 ≤ σ̂(k)`, A's `norm_ph_le_one`).  Then `rw [hμr] at this`
   turns the `b` of `lemma4_6` into `tanTrigPhase σ d ξ₀ ξ` (verified, §13).

### 4.2 `taylorCoeff_tanHerglotz_pos` (**bridge** to D)
`lemma4_6_pos hσm hσ h0 hk hkd hpos` (D; exactly the same hypotheses — verified).  Mathematical content (paper gap, NOTEBOOK N13-2): in the nonnegative
expansion `α_k = ∑_r t_r(πσ̂(0)/4) [z^k] (π/4 (H_* - σ̂(0)))^r` the `r = 1` term is
`t_1 · (π/2) σ̂(k)` with `t_1 = 1 + tan²(πσ̂(0)/4) ≥ 1`, and the other terms are `≥ 0`.

### 4.3 Truncation: `taylorCoeff_const_add_sum_pow` (private), `taylorCoeff_mul_herglotz`
### (**bridge** to D), `taylorCoeff_tanHerglotz_eq` (**bridge** to C)
* `taylorCoeff_const_add_sum_pow` (`k ≤ N`): write `F₂ = fun z => P.eval z` with
  `P = C x + ∑_{i ∈ Icc 1 N} C (c i) * X ^ i` (`funext`, `simp [hP, Polynomial.eval_finsetSum]`).  C's
  `hasJet_polynomial P N : HasJet (fun z => P.eval z) N (fun k => P.coeff k)` and
  `(hasJet_iff_taylorCoeff hF).mp` (or `HasJet.unique` with `AnalyticAt.hasJet_taylorCoeff`;
  `hF : AnalyticAt ℂ _ 0` by `AnalyticOnNhd.eval_polynomial` or `Differentiable.analyticAt`)
  give `taylorCoeff F₂ k = P.coeff k`; and `P.coeff k = if k = 0 then x else c k` for `k ≤ N`
  (`Polynomial.coeff_add`, `Polynomial.coeff_C`, `Polynomial.finsetSum_coeff`,
  `Polynomial.coeff_C_mul_X_pow`, then the summand is `if k = i then c i else 0`, so
  `Finset.sum_ite_eq` (unprimed), `Finset.mem_Icc`; tested, §13 B.4).
* `taylorCoeff_mul_herglotz`: `taylorCoeff (fun z => ↑π/4 * herglotz σ z) k =
  ↑π/4 * taylorCoeff (herglotz σ) k` (`taylorCoeff`, `iteratedDeriv_const_mul_field`,
  `mul_div_assoc`) and `taylorCoeff_herglotz hσm hσ k` (D: `if k = 0 then σ̂(0) else 2 σ̂(k)`);
  `↑π/4 * (2 * σ̂ k) = ↑π/2 * σ̂ k` (`ring`).
* `taylorCoeff_tanHerglotz_eq`: `F₁ z = ↑π/4 * herglotz σ z`, `F₂ z = ↑x + ∑_{i ∈ Icc 1 N}
  ↑(π/2 · (σ̂ i).re) * z^i`; `tanHerglotz σ = Complex.tan ∘ F₁` and the right-hand function is
  `Complex.tan ∘ F₂` (definitional; `show`).  `lemmaB_2` (pinned) with `ψ = Complex.tan`, `d = N`:
  - `h₁ : AnalyticAt ℂ F₁ 0`: `differentiableOn_herglotz hσm hσ` (D) and
    `DifferentiableOn.analyticAt` with `Metric.ball_mem_nhds 0 one_pos`, then
    `analyticAt_const.mul`;
  - `h₂ : AnalyticAt ℂ F₂ 0`: `Differentiable.analyticAt` (`fun_prop`) or
    `AnalyticOnNhd.eval_polynomial`;
  - `h k hk`: `taylorCoeff_mul_herglotz` and `taylorCoeff_const_add_sum_pow`; for `k = 0`,
    `↑π/4 * σ̂(0) = ↑x` by `hx` and `σ̂(0) = ↑(σ̂(0)).re` (A's `fourierCoeffR_zero`); for `k ≥ 1`,
    `↑π/2 * σ̂(k) = ↑(π/2 · (σ̂ k).re)` since `σ̂(k)` is real (`hk`, `Complex.nonneg_iff`);
  - `hψ : AnalyticAt ℂ Complex.tan (F₁ 0)`: `F₁ 0 = ↑x` by `herglotz_zero` (D) and
    `fourierCoeffR_zero` (A) with `hx`; `|x| ≤ π/4 < π/2` (`|σ̂(0).re| ≤ ‖σ̂(0)‖ ≤ 1`, A's
    `norm_fourierCoeffR_le`, `hσ`), so `Complex.cos ↑x = ↑(Real.cos x) ≠ 0`
    (`Complex.ofReal_cos`, `Real.cos_pos_of_mem_Ioo`) and C's `analyticAt_tan`.

### 4.4 `tanTrigPhase_eq`
`funext z`; unfold; `congr 1`; `mul_add`, `hx`, `Finset.mul_sum`, and termwise
`↑π/4 * (2 * (q_i * z^i)) = (↑π/2 * q_i) * z^i` (`ring`).

## 5. `Common.lean`: from the phases to the zeros

### 5.1 `integral_realTrig_mul_shift_eq`
`g t = σ (t + θ)`: measurable (`hσm.comp (measurable_add_const θ)`), `|g| ≤ 1`.
1. A's `integral_realTrig_mul d ξ₀ ξ (σ := fun t => σ (t + θ)) (intervalIntegrable_of_abs_le
   (hσm.comp (measurable_add_const θ)) (fun t => hσ (t + θ)) 0 (2 * π))` — give `σ`
   explicitly, otherwise Lean elaborates `σ ∘ fun x => x + θ` and the later
   `rw [fourierCoeffR_shift …]` fails (tested, §13 B.5):
   `(2π)⁻¹ ∫ T g = ξ₀ (ĝ 0).re + 2 ∑_{k ∈ Icc 1 d} Re(ξ_k conj(ĝ k))`.
2. A's `fourierCoeffR_shift hσp θ k`: `ĝ k = exp (k θ I) σ̂(k)` (`k : ℤ`; push the cast
   `((k : ℕ) : ℤ) : ℂ = (k : ℂ)` with `push_cast`); for `k = 0`, `ĝ 0 = σ̂(0)`
   (`Complex.exp_zero`).
3. For `k ∈ Icc 1 d`: `Re(ξ_k conj(e_k σ̂_k)) = (σ̂_k).re ‖ξ_k‖`, `e_k = exp (k θ I)`, by the
   private helper `re_mul_conj_of_phase` (`hreal k hk`, `hphase k hk`).  Its proof: if `s = 0`
   both sides vanish; otherwise `ph ξ = e` (`mul_left_cancel₀`), `s = ↑s.re` (`hs`), so
   `conj (e * s) = conj (ph ξ) * ↑s.re` (`map_mul`, `Complex.conj_ofReal`) and
   `ξ * conj (ph ξ) = ‖ξ‖` (A's `mul_conj_ph`; fallback: `ph ξ = ξ/‖ξ‖`, `Complex.mul_conj`,
   `Complex.normSq_eq_norm_sq`, `ξ = 0` separately); take real parts (`Complex.re_ofReal_mul`).
4. `rw [abs_of_nonneg hξ₀] at heq` (rewrite in `heq`, not `← abs_of_nonneg` in the goal, which
   would rewrite every `ξ₀`), and `mul_comm ξ₀`.
5. So `(2π)⁻¹ ∫ T g = (2π)⁻¹ ∫ |T|` (`heq`); multiply by `2π`
   (`mul_left_cancel₀ (inv_ne_zero (by positivity))`).

### 5.2 `realTrig_eq_zero_of_jump` (**bridge** to D's `lemmaB_5`)
`T = realTrig d ξ₀ ξ`, `g t = σ(t + θ)`.  Apply `lemmaB_5` (pinned) with
* `hT := continuous_realTrig d ξ₀ ξ`, `hTp := periodic_realTrig d ξ₀ ξ` (A),
* `hg := hσm.comp (measurable_add_const θ)`, `hgp := fun t => by simpa [add_right_comm] using
  hσp (t + θ)`, `hg1 := fun t => hσ (t + θ)`, and `hTg = hint` (this call was verified).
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

## 7. Conjugate reciprocal polynomials

No M13 declaration: `a_{n-j} = conj a_j` is M01's `coeff_reflect_of_conjRecip_eq (hpc) (hj : j ≤ n)`
and `(c p)^* = conj(c) p^*` is M01's `conjRecip_C_mul`.

---

## 8. `Even.lean`: Lemma 7.5

Notation: `σ = sigmaEven m (dirichlet (2 * m))`, `ξ₀ = (p.coeff m).re`,
`ξ = fun i => p.coeff (m + i)`, `T = realTrig m ξ₀ ξ`; the standing hypotheses of the lemma are
`hm hp0 hp hpc heq`.

### 8.1 `fourierCoeffR_sigmaEven_dirichlet` (**bridge** to E)
`fourierCoeffR_sigmaEven (natDegree_dirichlet_le _) (isRefPoly_dirichlet _).im_coeff
(isRefPoly_dirichlet _).coeff_symm hk` (E; verified).

### 8.2 `fourierCoeffR_sigmaEven_dirichlet_pos`, `fourierCoeffR_sigmaEven_dirichlet_lt_one`
* `rw [fourierCoeffR_sigmaEven_dirichlet hk]; exact lemma7_1_pos (by omega)`.
* `k = 0`: `fourierCoeffR_sigmaEven_dirichlet (k := 0)` has the index `((0 : ℕ) : ℤ)`; rewrite
  `Nat.cast_zero` first (or use E's `fourierCoeffR_sigmaEven_zero` directly).  Then `add_zero`,
  `lemma7_1 (by omega : m ≤ 2m)`, `ite_eq_left rfl`
  (`2 * m = 2 * m`): `↑(((2m : ℕ) : ℝ) + 1)⁻¹ < 1`: `← Complex.ofReal_one`,
  `Complex.real_lt_real`, `inv_lt_one_of_one_lt₀`, `1 < 2m + 1` from `hm` (`push_cast`,
  `linarith`/`exact_mod_cast`).

### 8.3 `sum_beta_dirichlet_even` (**bridge** to E)
`sum_beta_mul_norm_eq_even (natDegree_dirichlet_le _) (isRefPoly_dirichlet _).im_coeff
(isRefPoly_dirichlet _).coeff_symm hpc` (E; verified, identical statement for `R = D_{2m}`).

### 8.4 `even_realTrig_eq` (**bridge** to E), `even_integral_abs_realTrig`, `even_exists_realTrig_ne_zero`
* `even_realTrig_eq`: `realTrig_centeredEven hp hpc t` (E; verified).
* `even_integral_abs_realTrig`: `(l1Norm_eq_integral_abs_realTrig_even hp hpc).symm` (E; verified).
* `even_exists_realTrig_ne_zero`: by contradiction `∀ t, T t = 0` ⇒ the integral is `0`
  (`simp`), so `l1Norm p = 0` (`even_integral_abs_realTrig`), contradicting A's `l1Norm_pos hp0`.

### 8.5 `even_norm_eta_eq_alpha` (claim (7.16), TeX lines 1206–1213) (tested, §13)
Facts: `hσm := measurable_sigmaEven _ _`, `hσ := abs_sigmaEven_le _ _` (E),
`h0 : 0 ≤ σ̂(0)` (8.2 `.le`), `h1 : σ̂(0) < 1` (8.2, `hm`),
`hk : ∀ k ∈ Icc 1 m, 0 ≤ σ̂(k)` (8.2), `hT` (8.4), and
`heq' : (2π)⁻¹ ∫ |T| = (σ̂(0)).re |ξ₀| + 2 ∑ (σ̂(k)).re ‖ξ k‖`
(`rw [even_integral_abs_realTrig hp hpc, heq, sum_beta_dirichlet_even hpc]`).
`obtain ⟨hη, hα, hle⟩ := alpha_eta_of_equality hσm hσ h0 h1 hk ξ₀ ξ hT heq'`; with
`hpos j hj := taylorCoeff_tanHerglotz_pos hσm hσ h0 hk' hj (fourierCoeffR_sigmaEven_dirichlet_pos
hj)` and `hle' := opNorm_toeplitz_le_of_norm_le (d := m) hle` (M03), conclude with M03's
`norm_eq_of_opNorm_toeplitz_eq hpos hle (le_antisymm (hα.trans hη.ge) hle') k hk`.

### 8.6 `even_coeff_ne_zero` (TeX line 1215)
Assume `a_m = 0`.  Apply 8.5 at `k = 0`.  `taylorCoeff f 0 = f 0` (C's `taylorCoeff_zero`, or
`iteratedDeriv_zero`, `Nat.factorial_zero`, `Nat.cast_one`, `div_one`).  At `z = 0` the sum in
`tanTrigPhase` vanishes (`zero_pow` for `k ∈ Icc 1 m`, `k ≠ 0`), `ξ₀ = (0 : ℂ).re = 0`,
`ph ↑0 = 0` (A's `ph_zero`), `Complex.tan 0 = 0`: so `(‖0‖ : ℂ) = α_0`, i.e. `α_0 = 0`, against
`taylorCoeff_tanHerglotz_pos … (k := 0) (fourierCoeffR_sigmaEven_dirichlet_pos (zero_le m))`.

### 8.7 `even_phase` (TeX lines 1217–1232)
`x = π/4 · (σ̂(0)).re`, `u i = ↑π/2 * (σ̂(i) * ph (ξ i))`, `v i = π/2 · (σ̂(i)).re`.
* `0 < (σ̂(0)).re ≤ 1`: `Complex.pos_iff` on 8.2; `≤ 1` from `‖σ̂(0)‖ ≤ 1` (A's
  `norm_fourierCoeffR_le`, `hσ`) or from `lemma7_1` (`1/(2m+1) ≤ 1`).  So `0 < x < π/2`.
* `ph ↑ξ₀ = 1` (`ξ₀ = a_m.re > 0`: A's `ph_ofReal`, `Real.sign_of_pos`), hence `hxB : (π : ℂ)/4 * (σ̂(0) * ph ↑ξ₀) = ↑x`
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
heq'` (`hσp := sigmaEven_periodic _ _` from E, `hreal` from 8.2, `heq'` as in 8.5).  For
`j ∈ Icc 1 (2m)` write `j = i + 1`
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
`a_m` is real: `have := coeff_reflect_of_conjRecip_eq hpc (j := m) (by omega)` (M01),
`rw [show 2 * m - m = m by omega] at this`, `Complex.conj_eq_iff_im.mp this.symm`.
`rcases lt_trichotomy (p.coeff m).re 0 with h | h | h`:
* `h : re > 0`: `lemma7_5_of_pos`.
* `h : re = 0`: `p.coeff m = 0` (`Complex.ext`), contradicting `even_coeff_ne_zero`.
* `h : re < 0`: apply `lemma7_5_of_pos` to `-p`: `neg_ne_zero.mpr hp0`;
  `Polynomial.natDegree_neg`; `conjRecip (2m) (-p) = -p` (`simpa [hpc] using conjRecip_C_mul
  (2 * m) (-1) p`, A; verified); `heq` for `-p`: `l1Norm_neg` (A), `Polynomial.coeff_neg`,
  `norm_neg`; `0 < ((-p).coeff m).re` (`Polynomial.coeff_neg`, `Complex.neg_re`, `neg_pos`).
  From `(-p).eval z = c D(…)` get `p.eval z = (-c) D(…)` (`Polynomial.eval_neg`, `neg_mul`,
  `neg_eq_iff_eq_neg`), `-c ≠ 0`.

## 9. `Odd.lean`: Lemma 7.7

Notation: `n = 2m + 1`, `σ = sigmaOdd n (dirichlet n)`,
`ξ = fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)`, `T = realTrig n 0 ξ`.  Index
arithmetic: for `k = 2ℓ + 1`, `k / 2 = ℓ`, `m + 1 + k/2 = m + 1 + ℓ = (n + k)/2` (`omega`).

### 9.1 `fourierCoeffR_sigmaOdd_dirichlet` (**bridge** to E), `…_nonneg`, `…_odd_pos`
* `fourierCoeffR_sigmaOdd (odd_two_mul_add_one m) (natDegree_dirichlet_le _)
  (isRefPoly_dirichlet _).im_coeff (isRefPoly_dirichlet _).coeff_symm hk` (E) gives
  `if Odd k then β_{(n+k)/2} else 0`; convert by cases on `Even k` (`Nat.not_odd_iff_even`,
  `Nat.not_even_iff_odd`, `ite_eq_left`/`ite_eq_right`) and `(2m+1+(2l+1))/2 = m+1+(2l+1)/2`
  (`omega`) (verified).
* `_nonneg`: `split_ifs`; `le_rfl` or `(lemma7_1_pos (by omega)).le` (`m + 1 + k/2 ≤ 2m + 1`
  since `k ≤ 2m + 1`).
* `_odd_pos`: `ite_eq_right (Nat.not_even_two_mul_add_one ℓ)`, `(2ℓ+1)/2 = ℓ` (`omega`),
  `lemma7_1_pos (by omega)`.

### 9.2 `sum_beta_dirichlet_odd` (**bridge** to E)
E's `sum_beta_mul_norm_eq_odd (odd_two_mul_add_one m) (natDegree_dirichlet_le _)
(isRefPoly_dirichlet _).im_coeff (isRefPoly_dirichlet _).coeff_symm hpc` is stated with E's
`oddCoeff (2m+1) p k = if Odd k then a_{(n+k)/2} else 0` and a term `σ̂(0).re * |0|`.  Convert
with the coefficient identity

`oddCoeff (2 * m + 1) p = fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)`,

the private scaffold helper **`oddCoeff_eq`** of `Odd.lean` (proof tested, §13: `funext i`,
`unfold oddCoeff`, `by_cases he : Even i`; even: `simp [he, Nat.not_odd_iff_even.mpr he]`; odd:
`rw [ite_eq_left ho, ite_eq_right he]; congr 1; obtain ⟨l, rfl⟩ := ho; omega`) — then
`rw [oddCoeff_eq] at this; simpa using this`.

### 9.3 `odd_realTrig_eq` (**bridge** to E), `odd_integral_abs_realTrig`, `odd_exists_realTrig_ne_zero`
* `odd_realTrig_eq`: `rw [← oddCoeff_eq]; exact realTrig_centeredOdd (odd_two_mul_add_one m)
  hp hpc t` (E; verified).
* `odd_integral_abs_realTrig`: `rw [← oddCoeff_eq]; exact (l1Norm_eq_integral_abs_realTrig_odd
  (odd_two_mul_add_one m) hp hpc).symm` (E; verified).
* `odd_exists_realTrig_ne_zero`: as 8.4.

### 9.4 `odd_norm_eta_eq_alpha` (claim (7.23), TeX lines 1418–1434, all `k ≤ n`)
Facts: `hσm := measurable_sigmaOdd _ _`, `hσ := abs_sigmaOdd_le _ _` (E);
`h0 : 0 ≤ σ̂(0)` (9.1 nonneg), `h1 : σ̂(0) < 1` (`σ̂(0) = 0`,
`ite_eq_left Even.zero`, `zero_lt_one`), `hk` (9.1 nonneg), `hT` (9.3), and
`heq' : (2π)⁻¹ ∫|T| = (σ̂(0)).re |0| + 2 ∑ (σ̂(k)).re ‖ξ k‖` (`odd_integral_abs_realTrig`, `heq`,
`sum_beta_dirichlet_odd`, `abs_zero`, `mul_zero`, `zero_add`).
`obtain ⟨hη, hα, hle⟩ := alpha_eta_of_equality … 0 ξ hT heq'`.
* `α (2j) = 0`: `taylorCoeff_eq_zero_of_odd (tanHerglotz_neg (sigmaOdd_antiperiodic
  (odd_two_mul_add_one m) _)) (even_two_mul j)` (E's `Function.Antiperiodic` is exactly
  `∀ t, σ (t + π) = -σ t`; verified).
* `η (2j) = 0`: `taylorCoeff_eq_zero_of_odd (tanTrigPhase_neg h0' hev) …` with
  `h0' : σ̂(0) * ph ↑0 = 0` (`σ̂(0) = 0`) and `hev : Even k → σ̂(k) * ph (ξ k) = 0` (`σ̂(k) = 0` by
  9.1, `k ≤ n` from `Finset.mem_Icc`).
* Even `k`: both sides are `0` (`norm_zero`, `Complex.ofReal_zero`).  Odd `k = 2j + 1`,
  `j ≤ m` (`omega`): `norm_eq_of_opNorm_toeplitz_odd` with `hpos j hj :=
  taylorCoeff_tanHerglotz_pos hσm hσ h0 hk (by omega) (fourierCoeffR_sigmaOdd_dirichlet_odd_pos hj)`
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

Write `W(p) = ∑_{j<n+1} (β_j(D_n)).re ‖a_j‖`.  The vanishing of the defect
`E(θ) = ‖Q_θ‖_{L¹} - ∑_j β_j(D_n) |coeff_j Q_θ|` for **every** `θ` (TeX lines 1527–1555) is M10's
`l1Norm_Qθ_eq_weightedCoeff_of_eq (hR) (hβ) (hp) (heq) θ` (owner E proves it with the chain (6.3)
and a periodic continuity argument), so no defect lemma is declared here.

### 10.1 The converse direction (no declaration)
`p(z) = e^{iγ} D_n(e^{iτ} z) ⇒ ‖p‖ = ‖D_n‖` is M01's `l1Norm_eq_of_eval_eq (h : ∀ z, p.eval z =
c * q.eval (exp (↑τ * I) * z)) : l1Norm p = ‖c‖ * l1Norm q` followed by
`Complex.norm_exp_ofReal_mul_I`, `one_mul` (used in §10.8).

### 10.2 `norm_coeff_eq_one_of_l1Norm_eq` ((7.26), (7.27); TeX lines 1502–1511)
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
definitionally equal; `exact` works — verified).

### 10.4 `exists_Qθ_eq_zero` (TeX lines 1557–1572, with `j = 0`) (verified skeleton, §13)
`w = -a₀ / conj aₙ`; `‖w‖ = 1` (`norm_neg`, `norm_div`, `Complex.norm_conj`, `h1 0`, `h1 n`);
`exp (arg w * I) = w` (`Complex.norm_mul_exp_arg_mul_I w`, `‖w‖ = 1`, `Complex.ofReal_one`,
`one_mul`).  Take `θ₀ = Complex.arg w` and argue by contradiction `hQ : Qθ n p θ₀ ≠ 0`:
* `hE := l1Norm_Qθ_eq_weightedCoeff_of_eq (isRefPoly_dirichlet n) (fun j hj => (lemma7_1_pos
  hj).le) hp heq θ₀` (E);
* `eq_const_mul_dirichlet_of_conjRecip hn hQ (natDegree_Qθ_le hp _) (conjRecip_Qθ hp _) hE`
  gives `c ≠ 0`, `τ` with `Q.eval z = c · D_n(e^{iτ} z)`;
* at `z = 0`: `mul_zero`, `eval_dirichlet_zero`, `mul_one`, `← Polynomial.coeff_zero_eq_eval_zero`,
  E's `coeff_Qθ_eq_mul n p _ (Nat.zero_le n)`, the choice of `θ₀` and `Nat.sub_zero` give
  `c = exp (…)/2 · (a₀ + w · conj aₙ) = 0` (`conj aₙ ≠ 0`, `field_simp`, `ring`): contradiction.

### 10.5 `conjRecip_rotate_of_Qθ_eq_zero` (TeX lines 1574–1584)
`λ = exp (((π - θ₀)/2 : ℝ) I)` (write `lam` in Lean).  `rw [conjRecip_C_mul,
conjRecip_eq_of_Qθ_eq_zero h, ← mul_assoc, ← Polynomial.C_mul]` (A, E; verified) and
`congr 2`: it remains `conj λ · (-exp (-(θ₀ I))) = λ`.  `conj λ = exp (-(((π - θ₀)/2) I))`
(`← Complex.exp_conj`, `map_mul`, `Complex.conj_ofReal`, `Complex.conj_I`),
`-exp (-(θ₀ I)) = exp (π I) exp (-(θ₀ I))` (`Complex.exp_pi_mul_I`, `neg_one_mul`), and the
exponents add up to `((π - θ₀)/2) I` (`← Complex.exp_add`, `push_cast`, `ring_nf`).

### 10.6 `exists_unimodular_of_eval_eq`, `corollary1_2_forward_zero`
* `h 0`: `p.eval 0 = c · D_n(0) = c` (`mul_zero`, `eval_dirichlet_zero`, `mul_one`), and
  `p.eval 0 = a₀` (`Polynomial.coeff_zero_eq_eval_zero`), so `‖c‖ = 1`; `γ = Complex.arg c`,
  `exp (γ I) = c` (`Complex.norm_mul_exp_arg_mul_I c`, `‖c‖ = 1`).
* `n = 0`: `p = C a₀` (`Polynomial.eq_C_of_natDegree_le_zero hp`), `p.eval z = a₀ = exp (arg a₀ I)`
  and `(dirichlet 0).eval _ = 1` (`eval_dirichlet`, `Finset.sum_range_one`, `pow_zero`);
  `⟨arg a₀, 0, …⟩`.

### 10.7 `corollary1_2_forward_of_pos` (TeX lines 1574–1600)
`obtain ⟨θ₀, hQ⟩ := exists_Qθ_eq_zero hn hp h1 heq`.  `lam = exp (((π - θ₀)/2 : ℝ) I)`,
`‖lam‖ = 1`, `lam ≠ 0`.  `q = C lam * p`:
* `q ≠ 0` (`p ≠ 0` since `‖a₀‖ = 1`; `mul_ne_zero`, `Polynomial.C_ne_zero`);
* `q.natDegree ≤ n` (`(Polynomial.natDegree_C_mul_le _ _).trans hp`);
* `conjRecip n q = q` (`conjRecip_rotate_of_Qθ_eq_zero hQ`);
* `l1Norm q = ∑ b_j ‖q.coeff j‖`: `l1Norm_C_mul` (A), `‖lam‖ = 1`, `heq`, and
  `‖q.coeff j‖ = ‖lam‖ ‖a_j‖ = ‖a_j‖` (`Polynomial.coeff_C_mul`, `norm_mul`).
`eq_const_mul_dirichlet_of_conjRecip hn …` gives `q.eval z = c D_n(e^{iτ} z)`; since
`q.eval z = lam · p.eval z`, `p.eval z = (lam⁻¹ c) D_n(e^{iτ} z)` (`eq_inv_mul_iff_mul_eq₀`,
`mul_assoc`).  `exists_unimodular_of_eval_eq (h1 0 (Nat.zero_le n))` concludes (skeleton verified).

### 10.8 `corollary1_2_eq_iff` (pinned) (verified)
`→`: `obtain ⟨h1, heq⟩ := norm_coeff_eq_one_of_l1Norm_eq hp ha h`; `rcases Nat.eq_zero_or_pos n`:
`n = 0`: `corollary1_2_forward_zero hp (h1 0 le_rfl)`; `n ≥ 1`: `corollary1_2_forward_of_pos`.
`←`: `rintro ⟨γ, τ, h⟩; rw [l1Norm_eq_of_eval_eq h, Complex.norm_exp_ofReal_mul_I, one_mul]`
(M01; tested).

### 10.9 `eq_dirichlet_of_eval_eq`, `corollary1_2_unique` (pinned) (TeX lines 1608–1615)
`p = C (exp (γ I)) * (dirichlet n).comp (C (exp (τ I)) * X)` (`Polynomial.funext`).  Coefficient
`0`: `a₀ = exp (γ I) · 1` (`Polynomial.coeff_C_mul`, `coeff_dirichlet_comp`, `ite_eq_left`,
`pow_zero`), so `exp (γ I) = 1` (`h0`); coefficient `1` (`1 ≤ n`): `a₁ = exp (γ I) · exp (τ I)`,
so `exp (τ I) = 1` (`h1`).  Then `p = C 1 * (dirichlet n).comp (C 1 * X) = dirichlet n`
(`Polynomial.C_1`, `one_mul`, `Polynomial.comp_X`).
`corollary1_2_unique`: `→` by `corollary1_2_eq_iff` and `eq_dirichlet_of_eval_eq`; `←`:
`rintro rfl; rfl` (verified).

## 11. NOTEBOOK candidates

* **N13-1 (G).** TeX lines 1206 and 1423 apply Lemma 7.3, which requires `T` **nonzero**; this is
  not checked.  *Correct:* `‖T‖_{L¹} = ‖p‖_{L¹} > 0` for `p ≠ 0` (`even/odd_exists_realTrig_ne_zero`).
* **N13-2** = **N08-6** (= C-11): `α_k > 0` (TeX lines 1197 and 1430) is not justified in the
  paper; one NOTEBOOK entry, owner D's wording (N08-6).  Used here through
  `taylorCoeff_tanHerglotz_pos` (= M08's `lemma4_6_pos`).
* **N13-3 (D).** TeX line 1403: "Since `H_*` is odd".  Justified in the paper: line 689 states
  `σ̂_n(k) = 0` for every even `k` and the computation of lines 690–695 is valid for all `k ∈ ℤ`
  (only the display (5.7) restricts to `0 ≤ k ≤ n`).  The formalization proves the oddness
  directly, `H_*(-z) = -H_*(z)` from `σ_n(t + π) = -σ_n(t)` by the substitution `t ↦ t + π` in the
  Herglotz integral (`herglotz_neg`), and deduces `α_{2j} = 0` from `f^{(k)}(0) = 0` for odd `f` and
  even `k` (`taylorCoeff_eq_zero_of_odd`); same for `η_{2j} = 0` (line 1413).
* **N13-4 (G).** TeX lines 1446–1449: Lemma 7.4 requires `|η_k| = α_k` for all `1 ≤ k ≤ n`,
  including even `k`; only odd `k` is established (7.23).  *Correct:* for even `k` both vanish
  (N13-3).
* **N13-5 (D).** TeX line 1215: "By replacing `p` by `-p` if necessary … we can assume
  `a_m > 0`".  The paper's WLOG is valid as written: for `-p`, `μ` and all `q_k` change sign, so
  `b ↦ -b` (`tan` is odd) and `|η_k|` is unchanged.  The formalization proves `lemma7_5_of_pos`
  (with `a_m > 0`) and applies it to `p` or `-p`, re-running the argument for `-p` for
  convenience.
* **N13-7 (S)** (= C-12).  TeX lines 1469–1482: the `2n` sign changes of `σ_n` on `(0, 2π)` are
  listed, but only the `n` in `(0, π)` (`πj/(n+1)`, `1 ≤ j ≤ n`) are needed: they already give the
  `n` distinct zeros `e^{2i(πj/(n+1) - τ)}`.
* **N13-8 (S)** (= C-2).  TeX lines 1522–1525: (7.29) `|a_j| = |a_{n-j}|` is deduced from the
  equality case of Lemma B.4; it is used at line 1557 ("By (7.29), `a_{n-j} ≠ 0` and
  `|-a_j/conj a_{n-j}| = 1`"), but there it also follows from (7.26) `|a_j| = 1`, so the equality
  case of Lemma B.4 is not needed.  (The vanishing of `E` follows from the chain (7.28) alone,
  which is how M10's `l1Norm_Qθ_eq_weightedCoeff_of_eq` proves it, for every `θ`.)
* **N13-9 (S).** TeX line 1557: "Choose `j` with `a_j ≠ 0`" — every `a_j` is unimodular; take
  `j = 0`.  The contradiction at line 1572 then uses `Q_{θ₀}(0) = c D_n(0) = c ≠ 0` (no
  coefficient comparison).
* **N13-10 (T, minor).** TeX lines 1602–1605: "Since `|a_j| = 1` for every `j`, and by rotation
  invariance of the `L¹` norm, `‖p‖ = ‖D_n‖`" — the relevant facts are `|e^{iγ}| = 1` and the
  rotation invariance; `|a_j| = 1` plays no role in the converse.

## 12. Requests

**Cross-owner forms.**  Every lemma of another owner used here exists on that owner's committed
branch with a form for which the bridge proof compiles (§0 "Compose check").  Nothing new is
requested; please keep the following names/forms stable through the review (or tell owner F):
* A: `integral_realTrig_mul (d ξ₀ ξ) (hσ : IntervalIntegrable σ volume 0 (2 * π))`,
  `intervalIntegrable_of_abs_le`, `fourierCoeffR_shift`, `fourierCoeffR_zero`,
  `norm_fourierCoeffR_le`, `coeff_conjRecip`, `conjRecip_C_mul`, `l1Norm_C_mul`, `l1Norm_neg`,
  `l1Norm_pos`, `l1Norm_comp_rotate`, `continuous_realTrig`, `periodic_realTrig`, `ph_zero`,
  `norm_ph_le_one`, `mul_conj_ph`, `ph_ofReal`, `ph_mul_of_norm_eq_one`, `IsRefPoly.im_coeff`,
  `IsRefPoly.im_beta`.
* B: `opNorm_toeplitz_le_of_norm_le {d} {c a} (h : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ a k)`.
* C: `taylorCoeff_zero`, `hasJet_polynomial`, `hasJet_iff_taylorCoeff`,
  `AnalyticAt.hasJet_taylorCoeff`, `HasJet.unique`, `analyticAt_tan (hz : Complex.cos z ≠ 0)`.
* D: `differentiableOn_herglotz (hσm) (hσ)`, `taylorCoeff_herglotz (hσm) (hσ) k`,
  `schurClass_tan_herglotz (hσm) (hσ) (h0) (h1)`, `lemma4_6 (hσm) (hσ) (hμ : ((|μ| : ℝ) : ℂ) ≤ σ̂ 0)
  (hq)` (real `μ`), `lemma4_6_pos (hσm) (hσ) (h0) (hk) (hkd) (hpos)`.
* E: `measurable_sigmaEven`, `abs_sigmaEven_le`, `sigmaEven_periodic`, the `sigmaOdd` analogues,
  `sigmaOdd_antiperiodic (hn : Odd n) R : Function.Antiperiodic (sigmaOdd n R) π`,
  `fourierCoeffR_sigmaEven (hdeg) (hR) (hsymm) (hk)`, `fourierCoeffR_sigmaOdd (hn) (hdeg) (hR)
  (hsymm) (hkn)` (`if Odd k then β_{(n+k)/2} else 0`), `oddCoeff`, `realTrig_centeredEven`,
  `realTrig_centeredOdd`, `l1Norm_eq_integral_abs_realTrig_even/odd`,
  `sum_beta_mul_norm_eq_even/odd`, `Qθ`, `conjRecip_Qθ (hp) θ`, `natDegree_Qθ_le (hp) θ`,
  `coeff_Qθ_eq_mul (n p θ) (hj)`, `l1Norm_Qθ_eq_weightedCoeff_of_eq (hR) (hβ) (hp) (heq) θ`,
  `conjRecip_eq_of_Qθ_eq_zero`.

**Removed duplicates.**  Fix pass after `rv6`: `norm_eq_of_opNorm_toeplitz` (→ M03's
`norm_eq_of_opNorm_toeplitz_eq`), `l1Norm_eq_of_eval_eq_rotate` (→ M01's `l1Norm_eq_of_eval_eq`)
and `coeff_eq_conj_of_conjRecip_eq` (→ M01's `coeff_reflect_of_conjRecip_eq`) were removed.
Earlier, to avoid clashes with the committed branches (a `private` declaration also clashes with a
public imported name), this module stopped declaring `norm_coeff_Qθ`,
`coeff_Qθ_eq_mul`, `integral_l1Norm_Qθ`, `conjRecip_eq_of_Qθ_eq_zero` (all E's), the defect
lemmas (replaced by E's `l1Norm_Qθ_eq_weightedCoeff_of_eq`), `conjRecip_C_mul_eq_conj_mul` (A's
`conjRecip_C_mul`), the symmetric-sum helpers (E's `sum_beta_mul_norm_eq_*`) and its own `ph`
helpers (A's).

**Defs.lean.**  No change.

**Module layout.**  `Equality.lean` additionally imports its four parts
`WeightedL1.Equality.{Common,Even,Odd,Corollary}` (README §3 allows the split; acknowledged by
the referee, `rv6` finding 11).

**Tau Ceti.**  Nothing relevant found at `v4.36.0` (`TauCeti/Analysis/Polynomial/*`,
`…/Trigonometric/*`, `…/Fourier/*`; `Polynomial.l1Norm` there is the coefficient norm); no
vendoring requested.

## 13. Tested snippets

Both groups compile (no warning, no `sorry`) with `lake env lean` in a test file with header

```lean
module

public import WeightedL1

@[expose] public section

open Complex Polynomial Real Metric
open scoped ComplexConjugate ComplexOrder

namespace WL1
```

in this tree (`main` at `7a45335` + this branch).  Implementers may copy them.  In §13.1,
`oddCoeff_eq'` is a public copy of the private scaffold helper `oddCoeff_eq` (`Odd.lean`), and
facts that are pure arithmetic are passed as hypotheses.

### 13.1 Bridges and assemblies (owner F)

```lean
-- §9 `oddCoeff_eq` (scaffold: private in `Odd.lean`)
theorem oddCoeff_eq' (m : ℕ) (p : ℂ[X]) :
    oddCoeff (2 * m + 1) p = fun i => if Even i then 0 else p.coeff (m + 1 + i / 2) := by
  funext i
  unfold oddCoeff
  by_cases he : Even i
  · simp [he, Nat.not_odd_iff_even.mpr he]
  · have ho : Odd i := Nat.not_even_iff_odd.mp he
    rw [ite_eq_left ho, ite_eq_right he]
    congr 1
    obtain ⟨l, rfl⟩ := ho
    omega

-- §8.1 `fourierCoeffR_sigmaEven_dirichlet`
example {m k : ℕ} (hk : k ≤ m) :
    fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k = beta (dirichlet (2 * m)) (m + k) :=
  fourierCoeffR_sigmaEven (natDegree_dirichlet_le _) (isRefPoly_dirichlet _).im_coeff
    (isRefPoly_dirichlet _).coeff_symm hk

-- §9.1 `fourierCoeffR_sigmaOdd_dirichlet`
example {m k : ℕ} (hk : k ≤ 2 * m + 1) :
    fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k =
      if Even k then 0 else beta (dirichlet (2 * m + 1)) (m + 1 + k / 2) := by
  rw [fourierCoeffR_sigmaOdd (odd_two_mul_add_one m) (natDegree_dirichlet_le _)
    (isRefPoly_dirichlet _).im_coeff (isRefPoly_dirichlet _).coeff_symm hk]
  by_cases he : Even k
  · simp [he, Nat.not_odd_iff_even.mpr he]
  · have ho : Odd k := Nat.not_even_iff_odd.mp he
    rw [ite_eq_left ho, ite_eq_right he]
    congr 1
    obtain ⟨l, rfl⟩ := ho
    omega

-- §8.3 `sum_beta_dirichlet_even`
example {m : ℕ} {p : ℂ[X]} (hpc : conjRecip (2 * m) p = p) :
    ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖ =
      (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re * |(p.coeff m).re| +
        2 * ∑ k ∈ Finset.Icc 1 m,
          (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).re * ‖p.coeff (m + k)‖ :=
  sum_beta_mul_norm_eq_even (natDegree_dirichlet_le _) (isRefPoly_dirichlet _).im_coeff
    (isRefPoly_dirichlet _).coeff_symm hpc

-- §9.2 `sum_beta_dirichlet_odd`
example {m : ℕ} {p : ℂ[X]} (hpc : conjRecip (2 * m + 1) p = p) :
    ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖ =
      2 * ∑ k ∈ Finset.Icc 1 (2 * m + 1),
        (fourierCoeffR (sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1))) k).re *
          ‖if Even k then 0 else p.coeff (m + 1 + k / 2)‖ := by
  have := sum_beta_mul_norm_eq_odd (odd_two_mul_add_one m) (natDegree_dirichlet_le _)
    (isRefPoly_dirichlet _).im_coeff (isRefPoly_dirichlet _).coeff_symm hpc
  rw [oddCoeff_eq'] at this
  simpa using this

-- §8.4, §9.3 centred polynomials and L¹ identities
example {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) (t : ℝ) :
    ((realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t : ℝ) : ℂ) =
      exp (-((m : ℂ) * t * I)) * p.eval (exp ((t : ℂ) * I)) := realTrig_centeredEven hp hpc t
example {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t| =
      l1Norm p := (l1Norm_eq_integral_abs_realTrig_even hp hpc).symm
example {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p) (t : ℝ) :
    ((realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t : ℝ) :
        ℂ) =
      exp (-(((2 * m + 1 : ℕ) : ℂ) * t * I)) * p.eval (exp (2 * (t : ℂ) * I)) := by
  rw [← oddCoeff_eq']; exact realTrig_centeredOdd (odd_two_mul_add_one m) hp hpc t
example {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        |realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t| =
      l1Norm p := by
  rw [← oddCoeff_eq']
  exact (l1Norm_eq_integral_abs_realTrig_odd (odd_two_mul_add_one m) hp hpc).symm

-- §4.2 `taylorCoeff_tanHerglotz_pos`
example {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {d : ℕ} (h0 : 0 ≤ fourierCoeffR σ 0)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) {k : ℕ} (hkd : k ≤ d)
    (hpos : 0 < fourierCoeffR σ k) : 0 < taylorCoeff (tanHerglotz σ) k :=
  lemma4_6_pos hσm hσ h0 hk hkd hpos

-- §4.1 item 3 (`lemma4_6` with real `μ`)
example {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (ξ₀ : ℝ) (ξ : ℕ → ℂ)
    (hμr : ((((fourierCoeffR σ 0).re * Real.sign ξ₀ : ℝ)) : ℂ) = fourierCoeffR σ 0 * ph ξ₀)
    (hμ : ((|(fourierCoeffR σ 0).re * Real.sign ξ₀| : ℝ) : ℂ) ≤ fourierCoeffR σ 0)
    (hq : ∀ k ∈ Finset.Icc 1 d, (‖fourierCoeffR σ k * ph (ξ k)‖ : ℂ) ≤ fourierCoeffR σ k) :
    ∀ k ≤ d, (‖taylorCoeff (tanTrigPhase σ d ξ₀ ξ) k‖ : ℂ) ≤ taylorCoeff (tanHerglotz σ) k := by
  intro k hk'
  have := (lemma4_6 hσm hσ hμ hq k hk').2
  rw [hμr] at this
  exact this

-- §3 odd Toeplitz step via `lemma7_6` and M03's `norm_eq_of_opNorm_toeplitz_eq`
example {m : ℕ} {α η : ℕ → ℂ}
    (hα0 : ∀ j ≤ m, α (2 * j) = 0) (hη0 : ∀ j ≤ m, η (2 * j) = 0)
    (hpos : ∀ j ≤ m, 0 < α (2 * j + 1))
    (hle : ∀ j ≤ m, (‖η (2 * j + 1)‖ : ℂ) ≤ α (2 * j + 1))
    (hη : opNorm (toeplitz (2 * m + 1) η) = 1) (hα : opNorm (toeplitz (2 * m + 1) α) ≤ 1)
    {j : ℕ} (hj : j ≤ m) : (‖η (2 * j + 1)‖ : ℂ) = α (2 * j + 1) := by
  rw [lemma7_6 hη0] at hη
  rw [lemma7_6 hα0] at hα
  have h1 := opNorm_toeplitz_le_of_norm_le (d := m) (c := fun k => η (2 * k + 1))
    (a := fun k => α (2 * k + 1)) hle
  exact norm_eq_of_opNorm_toeplitz_eq (a := fun k => α (2 * k + 1))
    (c := fun k => η (2 * k + 1)) hpos hle (le_antisymm (hα.trans hη.ge) h1) j hj

-- §8.5 `even_norm_eta_eq_alpha` (with M03's lemma)
example {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    {k : ℕ} (hk : k ≤ m) :
    (‖taylorCoeff (tanTrigPhase (sigmaEven m (dirichlet (2 * m))) m (p.coeff m).re
        (fun i => p.coeff (m + i))) k‖ : ℂ) =
      taylorCoeff (tanHerglotz (sigmaEven m (dirichlet (2 * m)))) k := by
  have hσm := measurable_sigmaEven m (dirichlet (2 * m))
  have hσ := abs_sigmaEven_le m (dirichlet (2 * m))
  have h0 := (fourierCoeffR_sigmaEven_dirichlet_pos (m := m) (Nat.zero_le m)).le
  have h1 := fourierCoeffR_sigmaEven_dirichlet_lt_one hm
  have hk' : ∀ k ∈ Finset.Icc 1 m, 0 ≤ fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k :=
    fun k hk => (fourierCoeffR_sigmaEven_dirichlet_pos (Finset.mem_Icc.mp hk).2).le
  have heq' : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      |realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t| =
      (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re * |(p.coeff m).re| +
        2 * ∑ k ∈ Finset.Icc 1 m,
          (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).re * ‖p.coeff (m + k)‖ := by
    rw [even_integral_abs_realTrig hp hpc, heq, sum_beta_dirichlet_even hpc]
  obtain ⟨hη, hα, hle⟩ := alpha_eta_of_equality hσm hσ h0 h1 hk' _ _
    (even_exists_realTrig_ne_zero hp0 hp hpc) heq'
  have hpos : ∀ j ≤ m, 0 < taylorCoeff (tanHerglotz (sigmaEven m (dirichlet (2 * m)))) j :=
    fun j hj => taylorCoeff_tanHerglotz_pos hσm hσ h0 hk' hj
      (fourierCoeffR_sigmaEven_dirichlet_pos hj)
  have hle' := opNorm_toeplitz_le_of_norm_le (d := m) hle
  exact norm_eq_of_opNorm_toeplitz_eq hpos hle (le_antisymm (hα.trans hη.ge) hle') k hk

-- §8.7 the `lemma7_4` call of `even_phase` (side conditions left as hypotheses)
example {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    (hx0 : 0 ≤ π / 4 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re)
    (hx : π / 4 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re < π / 2)
    (hxB : (π : ℂ) / 4 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0 *
      ph ((p.coeff m).re : ℂ)) =
      ((π / 4 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re : ℝ) : ℂ))
    (huv : ∀ k ∈ Finset.Icc 1 m, ‖(π : ℂ) / 2 *
      (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * ph (p.coeff (m + k)))‖ ≤
        π / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).re)
    (hv1 : 0 < π / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 1).re)
    (hpar : π / 4 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re = 0 →
      ∀ k ∈ Finset.Icc 1 m, Even k →
        π / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).re = 0) :
    ∃ θ : ℝ, ∀ k ∈ Finset.Icc 1 m,
      (π : ℂ) / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k * ph (p.coeff (m + k))) =
        ((π / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).re : ℝ) : ℂ) *
          exp ((k : ℂ) * θ * I) := by
  have hσm := measurable_sigmaEven m (dirichlet (2 * m))
  have hσ := abs_sigmaEven_le m (dirichlet (2 * m))
  have hk' : ∀ k ∈ Finset.Icc 1 m, 0 ≤ fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k :=
    fun k hk => (fourierCoeffR_sigmaEven_dirichlet_pos (Finset.mem_Icc.mp hk).2).le
  exact lemma7_4 (N := m)
    (x := π / 4 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re)
    (u := fun i => (π : ℂ) / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) i *
      ph (p.coeff (m + i))))
    (v := fun i => π / 2 * (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) i).re)
    hx0 hx huv hv1 hpar (by
      intro k hk
      rw [← tanTrigPhase_eq (d := m) (ξ := fun i => p.coeff (m + i)) hxB,
        ← taylorCoeff_tanHerglotz_eq hσm hσ hk' rfl (Finset.mem_Icc.mp hk).2]
      exact even_norm_eta_eq_alpha hm hp0 hp hpc heq (Finset.mem_Icc.mp hk).2)

-- §8.9 `lemma7_5_of_pos`
example {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 2 * m) (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖)
    (hpos : 0 < (p.coeff m).re) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m)).eval (exp (↑θ * I) * z) := by
  obtain ⟨θ, hθ⟩ := even_phase hm hp0 hp hpc heq hpos
  obtain ⟨c, hc, h⟩ := exists_eq_const_mul_dirichlet hp0 hp θ
    (fun j hj => even_roots hp hpc heq hpos.le hθ hj)
  exact ⟨c, hc, θ, h⟩

-- §8.10 `lemma7_5` (with M01's `coeff_reflect_of_conjRecip_eq`)
example {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m)).eval (exp (↑θ * I) * z) := by
  have hre : (p.coeff m).im = 0 := by
    have := coeff_reflect_of_conjRecip_eq hpc (j := m) (by omega)
    rw [show 2 * m - m = m by omega] at this
    exact Complex.conj_eq_iff_im.mp this.symm
  rcases lt_trichotomy (p.coeff m).re 0 with h | h | h
  · have hpc' : conjRecip (2 * m) (-p) = -p := by
      have := conjRecip_C_mul (2 * m) (-1) p
      simpa [hpc] using this
    obtain ⟨c, hc, θ, hθ⟩ := lemma7_5_of_pos hm (neg_ne_zero.mpr hp0)
      (by rwa [Polynomial.natDegree_neg]) hpc' (by simpa [l1Norm_neg] using heq)
      (by simpa using h)
    refine ⟨-c, neg_ne_zero.mpr hc, θ, fun z => ?_⟩
    have := hθ z
    simp only [Polynomial.eval_neg] at this
    linear_combination -this
  · exact absurd (Complex.ext h hre) (even_coeff_ne_zero hm hp0 hp hpc heq)
  · exact lemma7_5_of_pos hm hp0 hp hpc heq h

-- §9.7 `lemma7_7`
example {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m + 1)).eval (exp (↑θ * I) * z) := by
  obtain ⟨τ, hτ⟩ := odd_phase hp0 hp hpc heq
  obtain ⟨c, hc, h⟩ := exists_eq_const_mul_dirichlet hp0 hp (2 * τ)
    (fun j hj => odd_roots hp hpc heq hτ hj)
  exact ⟨c, hc, 2 * τ, h⟩

-- §10.3 `eq_const_mul_dirichlet_of_conjRecip`
example {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet n).eval (exp ((θ : ℂ) * I) * z) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact lemma7_5 (by omega) hp0 hp hpc heq
  · exact lemma7_7 hp0 hp hpc heq

-- §10.4 `exists_Qθ_eq_zero` (skeleton; the norm facts as hypotheses)
example {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖)
    (hexp : exp ((Complex.arg (-p.coeff 0 / conj (p.coeff n)) : ℂ) * I) =
      -p.coeff 0 / conj (p.coeff n))
    (hcn : conj (p.coeff n) ≠ 0) :
    ∃ θ₀ : ℝ, Qθ n p θ₀ = 0 := by
  refine ⟨Complex.arg (-p.coeff 0 / conj (p.coeff n)), ?_⟩
  by_contra hQ
  have hE := l1Norm_Qθ_eq_weightedCoeff_of_eq (isRefPoly_dirichlet n)
    (fun j hj => (lemma7_1_pos hj).le) hp heq (Complex.arg (-p.coeff 0 / conj (p.coeff n)))
  obtain ⟨c, hc, τ, hz⟩ := eq_const_mul_dirichlet_of_conjRecip hn hQ (natDegree_Qθ_le hp _)
    (conjRecip_Qθ hp _) hE
  have h0 := hz 0
  rw [mul_zero, eval_dirichlet_zero, mul_one, ← Polynomial.coeff_zero_eq_eval_zero,
    coeff_Qθ_eq_mul n p _ (Nat.zero_le n), hexp, Nat.sub_zero] at h0
  apply hc
  rw [← h0]
  field_simp
  ring

-- §10.5 `conjRecip_rotate_of_Qθ_eq_zero` (exponential identity: Appendix B.3)
example {n : ℕ} {p : ℂ[X]} {θ₀ : ℝ} (h : Qθ n p θ₀ = 0)
    (hlam : conj (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) * -exp (-((θ₀ : ℂ) * I)) =
      exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) :
    conjRecip n (C (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) * p) =
      C (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) * p := by
  rw [conjRecip_C_mul, conjRecip_eq_of_Qθ_eq_zero h, ← mul_assoc, ← Polynomial.C_mul, hlam]

-- §10.8 `corollary1_2_eq_iff` (with M01's `l1Norm_eq_of_eval_eq`)
example {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) :
    l1Norm p = l1Norm (dirichlet n) ↔
      ∃ γ τ : ℝ, ∀ z, p.eval z = exp (↑γ * I) * (dirichlet n).eval (exp (↑τ * I) * z) := by
  constructor
  · intro h
    obtain ⟨h1, heq⟩ := norm_coeff_eq_one_of_l1Norm_eq hp ha h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact corollary1_2_forward_zero hp (h1 0 le_rfl)
    · exact corollary1_2_forward_of_pos hn hp h1 heq
  · rintro ⟨γ, τ, h⟩
    rw [l1Norm_eq_of_eval_eq h, Complex.norm_exp_ofReal_mul_I, one_mul]

-- §10.9 `corollary1_2_unique`
example {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) (h0 : p.coeff 0 = 1) (h1 : p.coeff 1 = 1) :
    l1Norm p = l1Norm (dirichlet n) ↔ p = dirichlet n := by
  constructor
  · intro h
    obtain ⟨γ, τ, hz⟩ := (corollary1_2_eq_iff hp ha).mp h
    exact eq_dirichlet_of_eval_eq hn hz h0 h1
  · rintro rfl; rfl
```

### 13.2 Complete proofs from the referee report (`rv6`, Appendix B)

#### B.1 Jump steps through M11's jump lemmas (§8.8, §9.6)

```lean
example {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) {θ : ℝ}
    (hint : ∫ t in (0 : ℝ)..2 * π, realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t *
      sigmaEven m (dirichlet (2 * m)) (t + θ) =
      ∫ t in (0 : ℝ)..2 * π, |realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t|)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (2 * m)) :
    p.eval (exp (((2 * π * j / ((2 * m : ℕ) + 1) - θ : ℝ) : ℂ) * I)) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
  have hi : i < 2 * m := by have := (Finset.mem_Icc.mp hj).2; omega
  have hz := realTrig_eq_zero_of_jump (measurable_sigmaEven _ _) (sigmaEven_periodic _ _)
    (abs_sigmaEven_le _ _) hint (by positivity) (neg_one_pow_eq_or ℝ i)
    (sigmaEven_dirichlet_jump hi).1 (sigmaEven_dirichlet_jump hi).2
  have := even_realTrig_eq hp hpc (2 * π * (i + 1) / (2 * m + 1) - θ)
  rw [hz, Complex.ofReal_zero] at this
  have h2 := (mul_eq_zero.mp this.symm).resolve_left (Complex.exp_ne_zero _)
  convert h2 using 4
  push_cast
  ring

example {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p) {τ : ℝ}
    (hint : ∫ t in (0 : ℝ)..2 * π,
      realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t *
      sigmaOdd (2 * m + 1) (dirichlet (2 * m + 1)) (t + τ) =
      ∫ t in (0 : ℝ)..2 * π,
        |realTrig (2 * m + 1) 0 (fun i => if Even i then 0 else p.coeff (m + 1 + i / 2)) t|)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (2 * m + 1)) :
    p.eval (exp (((2 * π * j / ((2 * m + 1 : ℕ) + 1) - 2 * τ : ℝ) : ℂ) * I)) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
  have hi : i < 2 * m + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
  have hz := realTrig_eq_zero_of_jump (measurable_sigmaOdd _ _) (sigmaOdd_periodic _ _)
    (abs_sigmaOdd_le _ _) hint (by positivity) (neg_one_pow_eq_or ℝ i)
    (sigmaOdd_dirichlet_jump hi).1 (sigmaOdd_dirichlet_jump hi).2
  have := odd_realTrig_eq hp hpc (π * (i + 1) / ((2 * m + 1 : ℕ) + 1) - τ)
  rw [hz, Complex.ofReal_zero] at this
  have h2 := (mul_eq_zero.mp this.symm).resolve_left (Complex.exp_ne_zero _)
  convert h2 using 3
  push_cast
  ring
```

#### B.2 `taylorCoeff_eq_zero_of_odd` and `herglotz_neg` (§2.1, §2.2)

```lean
example {f : ℂ → ℂ} (hf : ∀ z, f (-z) = -f z) {k : ℕ} (hk : Even k) : taylorCoeff f k = 0 := by
  have h1 := iteratedDeriv_comp_neg k f 0
  have h2 : (fun x => f (-x)) = fun x => -f x := funext hf
  rw [h2, iteratedDeriv_fun_neg, neg_zero, hk.neg_one_pow, one_smul] at h1
  have : iteratedDeriv k f 0 = 0 := by linear_combination -h1 / 2
  simp [taylorCoeff, this]

example {σ : ℝ → ℝ} (hanti : ∀ t, σ (t + π) = -σ t) (z : ℂ) :
    herglotz σ (-z) = -herglotz σ z := by
  set F : ℂ → ℝ → ℂ := fun w t => (σ t : ℂ) * ((exp (↑t * I) + w) / (exp (↑t * I) - w)) with hF
  have hper : ∀ t, σ (t + 2 * π) = σ t := fun t => by
    have := hanti (t + π); rw [hanti t, neg_neg] at this; rw [← this]; ring_nf
  have h2 : Function.Periodic (F z) (2 * π) := fun t => by
    simp only [hF]
    rw [hper t]
    congr 2 <;> · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift : ∫ t in (0 : ℝ)..2 * π, F z t = ∫ t in (0 : ℝ)..2 * π, F z (t + π) := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π) π]
    simpa using h2.intervalIntegral_add_eq 0 π
  have hpt : ∀ t, F z (t + π) = -F (-z) t := fun t => by
    simp only [hF]
    rw [hanti t]
    have : exp (((t + π : ℝ) : ℂ) * I) = -exp (↑t * I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [this]
    have h3 : (-exp (↑t * I) + z) / (-exp (↑t * I) - z) =
        (exp (↑t * I) + -z) / (exp (↑t * I) - -z) := by
      rw [show -exp (↑t * I) + z = -(exp (↑t * I) + -z) by ring,
        show -exp (↑t * I) - z = -(exp (↑t * I) - -z) by ring, neg_div_neg_eq]
    rw [h3]; push_cast; ring
  have : herglotz σ z = -herglotz σ (-z) := by
    simp only [herglotz]
    change _ * ∫ t in (0 : ℝ)..2 * π, F z t = -(_ * ∫ t in (0 : ℝ)..2 * π, F (-z) t)
    rw [hshift]
    simp only [hpt, intervalIntegral.integral_neg]
    ring
  rw [this, neg_neg]
```

#### B.3 Root counting `exists_eq_const_mul_dirichlet` (§6.1) and the `λ` identity (§10.5)

```lean
example {n : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ n)
    (θ : ℝ) (hroot : ∀ j ∈ Finset.Icc 1 n,
      p.eval (exp (((2 * π * j / (n + 1) - θ : ℝ) : ℂ) * I)) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, p.eval z = c * (dirichlet n).eval (exp ((θ : ℂ) * I) * z) := by
  set f : Fin (n + 1) → ℂ := fun j => exp (((2 * π * ((j : ℕ) : ℝ) / (n + 1) - θ : ℝ) : ℂ) * I)
    with hf
  set q := (dirichlet n).comp (C (exp ((θ : ℂ) * I)) * X) with hq
  have hqe : ∀ z, q.eval z = (dirichlet n).eval (exp ((θ : ℂ) * I) * z) := fun z => by
    simp [hq, Polynomial.eval_comp]
  have hrot : ∀ j : Fin (n + 1), exp ((θ : ℂ) * I) * f j =
      exp (((2 * π * ((j : ℕ) : ℝ) / (n + 1) : ℝ) : ℂ) * I) := fun j => by
    simp only [hf]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hN : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  set c := p.eval (f 0) / ((n : ℂ) + 1) with hc
  have heval : ∀ j, p.eval (f j) = (C c * q).eval (f j) := by
    intro j
    rw [eval_mul, eval_C, hqe, hrot]
    by_cases hj : (j : ℕ) = 0
    · have : j = 0 := Fin.ext hj
      subst this
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, eval_dirichlet_one, hc]
      field_simp
    · rw [hroot j (Finset.mem_Icc.mpr ⟨by omega, by have := j.is_le; omega⟩),
        dirichlet_eval_exp_two_pi (by omega) (by have := j.is_le; omega), mul_zero]
  have hcard : max p.natDegree (C c * q).natDegree < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    have := (Polynomial.natDegree_C_mul_le c q).trans (natDegree_dirichlet_comp_le n _)
    omega
  have hpq := Polynomial.eq_of_natDegree_lt_card_of_eval_eq p (C c * q)
    (injective_exp_two_pi_mul_div n θ) heval hcard
  refine ⟨c, fun h0 => hp0 (by rw [hpq, h0, C_0, zero_mul]), fun z => ?_⟩
  rw [hpq, eval_mul, eval_C, hqe]

example (θ₀ : ℝ) : conj (exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I)) * -exp (-((θ₀ : ℂ) * I)) =
    exp ((((π - θ₀) / 2 : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    show -exp (-((θ₀ : ℂ) * I)) = exp (π * I) * exp (-((θ₀ : ℂ) * I)) by
      rw [Complex.exp_pi_mul_I]; ring, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring
```

#### B.4 Truncation bridge (§4.3)

```lean
theorem tc_const_add_sum_pow (x : ℂ) (c : ℕ → ℂ) {N k : ℕ} (hk : k ≤ N) :
    taylorCoeff (fun z => x + ∑ i ∈ Finset.Icc 1 N, c i * z ^ i) k =
      if k = 0 then x else c k := by
  set P : ℂ[X] := C x + ∑ i ∈ Finset.Icc 1 N, C (c i) * X ^ i with hP
  have hF : (fun z => x + ∑ i ∈ Finset.Icc 1 N, c i * z ^ i) = fun z => P.eval z := by
    funext z; simp [hP, Polynomial.eval_finsetSum]
  have han : AnalyticAt ℂ (fun z => P.eval z) 0 := (AnalyticOnNhd.eval_polynomial P) 0 trivial
  rw [hF, (hasJet_iff_taylorCoeff han).mp (hasJet_polynomial P N) k hk]
  simp only [hP, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [Finset.sum_ite_eq]; simp [h0, Finset.mem_Icc]; omega

theorem tc_mul_herglotz {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) (k : ℕ) :
    taylorCoeff (fun z => ↑π / 4 * herglotz σ z) k =
      if k = 0 then ↑π / 4 * fourierCoeffR σ 0 else ↑π / 2 * fourierCoeffR σ k := by
  simp only [taylorCoeff, iteratedDeriv_const_mul_field, mul_div_assoc]
  have := taylorCoeff_herglotz hσm hσ k
  simp only [taylorCoeff] at this
  rw [this]; split_ifs <;> ring

example {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {N : ℕ} (hk : ∀ k ∈ Finset.Icc 1 N, 0 ≤ fourierCoeffR σ k) {x : ℝ}
    (hx : π / 4 * (fourierCoeffR σ 0).re = x) {k : ℕ} (hkN : k ≤ N) :
    taylorCoeff (tanHerglotz σ) k =
      taylorCoeff (fun z => Complex.tan ((x : ℂ) +
        ∑ i ∈ Finset.Icc 1 N, ((π / 2 * (fourierCoeffR σ i).re : ℝ) : ℂ) * z ^ i)) k := by
  set F₁ : ℂ → ℂ := fun z => ↑π / 4 * herglotz σ z
  set F₂ : ℂ → ℂ := fun z => (x : ℂ) +
    ∑ i ∈ Finset.Icc 1 N, ((π / 2 * (fourierCoeffR σ i).re : ℝ) : ℂ) * z ^ i
  have h0r : fourierCoeffR σ 0 = ((fourierCoeffR σ 0).re : ℂ) := by
    rw [fourierCoeffR_zero]; simp
  have h₁ : AnalyticAt ℂ F₁ 0 :=
    analyticAt_const.mul ((differentiableOn_herglotz hσm hσ).analyticAt
      (Metric.ball_mem_nhds 0 one_pos))
  have h₂ : AnalyticAt ℂ F₂ 0 := by
    apply Differentiable.analyticAt; fun_prop
  have h : ∀ j ≤ N, taylorCoeff F₁ j = taylorCoeff F₂ j := by
    intro j hj
    rw [tc_mul_herglotz hσm hσ, tc_const_add_sum_pow _ _ hj]
    split_ifs with hj0
    · rw [← hx]; push_cast; rw [← h0r]
    · have hj' : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hj⟩
      obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hk j hj')
      have hjr : fourierCoeffR σ j = ((fourierCoeffR σ j).re : ℂ) :=
        Complex.ext (by simp) (by simp [him])
      push_cast; rw [← hjr]
  have hF10 : F₁ 0 = x := by
    simp only [F₁, herglotz_zero]; rw [← hx]; push_cast; rw [← h0r]
  have hψ : AnalyticAt ℂ Complex.tan (F₁ 0) := by
    rw [hF10]
    apply analyticAt_tan
    rw [← Complex.ofReal_cos]
    have hle : |(fourierCoeffR σ 0).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (norm_fourierCoeffR_le hσ 0)
    have : |x| < π / 2 := by
      rw [← hx, abs_mul, abs_of_pos (by positivity : (0:ℝ) < π / 4)]
      nlinarith [Real.pi_pos]
    exact_mod_cast (Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le x], by
      linarith [le_abs_self x]⟩).ne'
  exact lemmaB_2 (ψ := Complex.tan) h₁ h₂ h hψ k hkN
```

#### B.5 `re_mul_conj_of_phase` and `integral_realTrig_mul_shift_eq` (§5.1)

```lean
theorem rmcp {ξ s e : ℂ} (hs : s.im = 0) (h : s * ph ξ = s * e) :
    (ξ * conj (e * s)).re = s.re * ‖ξ‖ := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · have he : ph ξ = e := mul_left_cancel₀ hs0 h
    have hsr : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [hs])
    rw [← he, map_mul, hsr, Complex.conj_ofReal, ← mul_assoc, mul_conj_ph]
    simp [mul_comm]

example {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσp : Function.Periodic σ (2 * π)) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ} {ξ₀ : ℝ} {ξ : ℕ → ℂ}
    (hξ₀ : 0 ≤ ξ₀) (hreal : ∀ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).im = 0) {θ : ℝ}
    (hphase : ∀ k ∈ Finset.Icc 1 d,
      fourierCoeffR σ k * ph (ξ k) = fourierCoeffR σ k * exp ((k : ℂ) * θ * I))
    (heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| =
      (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖) :
    ∫ t in (0 : ℝ)..2 * π, realTrig d ξ₀ ξ t * σ (t + θ) =
      ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by
  have h1 := integral_realTrig_mul d ξ₀ ξ (σ := fun t => σ (t + θ)) (intervalIntegrable_of_abs_le
    (hσm.comp (measurable_add_const θ)) (fun t => hσ (t + θ)) 0 (2 * π))
  have h0 : fourierCoeffR (fun t => σ (t + θ)) 0 = fourierCoeffR σ 0 := by
    rw [fourierCoeffR_shift hσp θ 0]; simp
  have hk : ∀ k ∈ Finset.Icc 1 d,
      (ξ k * conj (fourierCoeffR (fun t => σ (t + θ)) k)).re = (fourierCoeffR σ k).re * ‖ξ k‖ := by
    intro k hk
    rw [fourierCoeffR_shift hσp θ k]
    push_cast
    exact rmcp (hreal k hk) (hphase k hk)
  rw [abs_of_nonneg hξ₀] at heq
  rw [h0, Finset.sum_congr rfl hk, mul_comm ξ₀, ← heq] at h1
  have h2π : (2 * π)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact mul_left_cancel₀ h2π h1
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
(blueprint M13, §§1–6):

* the functions `G = tan(π H_*/4)` (`tanHerglotz`) and `b = tan(π h/4)` of Lemma 7.3
  (`tanTrigPhase`), whose Taylor coefficients are the `α_k` and `η_k` of the paper;
* odd functions have vanishing even Taylor coefficients (`taylorCoeff_eq_zero_of_odd`), and the
  oddness of `G` and `b` in the odd case (`tanHerglotz_neg`, `tanTrigPhase_neg`);
* the odd Toeplitz rigidity step `‖T_{2m+1}(η)‖ = 1 ≥ ‖T_{2m+1}(α)‖ ⇒ |η_{2j+1}| = α_{2j+1}`
  (`norm_eq_of_opNorm_toeplitz_odd`; the even step is M03's `norm_eq_of_opNorm_toeplitz_eq`);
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

/-- The Schur function `G = tan(π H_* / 4)` of (4.6), `H_* = herglotz σ`; its Taylor coefficients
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

/-- Positivity of the Taylor coefficients of `G` (TeX lines 1197 and 1430, a gap of the paper):
`α_k > 0` whenever `σ̂(k) > 0`, `k ≤ d`.  An alias of M08's `lemma4_6_pos` (same hypotheses;
`tanHerglotz σ` unfolds to M08's function). -/
theorem taylorCoeff_tanHerglotz_pos {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1)
    {d : ℕ} (h0 : 0 ≤ fourierCoeffR σ 0)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) {k : ℕ} (hkd : k ≤ d)
    (hpos : 0 < fourierCoeffR σ k) : 0 < taylorCoeff (tanHerglotz σ) k := by
  sorry

/-- Taylor coefficients of the polynomial function `x + ∑_{i=1}^N c_i z^i`. -/
private theorem taylorCoeff_const_add_sum_pow (x : ℂ) (c : ℕ → ℂ) {N k : ℕ} (hk : k ≤ N) :
    taylorCoeff (fun z => x + ∑ i ∈ Finset.Icc 1 N, c i * z ^ i) k = if k = 0 then x else c k := by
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

/-- The computation (7.18) / (7.25) (TeX lines 1234–1247 and 1455–1463): if the phases of the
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
centred trigonometric polynomial (3.1) `e^{-imt} p(e^{it})`.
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

/-- The weighted sum of Proposition 5.1 in centred form (TeX lines 1182–1185):
`∑_j β_j |a_j| = σ̂_*(0)|a_m| + 2 ∑_{k=1}^m σ̂_*(k)|a_{m+k}|`. -/
theorem sum_beta_dirichlet_even {m : ℕ} {p : ℂ[X]} (hpc : conjRecip (2 * m) p = p) :
    ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖ =
      (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) 0).re * |(p.coeff m).re| +
        2 * ∑ k ∈ Finset.Icc 1 m,
          (fourierCoeffR (sigmaEven m (dirichlet (2 * m))) k).re * ‖p.coeff (m + k)‖ := by
  sorry

/-- `T(t) = e^{-imt} p(e^{it})` (3.1). -/
theorem even_realTrig_eq {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) (t : ℝ) :
    ((realTrig m (p.coeff m).re (fun i => p.coeff (m + i)) t : ℝ) : ℂ) =
      exp (-((m : ℂ) * t * I)) * p.eval (exp ((t : ℂ) * I)) := by
  sorry

/-- `‖T‖_{L¹} = ‖p‖_{L¹}` (3.2). -/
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

/-- The claim `|η_k| = α_k`, `0 ≤ k ≤ m` (7.16) (TeX lines 1206–1213). -/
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

/-- The phases (7.17) (TeX lines 1217–1232): if moreover `a_m > 0`, then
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

/-- The coefficient function `ξ` of the odd case is M09's `oddCoeff (2m+1) p`
(`(2m + 1 + k)/2 = m + 1 + ⌊k/2⌋` for odd `k`). -/
private theorem oddCoeff_eq (m : ℕ) (p : ℂ[X]) :
    oddCoeff (2 * m + 1) p = fun i => if Even i then 0 else p.coeff (m + 1 + i / 2) := by
  sorry

/-- `σ̂_n(k) = β_{(n+k)/2}(D_n)` for odd `k ≤ n` and `0` for even `k ≤ n` ((5.7) with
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

/-- The claim `|η_k| = α_k`, `1 ≤ k ≤ n` (7.23) (TeX lines 1418–1434), and also for even `k`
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

/-- The phases (7.24) (TeX lines 1436–1453): `σ̂_n(k) ph(ξ_k) = σ̂_n(k) e^{ikτ}`, `1 ≤ k ≤ n`,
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
`‖p‖_{L¹} = ‖D_n‖_{L¹}` forces `|a_j| = 1` and equality in (1.3); then every `Q_θ` attains
equality in Proposition 5.1 (`l1Norm_Qθ_eq_weightedCoeff_of_eq`, M10: the defect `E(θ)` vanishes);
at the `θ₀` killing the constant coefficient of `Q_{θ₀}`, Lemmas 7.5/7.7 force `Q_{θ₀} = 0`, i.e.
`p^* = -e^{-iθ₀} p` (`conjRecip_eq_of_Qθ_eq_zero`, M10), and Lemmas 7.5/7.7 applied to `λ p`,
`λ² = -e^{-iθ₀}`, conclude.
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-! ### Preliminaries -/

/-- Equality in (1.4) forces `|a_j| = 1` (7.26) and equality in (1.3) (7.27)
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

/-! ### The vanishing `Q_{θ₀} = 0` -/

/-- `Q_{θ₀} = 0` for `e^{iθ₀} = -a_0 / conj(a_n)` (TeX lines 1557–1572, with `j = 0`). -/
theorem exists_Qθ_eq_zero {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (h1 : ∀ j ≤ n, ‖p.coeff j‖ = 1)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta (dirichlet n) j).re * ‖p.coeff j‖) :
    ∃ θ₀ : ℝ, Qθ n p θ₀ = 0 := by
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

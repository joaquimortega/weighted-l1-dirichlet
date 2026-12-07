# M10 — `WeightedL1/Arbitrary.lean`: arbitrary complex polynomials, Theorem 1.3

Blueprint author: E.  Paper (snapshot `literature/main_2026-12-07.tex`): §2.3 (pp. 11–13, TeX
731–885: (2.26), Lemma 2.9, Proposition 2.10, (2.27), (2.28), proof of Theorem 1.3), Theorem 1.3
(p. 2, TeX 135–154), Lemma B.3 (p. 27, TeX 1802–1808; the December 7 version omits its proof,
which in the November 30 version used (B.8), (B.9)), and the parts of the proof of
Theorem 1.2 (pp. 22–24, TeX 1482–1604: (3.27), (3.29), continuity of `E`) that module M13
needs from here.

## 1. Header

**Depends on** (forms re-checked with `#check` against the merged tree, `main` `004af34`):

* **M00 `Defs.lean`**: `l1Norm`, `beta`, `IsRefPoly`, `conjRecip`.
* **M01 `WeightedL1/Fourier.lean` (owner A)**:
  * `coeff_conjRecip (n p j) : (conjRecip n p).coeff j = if j ≤ n then conj (p.coeff (n - j))
    else 0`;
  * `natDegree_conjRecip_le (n p) : (conjRecip n p).natDegree ≤ n`;
  * `conjRecip_conjRecip {n p} (hp : p.natDegree ≤ n) : conjRecip n (conjRecip n p) = p`;
  * `conjRecip_add (n p q) : conjRecip n (p + q) = conjRecip n p + conjRecip n q`,
    `conjRecip_C_mul (n c p) : conjRecip n (C c * p) = C (conj c) * conjRecip n p`;
  * `conjRecip_eval_circle {n p} (hp : p.natDegree ≤ n) (t) :
    (conjRecip n p).eval (exp (↑t * I)) = exp (↑n * ↑t * I) * conj (p.eval (exp (↑t * I)))`;
  * `l1Norm_neg (p) : l1Norm (-p) = l1Norm p`;
  * `IsRefPoly.im_coeff (hR) (j) : (R.coeff j).im = 0`.
* **M02 `WeightedL1/Weights.lean` (owner A)**: `lemmaA_1_im`, `lemmaA_1_symm`, `lemmaA_2`,
  `lemmaA_3` (pinned); `IsRefPoly.beta_symm (hR) {j} (hj : j ≤ n) : beta R (n - j) = beta R j`
  (or `lemmaA_1_symm hR.natDegree_le hR.im_coeff hR.coeff_symm hj`).
* **M09 `WeightedL1/ConjRecip.lean` (owner E)**: `proposition2_8`.

**Provides** (README §5 names in bold): **`Qθ`** (definition, skeleton), `eval_Qθ`,
`coeff_Qθ_apply`, **`coeff_Qθ`**, `coeff_Qθ_eq_mul`, `norm_coeff_Qθ`, `continuous_coeff_Qθ`,
`natDegree_Qθ_le`, **`conjRecip_Qθ`**, `Qθ_add_two_pi`, `conjRecip_eq_of_Qθ_eq_zero`,
`re_mul_conj_exp_mul`, `norm_add_exp_mul_sq`, `integral_abs_cos_half`, `norm_add_exp_mul_ge`,
`norm_add_exp_mul_eq_of_norm_eq`, `continuous_norm_add_exp_mul`, `integral_norm_add_exp_mul_ge`,
`integral_norm_add_exp_mul_of_norm_eq`, `integral_norm_add_exp_mul_gt`, **`lemmaB_3`**,
`norm_eval_Qθ_circle`, `integral_norm_eval_Qθ_circle`, `continuous_norm_eval_Qθ`,
**`continuous_l1Norm_Qθ`**, `integral_integral_norm_eval_Qθ_swap`, **`lemma2_9`**,
`integral_l1Norm_Qθ`, `weightedCoeff_Qθ_le`, `continuous_weightedCoeff_Qθ`,
`integral_norm_coeff_Qθ_ge`, `sum_mul_norm_coeff_reflect`, `integral_weightedCoeff_Qθ_ge`,
`integral_weightedCoeff_Qθ_le`, **`theorem1_3_weighted`**, `l1Norm_Qθ_eq_weightedCoeff_of_eq`,
**`theorem1_3_eq`**, `natDegree_add_C_mul_X_pow_le`, `norm_coeff_le_norm_coeff_add_C_mul_X_pow`,
`re_beta_nonneg_of_forall_le`, **`theorem1_3`**.

**For owner F (Theorem 1.2, M13)**, the chain (3.27) is available as:
`weightedCoeff_Qθ_le` (`E(θ) ≥ 0`), `continuous_l1Norm_Qθ`, `continuous_weightedCoeff_Qθ`
(continuity of `E`), `integral_weightedCoeff_Qθ_ge` (the second inequality, for any nonnegative
symmetric weights), `integral_l1Norm_Qθ` (Lemma 2.9), and the packaged conclusion
`l1Norm_Qθ_eq_weightedCoeff_of_eq` (`E(θ) = 0` for **every** `θ ∈ ℝ`, not only `[0, 2π]`); then
`coeff_Qθ_eq_mul` (vanishing coefficient at `θ₀`), `natDegree_Qθ_le`, `conjRecip_Qθ` (to apply
Lemmas 3.5/3.7 to `Q_{θ₀}`) and `conjRecip_eq_of_Qθ_eq_zero` ((3.29)).

Private helpers: `ofReal_norm_of_nonneg`, `eq_zero_of_periodic_of_integral_nonpos`,
`nonneg_of_hasDerivAt_of_forall_le`.

## 2. Overview

* `Q_θ = (e^{-iθ/2} p + e^{iθ/2} p*)/2` is conjugate reciprocal with coefficients
  `e^{-iθ/2}(a_j + e^{iθ} conj a_{n-j})/2`, `j ≤ n`.
* **Lemma B.3** is proved without polar coordinates for `a` and `b` (the proof of the November 30
  version uses them; the December 7 version omits the proof): with `c = conj b`,
  `ψ = arg(conj a · c)` and `φ = (θ + ψ)/2`,
  `|a + e^{iθ}c|² = (|a|+|c|)² cos²φ + (|a|-|c|)² sin²φ` (from `normSq_add` and
  `|u| e^{i arg u} = u`, valid also for `u = 0`), so `|a + e^{iθ}c| ≥ (|a|+|c|)|cos φ|` with
  equality for all `θ` iff `|a| = |c|`, and `∫₀^{2π}|cos((θ+ψ)/2)| dθ = 4`.  The shift by `ψ` is
  absorbed in the cosine (no separate periodicity argument for the integrand).  Strictness for
  `|a| ≠ |c|` uses continuity and the point `θ₀ = π - ψ ∈ [0, 2π)`.
* **Lemma 2.9** is reduced to the **equality case of Lemma B.3** (S, see §5): on the circle,
  `|Q_θ(e^{it})| = |P + e^{iθ} conj(e^{-int}P)|/2` with `P = p(e^{it})`, and
  `|e^{-int}P| = |P|`, so `∫₀^{2π}|Q_θ(e^{it})| dθ = 4|P|`.  No half-integer exponent `e^{-int/2}`
  and no `arg` of `e^{-int/2}p(e^{it})` is needed.  Fubini for the continuous integrand on
  `[0,2π]²` is `MeasureTheory.intervalIntegral_intervalIntegral_swap`.
* **Continuity** of `θ ↦ ‖Q_θ‖_{L¹}` is `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`
  (joint continuity of `(θ, t) ↦ |Q_θ(e^{it})|`), not the Lipschitz estimate of TeX 1527–1539.
* **Proposition 2.10** (= `theorem1_3_weighted`): exactly the paper's chain (2.28), with the
  integrability needed for monotonicity of the `θ`-integral supplied by continuity.
* **Theorem 1.3 (2) ⇒ (1)**: from `lemmaA_3` (derivative `Re β_j(R)` at `0`) and the right
  difference quotients being `≥ 0` (`HasDerivAt.tendsto_slope_zero_right`, `ge_of_tendsto`); the
  imaginary part vanishes by `lemmaA_1_im`.  **`theorem1_3_eq`** needs only `lemmaA_2` and
  `b_j ≥ 0`.
* For Theorem 1.2: if `‖p‖ = ∑ β_j(R)|a_j|` then `E(θ) = ‖Q_θ‖ - ∑ β_j|coeff_j Q_θ|` is
  continuous, `≥ 0`, `2π`-periodic (`Q_{θ+2π} = -Q_θ`) with `∫₀^{2π} E ≤ 0`, hence `E ≡ 0` on `ℝ`.

## 3. Detailed proofs

All "tested proof" snippets were compiled against plain `import Mathlib` (outside the project's
`module`/namespace context, with local copies of the definitions where needed); expect only
cosmetic adjustments.  Conventions as in M09 §3: never `congr` on sums of exponentials; prove exponent identities as
`have`s by `rw [← Complex.exp_add]; push_cast; ring_nf`.  Tested facts:
`‖exp (-(↑θ / 2 * I))‖ = 1` by `rw [Complex.norm_exp]; simp`;
`conj (exp (-(↑θ / 2 * I)) / 2) = exp (↑θ / 2 * I) / 2` and
`conj (exp (↑θ / 2 * I) / 2) = exp (-(↑θ / 2 * I)) / 2` by
`rw [map_div₀, ← Complex.exp_conj]; simp [map_mul, map_ofNat]`;
`conj (exp (-(↑n * ↑t * I))) = exp (↑n * ↑t * I)` by
`rw [← Complex.exp_conj]; congr 1; simp [map_mul]`.  Write `e := exp (-(↑θ / 2 * I))`,
`e' := exp (↑θ / 2 * I)`, `E := exp (↑θ * I)`; `e * E = e'` and `e * e' = 1`
(`← exp_add; ring_nf`, `exp_zero`).

### 3.1 The family `Q_θ`

* **`eval_Qθ`**: `rw [Qθ, eval_add, eval_C_mul, eval_C_mul]` (`Polynomial.eval_C_mul :
  eval x (C a * p) = a * eval x p`).
* **`coeff_Qθ_apply`**: `rw [Qθ, coeff_add, coeff_C_mul, coeff_C_mul]` (every `j`, no
  hypothesis).
* **`coeff_Qθ (hj : j ≤ n)`**: `rw [coeff_Qθ_apply, coeff_conjRecip, ite_eq_left hj]` (tested;
  do not use `if_pos`, deprecated in this Lean, use `ite_eq_left`/`ite_eq_right`).  (The
  hypothesis `j ≤ n` is essential: for `j > n` the true coefficient has no `conj a_{n-j}` term,
  while `n - j = 0` in `ℕ`.)
* **`coeff_Qθ_eq_mul (hj)`**: `rw [coeff_Qθ _ _ _ hj]`, then with `h : e * E = e'`:
  `rw [← h]; ring`.
* **`norm_coeff_Qθ (hj)`**: `rw [coeff_Qθ_eq_mul _ _ _ hj, norm_mul, norm_div, ‖e‖ = 1,
  Complex.norm_two]; ring` (`Complex.norm_two : ‖(2 : ℂ)‖ = 2`).
* **`continuous_coeff_Qθ`**: `simp only [coeff_Qθ_apply]; fun_prop`.
* **`natDegree_Qθ_le (hp)`**: `natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hp)
  ((natDegree_C_mul_le _ _).trans (natDegree_conjRecip_le n p))`.
* **`conjRecip_Qθ (hp)`** (TeX 739): `rw [Qθ, conjRecip_add, conjRecip_C_mul, conjRecip_C_mul,
  conjRecip_conjRecip hp]`, then the two conjugation facts above and `add_comm`.  (Fallback if
  `conjRecip_add`/`conjRecip_C_mul` are not provided: `ext j`; `coeff_conjRecip`; for `j ≤ n`,
  `coeff_Qθ` at `j` and at `n - j` with `n - (n - j) = j`; for `j > n`, both sides vanish by
  `coeff_eq_zero_of_natDegree_lt` and `natDegree_Qθ_le hp`.)
* **`Qθ_add_two_pi`**: `h1 : exp (-(↑(θ + 2π) / 2 * I)) = -e` (exponent
  `= -(↑θ/2 * I) + -(↑π * I)`, `exp_add`, `Complex.exp_neg_pi_mul_I`, `ring`) and
  `h2 : exp (↑(θ + 2π) / 2 * I) = -e'` (exponent `↑θ/2 * I + ↑π * I`, `Complex.exp_pi_mul_I`);
  `simp only [Qθ, h1, h2, neg_div, C_neg, neg_mul, neg_add]`.  Tested proof:
  ```lean
    have h1 : cexp (-(↑(θ + 2 * π) / 2 * I)) = -cexp (-(↑θ / 2 * I)) := by
      rw [show -(↑(θ + 2 * π) / 2 * I) = -(↑θ / 2 * I) + -(↑π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg_pi_mul_I]; ring
    have h2 : cexp (↑(θ + 2 * π) / 2 * I) = -cexp (↑θ / 2 * I) := by
      rw [show (↑(θ + 2 * π) / 2 * I : ℂ) = ↑θ / 2 * I + ↑π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    simp only [Qθ, h1, h2, neg_div, C_neg, neg_mul, neg_add]
  ```
* **`conjRecip_eq_of_Qθ_eq_zero (h)`** ((3.29); the angle is called `θ₀` in Lean, write `e`,
  `e'` with `θ₀`): `ext j`; `hj := congrArg (fun q => q.coeff j) h`,
  `simp only [coeff_Qθ_apply, coeff_zero] at hj`, so `hj : e/2 * a + e'/2 * b = 0` with
  `a = p.coeff j`, `b = (conjRecip n p).coeff j`.  Goal (`coeff_C_mul`):
  `b = -exp (-(↑θ₀ * I)) * a`.  With `hee' : e * e' = 1` and `hE : exp (-(↑θ₀ * I)) = e * e`:
  `linear_combination (2 * e) * hj - b * hee' + a * hE`
  (check: `b + Ea = 2e(ea/2 + e'b/2) - b(ee' - 1) + a(E - e²)`).  No degree hypothesis.  Tested
  proof (with `coeff_Qθ_apply` as above):
  ```lean
    ext j
    have hj := congrArg (fun q => q.coeff j) h
    simp only [coeff_Qθ_apply, coeff_zero] at hj
    rw [coeff_C_mul]
    have hee' : cexp (-(↑θ₀ / 2 * I)) * cexp (↑θ₀ / 2 * I) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    have hE : cexp (-(↑θ₀ * I)) = cexp (-(↑θ₀ / 2 * I)) * cexp (-(↑θ₀ / 2 * I)) := by
      rw [← Complex.exp_add]; ring_nf
    linear_combination (2 * cexp (-(↑θ₀ / 2 * I))) * hj - (conjRecip n p).coeff j * hee' +
      p.coeff j * hE
  ```

### 3.2 Lemma B.3

Notation: `ψ := arg (conj a * c)`, `φ := (θ + ψ)/2`.

* **`re_mul_conj_exp_mul`**: `Re(a · conj(e^{iθ}c)) = |a||c| cos(θ + ψ)`.  Tested proof:
  ```lean
    set u := conj a * c with hu
    have key : cexp (↑θ * I) * u = ↑‖u‖ * cexp (↑(θ + arg u) * I) := by
      calc cexp (↑θ * I) * u = cexp (↑θ * I) * (↑‖u‖ * cexp (↑(arg u) * I)) := by
            rw [norm_mul_exp_arg_mul_I]
        _ = ↑‖u‖ * cexp (↑(θ + arg u) * I) := by
            push_cast; rw [add_mul, Complex.exp_add]; ring
    have h1 : a * conj (cexp (↑θ * I) * c) = conj (cexp (↑θ * I) * u) := by
      simp only [hu, map_mul, Complex.conj_conj]; ring
    rw [h1, Complex.conj_re, key, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hu,
      norm_mul, Complex.norm_conj]
  ```
  (`Complex.norm_mul_exp_arg_mul_I (x) : ↑‖x‖ * exp (↑(arg x) * I) = x` holds for `x = 0`, so no
  case split.  Do not `rw [← norm_mul_exp_arg_mul_I]` globally: it also rewrites inside `arg`.)
* **`norm_add_exp_mul_sq`** (the pointwise identity behind Lemma B.3, squared; (B.8) of the
  November 30 version): tested proof:
  ```lean
    set φ := (θ + arg (conj a * c)) / 2 with hφ
    have hc : Real.cos (θ + arg (conj a * c)) = 2 * Real.cos φ ^ 2 - 1 := by
      rw [← Real.cos_two_mul, hφ]; ring_nf
    rw [Complex.sq_norm, Complex.normSq_add, re_mul_conj_exp_mul, hc, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Real.sin_sq]
    ring
  ```
* **`integral_abs_cos_half ψ`**: `∫₀^{2π} |cos((θ+ψ)/2)| dθ = 4`.  Steps: substitution
  `x = θ + ψ` (`intervalIntegral.integral_comp_add_right`), `u = x/2`
  (`intervalIntegral.integral_comp_div`, factor `2`), `π`-periodicity of `|cos|`
  (`Real.cos_add_pi`, `Function.Periodic.intervalIntegral_add_eq`) to move `[ψ/2, ψ/2+π]` to
  `[-π/2, π/2]`, where `|cos| = cos` (`Real.cos_nonneg_of_mem_Icc`) and `integral_cos` gives `2`.
  Tested proof:
  ```lean
    have hper : Function.Periodic (fun u => |Real.cos u|) π := fun u => by
      simp [Real.cos_add_pi]
    have h1 : ∫ θ in (0 : ℝ)..2 * π, |Real.cos ((θ + ψ) / 2)| =
        ∫ x in ψ..2 * π + ψ, |Real.cos (x / 2)| := by
      have := intervalIntegral.integral_comp_add_right (fun x => |Real.cos (x / 2)|) ψ
        (a := 0) (b := 2 * π)
      simpa only [zero_add] using this
    have h2 : ∫ x in ψ..2 * π + ψ, |Real.cos (x / 2)| =
        2 * ∫ u in ψ / 2..ψ / 2 + π, |Real.cos u| := by
      rw [intervalIntegral.integral_comp_div (fun u => |Real.cos u|) two_ne_zero, smul_eq_mul]
      congr 2; ring
    have h3 : ∫ u in ψ / 2..ψ / 2 + π, |Real.cos u| =
        ∫ u in -(π / 2)..-(π / 2) + π, |Real.cos u| :=
      hper.intervalIntegral_add_eq _ _
    have h4 : ∫ u in -(π / 2)..-(π / 2) + π, |Real.cos u| = 2 := by
      rw [show -(π / 2) + π = π / 2 by ring]
      rw [intervalIntegral.integral_congr (g := Real.cos)]
      · simp [integral_cos]; norm_num
      · intro u hu
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hu)
    rw [h1, h2, h3, h4]; norm_num
  ```
* **`norm_add_exp_mul_ge`** (the pointwise inequality behind Lemma B.3; (B.8) of the November 30
  version): tested proof:
  ```lean
    rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow, sq_abs,
      norm_add_exp_mul_sq]
    nlinarith [sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (Real.sin ((θ + arg (conj a * c)) / 2))]
  ```
* **`norm_add_exp_mul_eq_of_norm_eq (h)`**: `(pow_left_inj₀ (norm_nonneg _) (by positivity)
  two_ne_zero).1`; the squares agree by `norm_add_exp_mul_sq`, `mul_pow`, `sq_abs`, `h`,
  `sub_self`, and `ring`.
* **`continuous_norm_add_exp_mul`**: `fun_prop` (tested).
* **`integral_norm_add_exp_mul_ge`** (the integrated inequality of Lemma B.3; (B.9) of the
  November 30 version): `4(|a|+|c|) = ∫₀^{2π} (|a|+|c|)|cos φ|`
  (`intervalIntegral.integral_const_mul`, `integral_abs_cos_half`), then
  `intervalIntegral.integral_mono_on two_pi_pos.le` with both integrands continuous
  (`Continuous.intervalIntegrable _ 0 (2π)`; the left one by `fun_prop`) and pointwise
  `norm_add_exp_mul_ge`.
* **`integral_norm_add_exp_mul_of_norm_eq (h)`**: `intervalIntegral.integral_congr` with
  `norm_add_exp_mul_eq_of_norm_eq h`, then `integral_const_mul`, `integral_abs_cos_half`, `ring`.
* **`integral_norm_add_exp_mul_gt (h : ‖a‖ ≠ ‖c‖)`**:
  `intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pi_pos` with
  `f θ = (|a|+|c|)|cos φ|`, `g θ = |a + e^{iθ}c|` (both `Continuous.continuousOn`), `f ≤ g`
  pointwise, and the point `θ₀ = π - ψ`: `θ₀ ∈ [0, 2π]` by `Complex.neg_pi_lt_arg`,
  `Complex.arg_le_pi`; `(θ₀ + ψ)/2 = π/2` (`ring`), so `f θ₀ = 0` (`Real.cos_pi_div_two`) and
  `g θ₀² = (|a|-|c|)² > 0` (`norm_add_exp_mul_sq`, `Real.sin_pi_div_two`,
  `sq_pos_of_ne_zero (sub_ne_zero.2 h)`), hence `0 < g θ₀` (if `g θ₀ ≤ 0` then `g θ₀ = 0` by
  `norm_nonneg`, contradiction).  Finally `∫ f = 4(|a|+|c|)` as above.
* **`lemmaB_3 a b`** (pinned): put `c := conj b`, `‖c‖ = ‖b‖` (`Complex.norm_conj`).  The
  identity `(2π)⁻¹ * (4 * s) = 2 / π * s` (`field_simp; ring`, `Real.pi_ne_zero`).
  Inequality: `mul_le_mul_of_nonneg_left (integral_norm_add_exp_mul_ge a c)
  (inv_nonneg.2 two_pi_pos.le)`.  Equality, `→`: by contraposition, `‖a‖ ≠ ‖b‖` gives strict `<`
  via `integral_norm_add_exp_mul_gt` and `mul_lt_mul_of_pos_left` (`inv_pos.2 two_pi_pos`), so
  the two sides differ.  `←`: `integral_norm_add_exp_mul_of_norm_eq`.

### 3.3 Lemma 2.9

* **`norm_eval_Qθ_circle (hp) (θ t)`**: set `P := p.eval (exp (↑t * I))`.
  `rw [eval_Qθ, conjRecip_eval_circle hp t]`; the identity
  `e/2 * P + e'/2 * (exp (↑n*↑t*I) * conj P) = e/2 * (P + E * conj (exp (-(↑n*↑t*I)) * P))`
  follows from `e * E = e'` and `conj (exp (-(↑n*↑t*I)) * P) = exp (↑n*↑t*I) * conj P`
  (`map_mul` and the conjugation fact); prove it as a `have` (`rw [map_mul, hconj, ← h]; ring`),
  rewrite, then `norm_mul, norm_div, ‖e‖ = 1, Complex.norm_two`, `ring`.
* **`integral_norm_eval_Qθ_circle (hp) (t)`** (TeX 748–763, via Lemma B.3's equality case):
  with `c := conj (exp (-(↑n*↑t*I)) * P)`, `hc : ‖P‖ = ‖c‖` (`norm_conj`, `norm_mul`,
  `‖exp (-(↑n*↑t*I))‖ = 1`, `one_mul`).  `intervalIntegral.integral_congr` with
  `norm_eval_Qθ_circle hp · t`, then `intervalIntegral.integral_div`
  (`∫ f / r = (∫ f) / r`), `integral_norm_add_exp_mul_of_norm_eq hc`, `← hc`, `ring`
  (`4(‖P‖+‖P‖)/2 = 4‖P‖`).
* **`continuous_norm_eval_Qθ`**: `simp only [eval_Qθ]; fun_prop` (`fun_prop` handles
  `Polynomial.eval` of a continuous argument; tested on the same shape).
* **`continuous_l1Norm_Qθ`**: continuity of parametric interval integrals.  Passing
  `continuous_norm_eval_Qθ n p` directly as the argument of
  `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'` times out at
  `isDefEq` (referee rv4, finding 3); leave it as a goal.  Tested proof (merged tree):
  ```lean
    unfold l1Norm
    refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π))
    exact continuous_norm_eval_Qθ n p
  ```
  (alternative: `unfold l1Norm; simp only [eval_Qθ]; fun_prop`).
* **`integral_integral_norm_eval_Qθ_swap`**: tested pattern:
  ```lean
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
      (F := fun θ t => ‖(Qθ n p θ).eval (exp (↑t * I))‖)
    exact ((continuous_norm_eval_Qθ n p).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  ```
* **`lemma2_9 (hp)`** (pinned): pull the inner `(2π)⁻¹` out, swap (Fubini), evaluate the inner
  integral by `integral_norm_eval_Qθ_circle`, pull `4` out.  **Abstract the remaining integral
  before `field_simp`** (otherwise `field_simp` rewrites `↑t * I` to `I * ↑t` under one binder
  only and leaves an unprovable goal; referee rv4, finding 4).  Tested proof (merged tree):
  ```lean
    change (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, l1Norm (Qθ n p θ) = _
    unfold l1Norm
    rw [intervalIntegral.integral_const_mul, integral_integral_norm_eval_Qθ_swap,
      intervalIntegral.integral_congr (g := fun t => 4 * ‖p.eval (exp (↑t * I))‖)
        (fun t _ => integral_norm_eval_Qθ_circle hp t), intervalIntegral.integral_const_mul]
    generalize ∫ t in (0 : ℝ)..2 * π, ‖p.eval (exp (↑t * I))‖ = A
    field_simp
    ring
  ```
* **`integral_l1Norm_Qθ (hp)`**: `lemma2_9 hp` (definitional unfolding of `Qθ`).

### 3.4 Proposition 2.10 and the chain (2.28)

* **`weightedCoeff_Qθ_le (hR hβ hp θ)`** (TeX 824–831): `proposition2_8 hR hβ
  (natDegree_Qθ_le hp θ) (conjRecip_Qθ hp θ)`.
* **`continuous_weightedCoeff_Qθ`**: `simp only [coeff_Qθ_apply]; fun_prop` (or
  `continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_coeff_Qθ n p j).norm`).
* **`integral_norm_coeff_Qθ_ge (p) (hj)`** (TeX 784–803):
  `2(|a_j| + |a_{n-j}|) = (4(|a_j| + |conj a_{n-j}|))/2 ≤ (∫|a_j + Ec|)/2 = ∫ |a_j + Ec|/2 =
  ∫ |coeff_j Q_θ|` by `Complex.norm_conj`, `integral_norm_add_exp_mul_ge`, `gcongr`,
  `intervalIntegral.integral_div`, `intervalIntegral.integral_congr` with
  `fun θ _ => (norm_coeff_Qθ p hj θ).symm`.
* **`sum_mul_norm_coeff_reflect (hws) (p)`** (TeX 806–823): first replace `w j` by `w (n - j)`
  under the sum (`Finset.sum_congr`, `hws j` with `j ≤ n` from `Finset.mem_range`), then
  `Finset.sum_range_reflect (fun j => w j * ‖p.coeff j‖) (n + 1)`, whose left side has
  `n + 1 - 1 - j`: `simpa only [add_tsub_cancel_right] using this`.
* **`integral_weightedCoeff_Qθ_ge (hw hws p)`** ((2.27)–(2.28)): integral of the finite sum is
  the sum of integrals (`intervalIntegral.integral_finsetSum`; give `f` explicitly, otherwise it
  elaborates as a product of functions and the `rw` fails), pull `w j` out
  (`intervalIntegral.integral_const_mul`), rewrite `2/π ∑ w_j|a_j|` as
  `(2π)⁻¹ ∑ w_j · 2(|a_j| + |a_{n-j}|)` using `sum_mul_norm_coeff_reflect`, and compare termwise
  with `integral_norm_coeff_Qθ_ge`.  No degree hypothesis on `p` is needed.  Tested proof (merged
  tree):
  ```lean
    rw [intervalIntegral.integral_finsetSum (f := fun j θ => w j * ‖(Qθ n p θ).coeff j‖)
      fun j _ => (continuous_const.mul (continuous_coeff_Qθ n p j).norm).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul]
    have h2 : ∑ j ∈ Finset.range (n + 1), w j * (2 * (‖p.coeff j‖ + ‖p.coeff (n - j)‖)) =
        2 * (∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff j‖ +
          ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff (n - j)‖) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    calc 2 / π * ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff j‖
        = (2 * π)⁻¹ * ∑ j ∈ Finset.range (n + 1),
            w j * (2 * (‖p.coeff j‖ + ‖p.coeff (n - j)‖)) := by
          rw [h2, sum_mul_norm_coeff_reflect hws p]; field_simp; ring
      _ ≤ _ := by
          gcongr with j hj
          · exact hw j (by simp at hj; omega)
          · exact integral_norm_coeff_Qθ_ge p (by simp at hj; omega)
  ```
* **`integral_weightedCoeff_Qθ_le (hR hβ hp)`**: `intervalIntegral.integral_mono_on
  two_pi_pos.le` with continuity-integrability of both sides and `weightedCoeff_Qθ_le`.
* **`theorem1_3_weighted (hR hβ hp)`** (pinned; Proposition 2.10): `w j := (beta R j).re`;
  `hw j hj := (Complex.nonneg_iff.1 (hβ j hj)).1`; `hws j hj := congrArg Complex.re
  (hR.beta_symm hj)` (or `lemmaA_1_symm hR.natDegree_le hR.im_coeff hR.coeff_symm hj`).  Then
  `2/π · S ≤ (2π)⁻¹ ∫∑ ≤ (2π)⁻¹ ∫ ‖Q_θ‖ = 2/π ‖p‖` (`integral_weightedCoeff_Qθ_ge`,
  `mul_le_mul_of_nonneg_left (integral_weightedCoeff_Qθ_le …)`, `integral_l1Norm_Qθ hp`), and
  `le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2 / π)`.

### 3.5 Equality (for Theorem 1.2)

* **`eq_zero_of_periodic_of_integral_nonpos`** (private): `obtain ⟨y, hy, hEy⟩ :=
  hper.exists_mem_Ico₀ two_pi_pos θ`; `rw [hEy]`; `by_contra hne`;
  `hpos : 0 < E y := lt_of_le_of_ne (hnn y) (Ne.symm hne)`;
  `intervalIntegral.integral_pos two_pi_pos hc.continuousOn (fun x _ => hnn x)
  ⟨y, Set.Ico_subset_Icc_self hy, hpos⟩` contradicts `hint` (`linarith`).
* **`l1Norm_Qθ_eq_weightedCoeff_of_eq (hR hβ hp heq θ)`** (TeX 1503–1541): `E θ :=
  l1Norm (Qθ n p θ) - ∑_j (β_j).re ‖coeff_j Q_θ‖`.
  * continuous: `continuous_l1Norm_Qθ.sub (continuous_weightedCoeff_Qθ _ _ _)`;
  * nonnegative: `sub_nonneg.2 (weightedCoeff_Qθ_le hR hβ hp θ)`;
  * `2π`-periodic: `simp only [Qθ_add_two_pi, l1Norm_neg, coeff_neg, norm_neg]`;
  * `∫₀^{2π} E ≤ 0`: show `(2π)⁻¹ * ∫ E ≤ 0` first: `intervalIntegral.integral_sub` (both
    integrable by continuity), `mul_sub`, `integral_l1Norm_Qθ hp` (`= 2/π ‖p‖ = 2/π S` by `heq`)
    and `integral_weightedCoeff_Qθ_ge hw hws p` (`2/π S ≤ (2π)⁻¹ ∫∑`), `linarith`; then if
    `0 < ∫ E`, `mul_pos (inv_pos.2 two_pi_pos)` contradicts it.
  * conclude `sub_eq_zero.1 (eq_zero_of_periodic_of_integral_nonpos … θ)`.

### 3.6 Theorem 1.3

* **`ofReal_norm_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ((‖z‖ : ℝ) : ℂ) = z`** (private): tested proof
  `rw [← Complex.re_eq_norm.2 hz]; exact (Complex.eq_re_of_ofReal_le (r := 0) (by simpa using
  hz)).symm`.
* **`theorem1_3_eq (hdeg hb)`** (pinned): `h := congrArg Complex.re (lemmaA_2 hdeg)`;
  `rw [Complex.ofReal_re, Complex.re_sum] at h; rw [h]`; per `j`:
  `(R.coeff j * β_j).re = ((‖R.coeff j‖ : ℂ) * β_j).re` (`rw [ofReal_norm_of_nonneg (hb j)]`)
  `= ‖R.coeff j‖ * β_j.re` (`Complex.re_ofReal_mul`), `mul_comm`.
* **`natDegree_add_C_mul_X_pow_le (hR hj ε)`**: `natDegree_add_le_of_degree_le hR
  ((natDegree_C_mul_X_pow_le ε j).trans hj)`.
* **`norm_coeff_le_norm_coeff_add_C_mul_X_pow (hb hε j i)`** (TeX 862–863):
  `rw [coeff_add, coeff_C_mul_X_pow]`; `split_ifs with h`; if `i ≠ j`, `add_zero`; if `i = j`:
  with `r := ‖R.coeff i‖ ≥ 0`, `R.coeff i = ↑r` (`ofReal_norm_of_nonneg (hb i)`), so
  `‖R.coeff i + ↑ε‖ = ‖↑(r + ε)‖ = r + ε ≥ r` (`Complex.ofReal_add`, `Complex.norm_real`,
  `Real.norm_eq_abs`, `abs_of_nonneg`); rewrite only inside the right-hand norm (`conv_rhs`).
* **`nonneg_of_hasDerivAt_of_forall_le`** (private): tested proof:
  ```lean
    refine ge_of_tendsto hf.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (h t ht))
  ```
* **`re_beta_nonneg_of_forall_le (hR h hj)`** (TeX 862–870):
  `refine nonneg_of_hasDerivAt_of_forall_le (lemmaA_3 hR.ne_zero j) fun ε hε => ?_`;
  `simp only [Complex.ofReal_zero, map_zero, zero_mul, add_zero]` (turns
  `l1Norm (R + C ↑0 * X ^ j)` into `l1Norm R`); `exact h _ (natDegree_add_C_mul_X_pow_le
  hR.natDegree_le hj _) fun i _ => norm_coeff_le_norm_coeff_add_C_mul_X_pow hR.coeff_nonneg
  hε.le j i`.
* **`theorem1_3 (hR)`** (pinned): `constructor`.
  `(→)`: `intro hβ p hp hab`; `calc l1Norm R = ∑ β_j.re ‖b_j‖ := theorem1_3_eq
  hR.natDegree_le hR.coeff_nonneg`, `_ ≤ ∑ β_j.re ‖a_j‖ := Finset.sum_le_sum fun j hj =>
  mul_le_mul_of_nonneg_left (hab j _) (Complex.nonneg_iff.1 (hβ j _)).1` (`j ≤ n` from
  `Finset.mem_range`, `omega`), `_ ≤ l1Norm p := theorem1_3_weighted hR hβ hp`.
  `(←)`: `intro h j hj; exact Complex.nonneg_iff.2 ⟨re_beta_nonneg_of_forall_le hR h hj,
  (lemmaA_1_im hR.im_coeff j).symm⟩` (note the orientation `0 = z.im` in
  `Complex.nonneg_iff`).

## 4. Lean statements

Generated from the final Lean files by `scripts/sync_blueprint_statements.py`; proofs are elided (`:= …`).

### `WeightedL1/Arbitrary.lean`

```lean
/-- `Q_θ = (e^{-iθ/2} p + e^{iθ/2} p*) / 2` of (2.26). -/
def Qθ (n : ℕ) (p : ℂ[X]) (θ : ℝ) : ℂ[X] :=
  C (exp (-(↑θ / 2 * I)) / 2) * p + C (exp (↑θ / 2 * I) / 2) * conjRecip n p

/-- `Q_θ(z) = (e^{-iθ/2} p(z) + e^{iθ/2} p*(z)) / 2`. -/
theorem eval_Qθ (n : ℕ) (p : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (Qθ n p θ).eval z =
      exp (-(↑θ / 2 * I)) / 2 * p.eval z + exp (↑θ / 2 * I) / 2 * (conjRecip n p).eval z := …

/-- The coefficients of `Q_θ` in terms of those of `p` and `p*` (every `j`). -/
theorem coeff_Qθ_apply (n : ℕ) (p : ℂ[X]) (θ : ℝ) (j : ℕ) :
    (Qθ n p θ).coeff j =
      exp (-(↑θ / 2 * I)) / 2 * p.coeff j + exp (↑θ / 2 * I) / 2 * (conjRecip n p).coeff j := …

/-- The coefficient of `z^j` in `Q_θ`, `(e^{-iθ/2} a_j + e^{iθ/2} conj a_{n-j}) / 2`, for
`j ≤ n` (proof of Proposition 2.10). -/
theorem coeff_Qθ (n : ℕ) (p : ℂ[X]) (θ : ℝ) {j : ℕ} (hj : j ≤ n) :
    (Qθ n p θ).coeff j =
      exp (-(↑θ / 2 * I)) / 2 * p.coeff j + exp (↑θ / 2 * I) / 2 * conj (p.coeff (n - j)) := …

/-- The coefficient of `z^j` in `Q_θ` is `e^{-iθ/2} (a_j + e^{iθ} conj a_{n-j}) / 2`, `j ≤ n`. -/
theorem coeff_Qθ_eq_mul (n : ℕ) (p : ℂ[X]) (θ : ℝ) {j : ℕ} (hj : j ≤ n) :
    (Qθ n p θ).coeff j =
      exp (-(↑θ / 2 * I)) / 2 * (p.coeff j + exp (↑θ * I) * conj (p.coeff (n - j))) := …

/-- `|coeff_j Q_θ| = |a_j + e^{iθ} conj a_{n-j}| / 2` for `j ≤ n`. -/
theorem norm_coeff_Qθ {n : ℕ} (p : ℂ[X]) {j : ℕ} (hj : j ≤ n) (θ : ℝ) :
    ‖(Qθ n p θ).coeff j‖ = ‖p.coeff j + exp (↑θ * I) * conj (p.coeff (n - j))‖ / 2 := …

/-- Each coefficient of `Q_θ` depends continuously on `θ`. -/
theorem continuous_coeff_Qθ (n : ℕ) (p : ℂ[X]) (j : ℕ) :
    Continuous fun θ : ℝ => (Qθ n p θ).coeff j := …

/-- `Q_θ` has degree at most `n`. -/
theorem natDegree_Qθ_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ : ℝ) :
    (Qθ n p θ).natDegree ≤ n := …

/-- `Q_θ* = Q_θ` (line 739). -/
theorem conjRecip_Qθ {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ : ℝ) :
    conjRecip n (Qθ n p θ) = Qθ n p θ := …

/-- `Q_{θ + 2π} = -Q_θ`. -/
theorem Qθ_add_two_pi (n : ℕ) (p : ℂ[X]) (θ : ℝ) : Qθ n p (θ + 2 * π) = -Qθ n p θ := …

/-- (3.29) in the proof of Theorem 1.2: if `Q_{θ₀} = 0` then `p* = -e^{-iθ₀} p`. -/
theorem conjRecip_eq_of_Qθ_eq_zero {n : ℕ} {p : ℂ[X]} {θ₀ : ℝ} (h : Qθ n p θ₀ = 0) :
    conjRecip n p = C (-exp (-(↑θ₀ * I))) * p := …

/-- `Re (a conj (e^{iθ} c)) = |a| |c| cos (θ + ψ)` with `ψ = arg (conj a · c)`. -/
theorem re_mul_conj_exp_mul (a c : ℂ) (θ : ℝ) :
    (a * conj (exp (↑θ * I) * c)).re = ‖a‖ * ‖c‖ * Real.cos (θ + arg (conj a * c)) := …

/-- The pointwise identity behind Lemma B.3:
`|a + e^{iθ} c|² = (|a| + |c|)² cos² φ + (|a| - |c|)² sin² φ`,
`φ = (θ + arg (conj a · c)) / 2`. -/
theorem norm_add_exp_mul_sq (a c : ℂ) (θ : ℝ) :
    ‖a + exp (↑θ * I) * c‖ ^ 2 =
      (‖a‖ + ‖c‖) ^ 2 * Real.cos ((θ + arg (conj a * c)) / 2) ^ 2 +
        (‖a‖ - ‖c‖) ^ 2 * Real.sin ((θ + arg (conj a * c)) / 2) ^ 2 := …

/-- `∫₀^{2π} |cos((θ + ψ)/2)| dθ = 4`. -/
theorem integral_abs_cos_half (ψ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, |Real.cos ((θ + ψ) / 2)| = 4 := …

/-- `∫₀^{2π} K |cos((θ + ψ)/2)| dθ = 4K`. -/
theorem integral_mul_abs_cos_half (K ψ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, K * |Real.cos ((θ + ψ) / 2)| = 4 * K := …

/-- The pointwise inequality behind Lemma B.3: `|a + e^{iθ} c| ≥ (|a| + |c|) |cos φ|`. -/
theorem norm_add_exp_mul_ge (a c : ℂ) (θ : ℝ) :
    (‖a‖ + ‖c‖) * |Real.cos ((θ + arg (conj a * c)) / 2)| ≤ ‖a + exp (↑θ * I) * c‖ := …

/-- Equality in the pointwise inequality when `|a| = |c|`. -/
theorem norm_add_exp_mul_eq_of_norm_eq {a c : ℂ} (h : ‖a‖ = ‖c‖) (θ : ℝ) :
    ‖a + exp (↑θ * I) * c‖ = (‖a‖ + ‖c‖) * |Real.cos ((θ + arg (conj a * c)) / 2)| := …

/-- `θ ↦ |a + e^{iθ} c|` is continuous. -/
theorem continuous_norm_add_exp_mul (a c : ℂ) :
    Continuous fun θ : ℝ => ‖a + exp (↑θ * I) * c‖ := …

/-- The integrated inequality of Lemma B.3: `∫₀^{2π} |a + e^{iθ} c| dθ ≥ 4 (|a| + |c|)`. -/
theorem integral_norm_add_exp_mul_ge (a c : ℂ) :
    4 * (‖a‖ + ‖c‖) ≤ ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * c‖ := …

/-- Equality in the integrated inequality when `|a| = |c|`. -/
theorem integral_norm_add_exp_mul_of_norm_eq {a c : ℂ} (h : ‖a‖ = ‖c‖) :
    ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * c‖ = 4 * (‖a‖ + ‖c‖) := …

/-- Strict inequality in the integrated inequality when `|a| ≠ |c|`. -/
theorem integral_norm_add_exp_mul_gt {a c : ℂ} (h : ‖a‖ ≠ ‖c‖) :
    4 * (‖a‖ + ‖c‖) < ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * c‖ := …

/-- **Lemma B.3** (p. 27): `(2π)⁻¹ ∫₀^{2π} |a + e^{iθ} conj b| dθ ≥ (2/π)(|a| + |b|)`, with
equality if and only if `|a| = |b|`. -/
theorem lemmaB_3 (a b : ℂ) :
    2 / π * (‖a‖ + ‖b‖) ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * conj b‖ ∧
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * conj b‖ =
          2 / π * (‖a‖ + ‖b‖) ↔ ‖a‖ = ‖b‖) := …

/-- `|Q_θ(e^{it})| = |p(e^{it}) + e^{iθ} conj (e^{-int} p(e^{it}))| / 2`. -/
theorem norm_eval_Qθ_circle {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ t : ℝ) :
    ‖(Qθ n p θ).eval (exp (↑t * I))‖ =
      ‖p.eval (exp (↑t * I)) +
          exp (↑θ * I) * conj (exp (-(↑n * ↑t * I)) * p.eval (exp (↑t * I)))‖ / 2 := …

/-- The inner integral of Lemma 2.9: `∫₀^{2π} |Q_θ(e^{it})| dθ = 4 |p(e^{it})|`. -/
theorem integral_norm_eval_Qθ_circle {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (t : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).eval (exp (↑t * I))‖ = 4 * ‖p.eval (exp (↑t * I))‖ := …

/-- `(θ, t) ↦ |Q_θ(e^{it})|` is jointly continuous. -/
theorem continuous_norm_eval_Qθ (n : ℕ) (p : ℂ[X]) :
    Continuous fun x : ℝ × ℝ => ‖(Qθ n p x.1).eval (exp (↑x.2 * I))‖ := …

/-- `θ ↦ ‖Q_θ‖_{L¹}` is continuous (lines 1527–1539). -/
theorem continuous_l1Norm_Qθ (n : ℕ) (p : ℂ[X]) : Continuous fun θ : ℝ => l1Norm (Qθ n p θ) := …

/-- Fubini for `(θ, t) ↦ |Q_θ(e^{it})|` on `[0, 2π]²`. -/
theorem integral_integral_norm_eval_Qθ_swap (n : ℕ) (p : ℂ[X]) :
    ∫ θ in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π, ‖(Qθ n p θ).eval (exp (↑t * I))‖ =
      ∫ t in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).eval (exp (↑t * I))‖ := …

/-- **Lemma 2.9** (p. 11): with `Q_θ = (e^{-iθ/2} p + e^{iθ/2} p*) / 2`,
`(2π)⁻¹ ∫₀^{2π} ‖Q_θ‖_{L¹} dθ = (2/π) ‖p‖_{L¹}`. -/
theorem lemma2_9 {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        l1Norm (C (exp (-(↑θ / 2 * I)) / 2) * p + C (exp (↑θ / 2 * I) / 2) * conjRecip n p) =
      2 / π * l1Norm p := …

/-- Proposition 2.8 applied to `Q_θ`: `‖Q_θ‖_{L¹} ≥ ∑_j β_j(R) |coeff_j Q_θ|` (line 829). -/
theorem weightedCoeff_Qθ_le {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) (θ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖(Qθ n p θ).coeff j‖ ≤ l1Norm (Qθ n p θ) := …

/-- `θ ↦ ∑_j w_j |coeff_j Q_θ|` is continuous. -/
theorem continuous_weightedCoeff_Qθ (n : ℕ) (p : ℂ[X]) (w : ℕ → ℝ) :
    Continuous fun θ : ℝ => ∑ j ∈ Finset.range (n + 1), w j * ‖(Qθ n p θ).coeff j‖ := …

/-- Lemma B.3 for one coefficient of `Q_θ`: `∫₀^{2π} |coeff_j Q_θ| dθ ≥ 2 (|a_j| + |a_{n-j}|)`. -/
theorem integral_norm_coeff_Qθ_ge {n : ℕ} (p : ℂ[X]) {j : ℕ} (hj : j ≤ n) :
    2 * (‖p.coeff j‖ + ‖p.coeff (n - j)‖) ≤ ∫ θ in (0 : ℝ)..2 * π, ‖(Qθ n p θ).coeff j‖ := …

/-- Reflection of a symmetric weighted sum: `∑_j w_j |a_{n-j}| = ∑_j w_j |a_j|`. -/
theorem sum_mul_norm_coeff_reflect {n : ℕ} {w : ℕ → ℝ} (hws : ∀ j ≤ n, w (n - j) = w j)
    (p : ℂ[X]) :
    ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff (n - j)‖ =
      ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff j‖ := …

/-- The chain (2.27)–(2.28) for nonnegative symmetric weights `w`:
`(2π)⁻¹ ∫₀^{2π} ∑_j w_j |coeff_j Q_θ| dθ ≥ (2/π) ∑_j w_j |a_j|`. -/
theorem integral_weightedCoeff_Qθ_ge {n : ℕ} {w : ℕ → ℝ} (hw : ∀ j ≤ n, 0 ≤ w j)
    (hws : ∀ j ≤ n, w (n - j) = w j) (p : ℂ[X]) :
    2 / π * ∑ j ∈ Finset.range (n + 1), w j * ‖p.coeff j‖ ≤
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        ∑ j ∈ Finset.range (n + 1), w j * ‖(Qθ n p θ).coeff j‖ := …

/-- The integrated form of `weightedCoeff_Qθ_le` (first inequality of (2.28)). -/
theorem integral_weightedCoeff_Qθ_le {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∫ θ in (0 : ℝ)..2 * π, ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖(Qθ n p θ).coeff j‖ ≤
      ∫ θ in (0 : ℝ)..2 * π, l1Norm (Qθ n p θ) := …

/-- **Theorem 1.3** (p. 2), the weighted inequality (1.6), which is also **Proposition 2.10**
(p. 12): if `β_j(R) ≥ 0` for `0 ≤ j ≤ n`, then `‖p‖_{L¹} ≥ ∑_{j=0}^n β_j(R)|a_j|` for every
polynomial `p` of degree at most `n`. -/
theorem theorem1_3_weighted {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := …

/-- A continuous, nonnegative, `2π`-periodic function with nonpositive integral over `[0, 2π]`
vanishes identically. -/
private theorem eq_zero_of_periodic_of_integral_nonpos {E : ℝ → ℝ} (hc : Continuous E)
    (hper : Function.Periodic E (2 * π)) (hnn : ∀ θ, 0 ≤ E θ)
    (hint : ∫ θ in (0 : ℝ)..2 * π, E θ ≤ 0) (θ : ℝ) : E θ = 0 := …

/-- If `p` attains equality in (1.6), then every `Q_θ` attains equality in Proposition 2.8
(`E(θ) = 0` in the proof of Theorem 1.2, lines 1520–1541). -/
theorem l1Norm_Qθ_eq_weightedCoeff_of_eq {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (heq : l1Norm p = ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖) (θ : ℝ) :
    l1Norm (Qθ n p θ) = ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖(Qθ n p θ).coeff j‖ := …

/-- **Theorem 1.3** (p. 2): equality holds in (1.6) when `p = R`. -/
theorem theorem1_3_eq {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n) (hb : ∀ j, 0 ≤ R.coeff j) :
    l1Norm R = ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖R.coeff j‖ := …

/-- `R + ε z^j` has degree at most `n` for `j ≤ n`. -/
theorem natDegree_add_C_mul_X_pow_le {n j : ℕ} {R : ℂ[X]} (hR : R.natDegree ≤ n) (hj : j ≤ n)
    (ε : ℂ) : (R + C ε * X ^ j).natDegree ≤ n := …

/-- `|b_i| ≤ |coeff_i (R + ε z^j)|` for `b_i ≥ 0` and `ε ≥ 0` (proof of Theorem 1.3, line 862). -/
theorem norm_coeff_le_norm_coeff_add_C_mul_X_pow {R : ℂ[X]} (hb : ∀ i, 0 ≤ R.coeff i) {ε : ℝ}
    (hε : 0 ≤ ε) (j i : ℕ) : ‖R.coeff i‖ ≤ ‖(R + C (ε : ℂ) * X ^ j).coeff i‖ := …

/-- A function with a minimum at `0` from the right has nonnegative derivative at `0`. -/
private theorem nonneg_of_hasDerivAt_of_forall_le {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (h : ∀ ε > 0, f 0 ≤ f ε) : 0 ≤ f' := …

/-- Condition (2) of Theorem 1.3 implies `Re β_j(R) ≥ 0` (lines 862–870). -/
theorem re_beta_nonneg_of_forall_le {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (h : ∀ p : ℂ[X], p.natDegree ≤ n → (∀ j ≤ n, ‖R.coeff j‖ ≤ ‖p.coeff j‖) →
      l1Norm R ≤ l1Norm p) {j : ℕ} (hj : j ≤ n) : 0 ≤ (beta R j).re := …

/-- **Theorem 1.3** (p. 2), the equivalence: `β_j(R) ≥ 0` for all `0 ≤ j ≤ n` if and only if
every polynomial `p = ∑_{j=0}^n a_j z^j` with `|a_j| ≥ b_j` satisfies `‖p‖_{L¹} ≥ ‖R‖_{L¹}`. -/
theorem theorem1_3 {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) :
    (∀ j ≤ n, 0 ≤ beta R j) ↔
      ∀ p : ℂ[X], p.natDegree ≤ n → (∀ j ≤ n, ‖R.coeff j‖ ≤ ‖p.coeff j‖) →
        l1Norm R ≤ l1Norm p := …
```

## 5. NOTEBOOK candidates

* **S (Lemma 2.9, TeX 747–768).** The `θ`-average of `|Q_θ(e^{it})|` is the equality case of
  Lemma B.3 with `a = p(e^{it})`, `b = e^{-int}p(e^{it})` (`|a| = |b|`):
  `|Q_θ(e^{it})| = |a + e^{iθ}\bar b|/2`, hence `(2π)⁻¹∫|Q_θ(e^{it})|dθ = (1/2)(2/π)(2|p|)`.
  This avoids the half-integer exponent `e^{-int/2}` and the argument `α` (formalized in
  `integral_norm_eval_Qθ_circle`).
* **G (Lemma 2.9, TeX 764–767).** "by Fubini's theorem" (November 30 wording, without
  justification): justified by continuity of `(θ, t) ↦ |Q_θ(e^{it})|` on the compact square
  (`integral_integral_norm_eval_Qθ_swap`).  (Gap of the November 30 version, closed in the
  December 7 version, which states this continuity at line 764.)
* **G (Proposition 2.10, TeX 834–844).** Integrating the inequality of TeX 824–831 over `θ` needs
  measurability/integrability of `θ ↦ ‖Q_θ‖_{L¹}`; in the November 30 version its continuity is
  only shown later, in the proof of Theorem 1.2 (TeX 1527–1539).  (Gap of the November 30
  version, closed in the December 7 version: line 834 adds "both sides are continuous in `θ`; see
  the proof of Lemma 2.9".)  Formalized by `continuous_l1Norm_Qθ` (via continuity
  of parametric integrals, which is shorter than the Lipschitz estimate and needs no `‖p*‖ =
  ‖p‖`).
* **T (Lemma B.3, TeX 1899–1907 of the November 30 version; the December 7 version omits the
  proof).** After introducing `φ = θ + γ - α` the computation (B.8) of the November 30 version is
  written with the letter `θ` again; and "Because we are integrating over `[0, 2π]`, we can just
  consider `|x + ye^{iφ}|`" is the `2π`-periodicity/shift invariance of the integrand (silent).
  The formalization absorbs the shift into `cos((θ + ψ)/2)`, `ψ = arg(\bar a c)`, and never
  shifts the integrand.
* **G (Lemma B.3, TeX 1913 of the November 30 version; the December 7 version omits the
  proof).** "equality is not possible because `sin²(θ/2) > 0` for
  `θ ∈ (0, 2π)`": passing from pointwise strict inequality to strict inequality of integrals uses
  continuity of both sides (`integral_lt_integral_of_continuousOn_of_le_of_exists_lt`).
* **S (Theorem 1.3, "Equality holds when `p = R`", TeX 153).** Only needs `b_j ≥ 0` and
  Lemma A.2 (not palindromy nor `β_j ≥ 0`): `theorem1_3_eq`.
* **D (Theorem 1.2, TeX 1516–1541).** The paper picks `θ₀ ∈ [0, 2π)` and has `E = 0` on
  `[0, 2π]`, which is correct.  The formalization instead proves `E ≡ 0` on all of `ℝ`, using
  that `E` is `2π`-periodic (`Q_{θ+2π} = -Q_θ`) (`l1Norm_Qθ_eq_weightedCoeff_of_eq`), so M13 can
  take `θ₀ = arg(...)` without reducing it to `[0, 2π)`.

## 6. Requests

* **Owner A (M01/M02).** Keep `conjRecip_add`, `conjRecip_C_mul`, `conjRecip_conjRecip`,
  `coeff_conjRecip`, `natDegree_conjRecip_le`, `conjRecip_eval_circle`, `l1Norm_neg`,
  `IsRefPoly.im_coeff`, `IsRefPoly.beta_symm` with the forms quoted in §1 (the first two are not
  in README §5; the fallback for `conjRecip_Qθ` is in §3.1).
* **Owner F (M13) — name clash: resolved** in bp-F `4bc8570` (merged in `bcec694`): M13 no
  longer declares `norm_coeff_Qθ`, `conjRecip_eq_of_Qθ_eq_zero` etc. and uses M10's forms.
  (Optional for later, together with M13's call sites: unify the binder order of
  `coeff_Qθ`/`coeff_Qθ_eq_mul` with that of `norm_coeff_Qθ`; not done now.)
* **Owner F (M13).** The equality chain is packaged as `l1Norm_Qθ_eq_weightedCoeff_of_eq` (for
  every `θ : ℝ`) and `conjRecip_eq_of_Qθ_eq_zero`; `integral_weightedCoeff_Qθ_ge` is stated for
  arbitrary nonnegative symmetric weights `w`.  Ask if you need another form.
* **Coordinator.** No change to `Defs.lean` or to the pinned statements.  Tau Ceti: not needed
  (Mathlib has the Fubini swap `MeasureTheory.intervalIntegral_intervalIntegral_swap`, continuity
  of parametric interval integrals, and everything for `∫|cos|`; the searched Tau Ceti files
  offer nothing beyond this).

## Changes after the quality pass

The final quality pass (`QUALITY_PASS.md`) changed some helpers of this module; the proof sections above describe the original plan, the "Lean statements" section the final code.

- `ofReal_norm_of_nonneg` was removed (= Mathlib's `Complex.norm_of_nonneg'`).
- `integral_l1Norm_Qθ` was removed (it is `lemma2_9` up to the definition of `Qθ`).

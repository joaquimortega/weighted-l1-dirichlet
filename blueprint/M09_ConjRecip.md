# M09 — `WeightedL1/ConjRecip.lean`: conjugate reciprocal polynomials

Blueprint author: E.  Paper (snapshot `literature/main_2026-12-07.tex`): §1 "Main ideas of the
proof" (p. 3, TeX 183–235: `T`, (1.8), (1.9)), opening of §2.1 (pp. 4–5, TeX 279–299: `σ_*`, (2.2),
(2.3)), §2.2 (pp. 10–11, TeX 612–729: Proposition 2.8, (2.18)–(2.25)).  Equation numbers are those
of the PDF built from the snapshot.

## 1. Header

**Depends on** (forms re-checked with `#check` against the merged tree, `main` `004af34`; if a
form changes, adapt the proof, not the statements below):

* **M00 `Defs.lean`**: `ph`, `l1Norm`, `beta`, `IsRefPoly`, `conjRecip`, `fourierCoeffR`,
  `realTrig`.
* **M01 `WeightedL1/Fourier.lean` (owner A)**:
  * `eval_circle {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (t : ℝ) :
    p.eval (exp (↑t * I)) = ∑ j ∈ Finset.range (n + 1), p.coeff j * exp (↑j * ↑t * I)`;
  * `periodic_eval_circle (p) : Function.Periodic (fun t : ℝ => p.eval (exp (↑t * I))) (2 * π)`;
  * `intervalIntegrable_norm_eval_circle (p) (a b) :
    IntervalIntegrable (fun t : ℝ => ‖p.eval (exp (↑t * I))‖) volume a b`;
  * `coeff_reflect_of_conjRecip_eq {n p} (hpc : conjRecip n p = p) {j} (hj : j ≤ n) :
    p.coeff (n - j) = conj (p.coeff j)`;
  * `conjRecip_eq_self {n R} (hdeg : R.natDegree ≤ n) (hR : ∀ j, (R.coeff j).im = 0)
    (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) : conjRecip n R = R`;
  * `IsRefPoly.im_coeff (hR : IsRefPoly n R) (j) : (R.coeff j).im = 0`;
  * `ph_ofReal (x : ℝ) : ph x = (Real.sign x : ℂ)`,
    `ph_mul_of_norm_eq_one {c} (hc : ‖c‖ = 1) (z) : ph (c * z) = c * ph z`;
  * `integral_comp_two_mul_of_periodic {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Function.Periodic f (2 * π)) (hfi : IntervalIntegrable f volume 0 (2 * π)) :
    ∫ t in (0 : ℝ)..2 * π, f (2 * t) = ∫ t in (0 : ℝ)..2 * π, f t`;
  * `ofReal_realTrig (d ξ₀ ξ t) : (realTrig d ξ₀ ξ t : ℂ) = ξ₀ + ∑ k ∈ Finset.Icc 1 d,
    (ξ k * exp (↑k * ↑t * I) + conj (ξ k) * exp (-(↑k * ↑t * I)))`;
  * `fourierCoeffR_shift {σ} (hσ : Function.Periodic σ (2 * π)) (θ : ℝ) (k : ℤ) :
    fourierCoeffR (fun t => σ (t + θ)) k = exp (↑k * ↑θ * I) * fourierCoeffR σ k`.
* **M02 `WeightedL1/Weights.lean` (owner A)**: `lemmaA_1_symm` (pinned),
  `intervalIntegrable_beta_integrand (R : ℂ[X]) (j : ℕ) (a b : ℝ) : IntervalIntegrable
  (fun t : ℝ => exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))) volume a b`.
* **M08 (owner D)**: `corollary2_7` (pinned; **without** `σ̂(0) < 1`), declared in
  `WeightedL1/Herglotz/BoundedRe.lean` and re-exported by `WeightedL1/Herglotz.lean`, which this
  file imports.

**Provides** (README §5 names in bold; all in namespace `WL1`):
**`sigmaEven`**, **`sigmaOdd`** (definitions, already in the skeleton), `oddCoeff`,
**`measurable_sigmaEven`**, **`abs_sigmaEven_le`**, **`sigmaEven_periodic`**,
**`measurable_sigmaOdd`**, **`abs_sigmaOdd_le`**, **`sigmaOdd_periodic`**,
`sigmaOdd_antiperiodic`, `centeredEven_eq_sum`, **`realTrig_centeredEven`**,
`centeredOdd_eq_sum`, **`realTrig_centeredOdd`**, `l1Norm_eq_integral_abs_realTrig_even`,
`l1Norm_eq_integral_abs_realTrig_odd` (the "L¹ identities"), `ph_eval_circle_eq_sigmaEven`,
`ph_eval_circle_eq_sigmaOdd`, `beta_eq_fourierCoeffR_sigmaEven`,
**`fourierCoeffR_sigmaEven`**, `fourierCoeffR_sigmaEven_zero`, `beta_eq_fourierCoeffR_sigmaOdd`,
`fourierCoeffR_sigmaOdd_of_even`, `fourierCoeffR_sigmaOdd_of_odd`, **`fourierCoeffR_sigmaOdd`**,
`sum_beta_mul_norm_eq_even`, `sum_beta_mul_norm_eq_odd`, `proposition2_8_even`,
`proposition2_8_odd`, **`proposition2_8`** (pinned).

Used downstream by: M10 (`proposition2_8`), M11 (`sigmaEven`, `sigmaOdd`), M13 (Lemmas 3.5, 3.7:
`realTrig_centered*`, `l1Norm_eq_integral_abs_realTrig_*`, `sum_beta_mul_norm_eq_*`,
`fourierCoeffR_sigma*`, `measurable_*`, `abs_*_le`, `sigma*_periodic`).

Private helpers (file-local, no name clashes possible): `sum_range_two_mul_add_one`,
`sum_range_two_mul_add_two`, `sum_Icc_of_even_eq_zero`, `measurable_realSign`,
`abs_realSign_le_one`, `fourierCoeffR_fun_neg`.

## 2. Overview

Proposition 2.8: if `β_j(R) ≥ 0` for `j ≤ n`, every conjugate reciprocal `p` (`p* = p`, relative to
`n`) satisfies `∑_{j=0}^n β_j(R)|a_j| ≤ ‖p‖_{L¹}`.  The proof is the paper's: centre `p` into a
real trigonometric polynomial (`T` for `n = 2m`, `V` for odd `n`), centre `R` into a sign function
(`σ_*`, `σ_n`) whose Fourier coefficients are the weights, and apply Corollary 2.7.

Differences with the paper:

* **No case `β_m(R) = 1`** (TeX 627–637 of the November 30 version; the December 7 version has no
  such case either): Corollary 2.7 is pinned without `σ̂(0) < 1` (NOTEBOOK C-6), so the even case
  is one application of `corollary2_7`.
* **No case `n = 0`** (TeX 634): the even case with `m = 0` covers it (`Icc 1 0 = ∅`,
  `realTrig 0 ξ₀ ξ t = ξ₀`); every even-case statement below holds for `m = 0`.
* `R(e^{it})/|R(e^{it})| = e^{imt}σ_*(t)` holds **everywhere** (not only a.e., TeX 287), because
  `ph 0 = 0 = Real.sign 0`; no a.e. reasoning is needed anywhere in this module.
* The Fourier coefficients are derived from the index-general identities
  `β_j(R) = σ̂_*(m - j)` and `β_j(R) = σ̂_n(n - 2j)` (every `j : ℕ`, pure integrand congruence
  plus, for `σ_n`, the change of variables `s = 2t`), then Lemma A.1 (2) (`lemmaA_1_symm`).
* **Redundant but used hypotheses (kept on purpose).**  In `realTrig_centeredEven/Odd` and
  `l1Norm_eq_integral_abs_realTrig_even/odd`, `hp : p.natDegree ≤ …` follows from `hpc`
  (`natDegree_le_of_conjRecip_eq`, M01) but is used to call `eval_circle`; `hn : Odd n` in
  `ph_eval_circle_eq_sigmaOdd`, `beta_eq_fourierCoeffR_sigmaOdd` is used through
  `realTrig_centeredOdd`.  M13 calls these lemmas with these hypotheses; do not remove them.
* Realness of `e^{-imt}R(e^{it})` and `e^{-int}R(e^{2it})` is obtained from the `realTrig`
  identities for conjugate reciprocal polynomials applied to `R` (`conjRecip_eq_self`), so `R`
  and `p` share one computation.

## 3. Detailed proofs

All "tested proof" snippets were compiled against plain `import Mathlib` (outside the project's
`module`/namespace context; `eval_circle` replaced by a local proof); expect only cosmetic
adjustments.  Conventions: `open Complex Polynomial Real`; `exp` is `Complex.exp` (Lean disambiguates by type;
inside `rw [mul_comm (exp _)]`-style terms write `cexp`).  To compare exponentials **never use
`congr`** on sums/exponentials (it can time out at `whnf`); prove the needed identity
`exp u * exp v = exp w` as a separate `have` by `rw [← Complex.exp_add]; push_cast; ring_nf`.
Norms of unimodular exponentials: `rw [Complex.norm_exp]; simp` proves
`‖exp (-(↑m * ↑t * I))‖ = 1` and `‖exp (-(↑θ / 2 * I))‖ = 1` (tested);
`Complex.norm_exp_ofReal_mul_I (x : ℝ) : ‖exp (↑x * I)‖ = 1`.
Conjugates of exponentials: `rw [← Complex.exp_conj]; congr 1; simp [map_mul]` proves
`conj (exp (-(↑n * ↑t * I))) = exp (↑n * ↑t * I)` (tested; the `congr 1` here is on `exp`, fine).
Periodicity of exponentials: `Complex.exp_int_mul_two_pi_mul_I (n : ℤ) :
exp (↑n * (2 * ↑π * I)) = 1`, `Complex.exp_nat_mul_two_pi_mul_I`, `Complex.exp_pi_mul_I :
exp (↑π * I) = -1`, `Complex.exp_neg_pi_mul_I : exp (-(↑π * I)) = -1`.

### 3.1 Finite sums (private)

**`sum_range_two_mul_add_one (f : ℕ → M) (m)`**:
`∑_{j<2m+1} f j = f m + ∑_{k ∈ Icc 1 m} (f (m+k) + f (m-k))`.  Induction on `m` generalizing `f`.
`m = 0`: `simp`.  Step: `2(m+1)+1 = (2m+1)+1+1`; `Finset.sum_range_succ` (peel `f (2m+2)`),
`Finset.sum_range_succ'` (peel `f 0`, the rest is `∑_{j<2m+1} f (j+1)`), IH for
`fun j => f (j+1)`, `Finset.sum_Icc_succ_top (by omega)` on the right; reindex
`f (m+k+1) = f (m+1+k)`, `f (m-k+1) = f (m+1-k)` for `k ≤ m` (`Finset.sum_congr`, `omega`); the new
top term is `f (2m+2) + f 0 = f ((m+1)+(m+1)) + f ((m+1)-(m+1))`; close with `abel`.
Tested proof (Mathlib only):
```lean
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', ih (fun j => f (j + 1)), Finset.sum_Icc_succ_top (by omega)]
    have h : ∀ k ∈ Finset.Icc 1 m, f (m + k + 1) + f (m - k + 1) =
        f (m + 1 + k) + f (m + 1 - k) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [show m + k + 1 = m + 1 + k by omega, show m - k + 1 = m + 1 - k by omega]
    rw [Finset.sum_congr rfl h, show 2 * m + 1 + 1 = m + 1 + (m + 1) by omega,
      show m + 1 - (m + 1) = 0 by omega]
    abel
```

**`sum_range_two_mul_add_two (f) (m)`**:
`∑_{j<2m+2} f j = ∑_{l<m+1} (f (m+1+l) + f (m-l))`.  Same scheme.  Tested proof:
```lean
  induction m generalizing f with
  | zero => simp [Finset.sum_range_succ, add_comm]
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', ih (fun j => f (j + 1)), Finset.sum_range_succ (n := m + 1)]
    have h : ∀ l ∈ Finset.range (m + 1), f (m + 1 + l + 1) + f (m - l + 1) =
        f (m + 1 + 1 + l) + f (m + 1 - l) := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [show m + 1 + l + 1 = m + 1 + 1 + l by omega, show m - l + 1 = m + 1 - l by omega]
    rw [Finset.sum_congr rfl h, show 2 * m + 2 + 1 = m + 1 + 1 + (m + 1) by omega,
      show m + 1 - (m + 1) = 0 by omega]
    abel
```

**`sum_Icc_of_even_eq_zero (hg : ∀ k, Even k → g k = 0) (m)`**:
`∑_{k ∈ Icc 1 (2m+1)} g k = ∑_{l<m+1} g (2l+1)`.  Induction on `m`.  Tested proof:
```lean
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by ring, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ (n := m + 1),
      hg _ ⟨m + 1, by ring⟩, add_zero]
    congr 2
```

### 3.2 `Real.sign` (private)

**`measurable_realSign`**: `Real.sign r = if r < 0 then -1 else if 0 < r then 1 else 0`
(definitionally); tested proof:
`Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Ioi
measurable_const measurable_const)`.  (`measurability` fails here.)

**`abs_realSign_le_one`**: `rcases Real.sign_apply_eq x with h | h | h <;> simp [h]`.

### 3.3 Basic properties of `σ_*`, `σ_n`

* **`measurable_sigmaEven m R`**: `sigmaEven m R = Real.sign ∘ g` with
  `g t = (exp (-(↑m * ↑t * I)) * R.eval (exp (↑t * I))).re`; `g` is continuous (`fun_prop`
  proves it, tested), so `measurable_realSign.comp (Continuous.measurable (by fun_prop))`.
* **`abs_sigmaEven_le m R t`**: `abs_realSign_le_one _`.
* **`sigmaEven_periodic m R`**: `intro t; simp only [sigmaEven]`.  Two facts:
  `R.eval (exp (↑(t + 2 * π) * I)) = R.eval (exp (↑t * I))` (from `periodic_eval_circle R t`,
  after `simp only` to beta-reduce) and
  `exp (-(↑m * ↑(t + 2 * π) * I)) = exp (-(↑m * ↑t * I))`: rewrite the exponent as
  `-(↑m * ↑t * I) + ((-(m : ℤ) : ℤ) : ℂ) * (2 * ↑π * I)` (`push_cast; ring`), then
  `Complex.exp_add`, `Complex.exp_int_mul_two_pi_mul_I`, `mul_one`.  Rewrite both.
* **`measurable_sigmaOdd`**, **`abs_sigmaOdd_le`**: identical (continuity of
  `t ↦ (exp (-(↑n * ↑t * I)) * R.eval (exp (2 * ↑t * I))).re` by `fun_prop`).
* **`sigmaOdd_periodic n R`** (any `n`): `exp (-(↑n * ↑(t+2π) * I)) = exp (-(↑n * ↑t * I))` as
  above, and `exp (2 * ↑(t + 2π) * I) = exp (2 * ↑t * I)`: exponent
  `= 2 * ↑t * I + ((2 : ℤ) : ℂ) * (2 * ↑π * I)`, `exp_add`, `exp_int_mul_two_pi_mul_I`.
* **`sigmaOdd_antiperiodic (hn : Odd n) R`** ((2.23), TeX 697–699): `obtain ⟨k, rfl⟩ := hn`
  (`n = 2k+1`).  For `t`: `exp (2 * ↑(t + π) * I) = exp (2 * ↑t * I)` (exponent
  `2↑t I + ((1:ℤ):ℂ) * (2πI)`), and `exp (-(↑(2k+1) * ↑(t + π) * I)) = -exp (-(↑(2k+1) * ↑t * I))`:
  exponent `= -(↑(2k+1) ↑t I) + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2πI) + ↑π * I` (`push_cast; ring`),
  then `exp_add` twice, `exp_int_mul_two_pi_mul_I`, `Complex.exp_pi_mul_I`, `ring`.  Hence the
  complex number inside `sigmaOdd` is negated: `neg_mul`, `Complex.neg_re`, `Real.sign_neg`.
  (`Function.Antiperiodic f c` unfolds to `∀ x, f (x + c) = -f x`.)

### 3.4 Centred trigonometric polynomials

**`centeredEven_eq_sum (hp : p.natDegree ≤ 2m) (t)`**:
`e^{-imt} p(e^{it}) = a_m + ∑_{k=1}^m (a_{m+k} e^{ikt} + a_{m-k} e^{-ikt})` (first equality of
(1.8)).  `eval_circle hp t` (with `n = 2m`), `Finset.mul_sum`, then `sum_range_two_mul_add_one`
applied to `fun j => exp (-(↑m * ↑t * I)) * (p.coeff j * exp (↑j * ↑t * I))` (give the function
explicitly).  Middle term: `mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one`.
Pairs (`k ≤ m` from `Finset.mem_Icc`): the two exponent identities
`exp (-(↑m*↑t*I)) * exp (↑(m+k)*↑t*I) = exp (↑k*↑t*I)` and
`exp (-(↑m*↑t*I)) * exp (↑(m-k)*↑t*I) = exp (-(↑k*↑t*I))` (the latter with
`push_cast [Nat.cast_sub hkm]`), then `mul_left_comm`.  Tested proof:
```lean
  rw [eval_circle hp, Finset.mul_sum,
    sum_range_two_mul_add_one (fun j => cexp (-(↑m * ↑t * I)) * (p.coeff j * cexp (↑j * ↑t * I)))]
  have hm : cexp (-(↑m * ↑t * I)) * (p.coeff m * cexp (↑m * ↑t * I)) = p.coeff m := by
    rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [hm]
  refine congrArg (p.coeff m + ·) (Finset.sum_congr rfl fun k hk => ?_)
  have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
  have e1 : cexp (-(↑m * ↑t * I)) * cexp (↑(m + k) * ↑t * I) = cexp (↑k * ↑t * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have e2 : cexp (-(↑m * ↑t * I)) * cexp (↑(m - k) * ↑t * I) = cexp (-(↑k * ↑t * I)) := by
    rw [← Complex.exp_add]; push_cast [Nat.cast_sub hkm]; ring_nf
  rw [mul_left_comm, e1, mul_left_comm, e2]
```

**`realTrig_centeredEven (hp) (hpc : conjRecip (2m) p = p) (t)`** ((1.8)): rewrite the left side
with `ofReal_realTrig` (M01) and the right side with `centeredEven_eq_sum hp t`.  Two facts from
`coeff_reflect_of_conjRecip_eq hpc`:
1. `a_m` is real: with `j = m` (`m ≤ 2m`), `p.coeff (2m - m) = conj (p.coeff m)`, and
   `2m - m = m` (`omega`), so `conj a_m = a_m`, hence `((a_m).re : ℂ) = a_m` by
   `Complex.conj_eq_iff_re.1`.
2. For `k ∈ Icc 1 m`: with `j = m + k` (`≤ 2m`), `p.coeff (2m - (m+k)) = conj (p.coeff (m+k))`,
   and `2m - (m+k) = m - k`, so `a_{m-k} = conj a_{m+k}`.
Then `congr`-free: `rw [fact 1]` on the constant and `Finset.sum_congr rfl` with fact 2 on each
summand.

**`centeredOdd_eq_sum (hnm : n = 2m+1) (hp) (t)`**: `subst hnm`; `eval_circle hp (2 * t)`
rewritten after `push_cast` so that its left side reads `p.eval (exp (2 * ↑t * I))`
(`Complex.ofReal_mul`, `Complex.ofReal_ofNat`), `Finset.mul_sum`,
`show 2 * m + 1 + 1 = 2 * m + 2`, `sum_range_two_mul_add_two` (explicit function).  For
`l < m + 1` the exponent identities
`exp (-(↑(2m+1) ↑t I)) * exp (↑(m+1+l) * ↑(2t) * I) = exp ((2↑l+1) ↑t I)` and
`exp (-(↑(2m+1) ↑t I)) * exp (↑(m-l) * ↑(2t) * I) = exp (-((2↑l+1) ↑t I))` (the second with
`Nat.cast_sub (l ≤ m)`), as `have`s proved by `rw [← exp_add]; push_cast; ring_nf`.
Check of exponents: `2(m+1+l) - (2m+1) = 2l+1`, `2(m-l) - (2m+1) = -(2l+1)`.

**`realTrig_centeredOdd (hn : Odd n) (hp) (hpc) (t)`** ((2.19) and line 717): `obtain ⟨m, rfl⟩ :=
hn`.  Left side: `ofReal_realTrig`, `Complex.ofReal_zero`, `zero_add`, then
`sum_Icc_of_even_eq_zero` for
`g k = oddCoeff n p k * exp (↑k*↑t*I) + conj (oddCoeff n p k) * exp (-(↑k*↑t*I))` (for even `k`,
`oddCoeff n p k = 0` by `simp [oddCoeff, Nat.not_odd_iff_even.2 hk]`, hence `g k = 0`).  Right
side: `centeredOdd_eq_sum rfl hp t`.  Compare summands for `l < m + 1`:
`oddCoeff (2m+1) p (2l+1) = p.coeff (m+1+l)` (`rw [oddCoeff, ite_eq_left (odd_two_mul_add_one
l)]`, then `congr 1; omega` for `(2m+1+(2l+1))/2 = m+1+l`; tested; `if_pos` is deprecated in
this Lean, use `ite_eq_left`/`ite_eq_right`); `push_cast` turns `↑(2l+1)` into `2↑l+1`;
`conj (p.coeff (m+1+l)) = p.coeff (m-l)` from `coeff_reflect_of_conjRecip_eq hpc` with
`j = m+1+l` and `2m+1-(m+1+l) = m-l` (`omega`, using `l ≤ m`).

**`l1Norm_eq_integral_abs_realTrig_even (hp) (hpc)`** ((1.9)): `unfold l1Norm; congr 1`;
`intervalIntegral.integral_congr fun t _ => ?_`; goal
`‖p.eval (exp (↑t * I))‖ = |realTrig … t|`:
`rw [← Real.norm_eq_abs, ← Complex.norm_real, realTrig_centeredEven hp hpc t, norm_mul,
(‖exp (-(↑m*↑t*I))‖ = 1), one_mul]`.

**`l1Norm_eq_integral_abs_realTrig_odd (hn) (hp) (hpc)`** ((2.20)): let
`f s := ‖p.eval (exp (↑s * I))‖`.  `f` is `2π`-periodic (`(periodic_eval_circle p).comp norm`,
up to `show`) and `intervalIntegrable_norm_eval_circle p 0 (2π)`; so
`integral_comp_two_mul_of_periodic` gives `∫₀^{2π} f (2t) dt = ∫₀^{2π} f`.  `unfold l1Norm`,
rewrite with this (right to left), `congr 1`, `integral_congr`, and pointwise
`f (2t) = |realTrig n 0 (oddCoeff n p) t|` as in the even case with `realTrig_centeredOdd`
(after `push_cast` to turn `↑(2 * t)` into `2 * ↑t`).

### 3.5 The phase of `R`

**`ph_eval_circle_eq_sigmaEven (hdeg hR hsymm) (t)`**: let
`hc := conjRecip_eq_self hdeg hR hsymm` and `x := realTrig m (R.coeff m).re (fun k => R.coeff
(m+k)) t`.  `hx : exp (-(↑m*↑t*I)) * R.eval (exp (↑t*I)) = ↑x` is
`(realTrig_centeredEven hdeg hc t).symm`.  Then
`R.eval (exp (↑t*I)) = exp (↑m*↑t*I) * ↑x` (`rw [← hx, ← mul_assoc, ← exp_add, add_neg_cancel,
exp_zero, one_mul]`) and `sigmaEven m R t = Real.sign x` (`simp only [sigmaEven, hx,
Complex.ofReal_re]`).  Conclude with `ph_mul_of_norm_eq_one` (`‖exp (↑m*↑t*I)‖ = 1`: rewrite the
exponent as `↑((m : ℝ) * t) * I`, `Complex.norm_exp_ofReal_mul_I`) and `ph_ofReal`.

**`ph_eval_circle_eq_sigmaOdd (hn) (hdeg hR hsymm) (t)`**: the same with
`realTrig_centeredOdd hn hdeg hc t` (`x := realTrig n 0 (oddCoeff n R) t`) and `n` in place of
`m`.

### 3.6 Fourier coefficients

**`beta_eq_fourierCoeffR_sigmaEven (hdeg hR hsymm) (j)`**: `β_j(R) = σ̂_*(m - j)`.  `unfold beta
fourierCoeffR`; both sides are `(2 * π : ℂ)⁻¹ * ∫ …`, so `congr 1` (on the product only) and
`intervalIntegral.integral_congr fun t _ => ?_`.  Pointwise:
`exp (↑j*↑t*I) * conj (ph (R.eval (exp (↑t*I)))) = ↑(σ_* t) * exp (-(↑(↑m - ↑j : ℤ) * ↑t * I))`.
Rewrite `ph_eval_circle_eq_sigmaEven`, `map_mul`, `Complex.conj_ofReal`, `conj (exp (↑m*↑t*I)) =
exp (-(↑m*↑t*I))`; then `exp (↑j*↑t*I) * exp (-(↑m*↑t*I)) = exp (-(↑(↑m-↑j:ℤ)*↑t*I))`
(`← exp_add; push_cast; ring_nf`) and `ring`/`mul_comm`.  No integrability is needed.

**`fourierCoeffR_sigmaEven (hdeg hR hsymm) (hk : k ≤ m)`** ((2.3)): `h1 :=
beta_eq_fourierCoeffR_sigmaEven … (m - k)`; `(m : ℤ) - ((m - k : ℕ) : ℤ) = k` by `omega`, so
`h1 : β_{m-k} = σ̂_*(k)`.  `lemmaA_1_symm hdeg hR hsymm (j := m - k) (by omega)` gives
`β_{2m-(m-k)} = β_{m-k}` and `2m - (m-k) = m + k` (`omega`).  Chain them.

**`fourierCoeffR_sigmaEven_zero`**: `simpa using fourierCoeffR_sigmaEven hdeg hR hsymm
(Nat.zero_le m)` (`Nat.cast_zero`, `add_zero`).

**`beta_eq_fourierCoeffR_sigmaOdd (hn) (hdeg hR hsymm) (j)`**: `β_j(R) = σ̂_n(n - 2j)` (TeX
686–691; the substitution `s = 2t` was silent in the November 30 version).  Let
`g s := exp (↑j*↑s*I) * conj (ph (R.eval (exp (↑s*I))))`.
* `g` is `2π`-periodic: `exp (↑j * ↑(s+2π) * I) = exp (↑j*↑s*I)` (exponent
  `↑j↑sI + ((j:ℤ):ℂ)(2πI)`) and `periodic_eval_circle R s`.
* `IntervalIntegrable g volume 0 (2π)`: `intervalIntegrable_beta_integrand R j 0 (2 * π)` (M02).
* `show (2 * π : ℂ)⁻¹ * ∫ s in (0:ℝ)..2*π, g s = _` after `unfold beta`, then
  `rw [← integral_comp_two_mul_of_periodic hper hint]`.
* `unfold fourierCoeffR; congr 1; integral_congr`; pointwise, after `push_cast`
  (`↑(2 * t) = 2 * ↑t`): `ph_eval_circle_eq_sigmaOdd hn …`, `map_mul`, `conj_ofReal`,
  `conj (exp (↑n*↑t*I)) = exp (-(↑n*↑t*I))`, and the exponent identity
  `exp (↑j * (2*↑t) * I) * exp (-(↑n*↑t*I)) = exp (-(↑(↑n - 2*↑j : ℤ) * ↑t * I))`.

**`fourierCoeffR_fun_neg σ k`** (private): `unfold fourierCoeffR`;
`simp only [Complex.ofReal_neg, neg_mul, intervalIntegral.integral_neg, mul_neg]`.

**`fourierCoeffR_sigmaOdd_of_even (hn) R (hk : Even k)`** (TeX 700–706, via the shift formula
instead of splitting `[0, 2π]`): `obtain ⟨l, rfl⟩ := hk` (`k = l + l`).
`h := fourierCoeffR_shift (sigmaOdd_periodic n R) π (l + l)`.  The left side is
`fourierCoeffR (fun t => -sigmaOdd n R t) _` (`funext (sigmaOdd_antiperiodic hn R)`), i.e.
`-σ̂_n(k)` by `fourierCoeffR_fun_neg`.  `exp (↑(l+l:ℤ) * ↑π * I) = 1` (exponent `= ↑l * (2πI)`,
`exp_int_mul_two_pi_mul_I`).  So `h : -c = c`; conclude `linear_combination (-1/2 : ℂ) * h`
(tested).

**`fourierCoeffR_sigmaOdd_of_odd (hn) (hdeg hR hsymm) (hk : Odd k) (hkn : k ≤ n)`** ((2.24)):
`Even (n - k)` (`Nat.Odd.sub_odd hn hk`), `h2 : 2 * ((n-k)/2) = n - k`
(`Nat.two_mul_div_two_of_even`).  `h1 := beta_eq_fourierCoeffR_sigmaOdd … ((n-k)/2)`;
`(n:ℤ) - 2 * (((n-k)/2 : ℕ) : ℤ) = k` by `omega` (with `h2`, `hkn` in context).  Then
`lemmaA_1_symm hdeg hR hsymm (j := (n-k)/2) (by omega)` and `n - (n-k)/2 = (n+k)/2` (`omega`).

**`fourierCoeffR_sigmaOdd (hn) (hdeg hR hsymm) (hkn)`** ((2.24)): `split_ifs with hk`; odd:
previous lemma; even: `fourierCoeffR_sigmaOdd_of_even hn R ((Nat.not_odd_iff_even.1 hk).natCast)`
(`Even.natCast`; or `(Int.even_natCast k).2`).

### 3.7 Weighted sums

**`sum_beta_mul_norm_eq_even (hdeg hR hsymm) (hpc)`** (last equality of (2.18)): rewrite
`fourierCoeffR_sigmaEven_zero`, and under the sum (`Finset.sum_congr rfl`, `k ≤ m` from
`Finset.mem_Icc`) `fourierCoeffR_sigmaEven … hkm`.  `|(a_m).re| = ‖a_m‖`:
`Complex.abs_re_eq_norm.2` with `(a_m).im = 0` (from `coeff_reflect_of_conjRecip_eq hpc` at
`j = m` and `Complex.conj_eq_iff_im`).  Left side: `sum_range_two_mul_add_one`.  It remains, for
`k ∈ Icc 1 m`:
`β_{m+k}.re ‖a_{m+k}‖ + β_{m-k}.re ‖a_{m-k}‖ = 2 * (β_{m+k}.re ‖a_{m+k}‖)` (after
`Finset.mul_sum`), from
* `β_{m-k} = β_{m+k}`: `lemmaA_1_symm hdeg hR hsymm (j := m + k) (by omega)` and
  `2m - (m+k) = m - k`;
* `‖a_{m-k}‖ = ‖a_{m+k}‖`: `coeff_reflect_of_conjRecip_eq hpc (j := m+k)`, `Complex.norm_conj`.
No degree hypothesis on `p` is needed.

**`sum_beta_mul_norm_eq_odd (hn) (hdeg hR hsymm) (hpc)`** (last equalities of (2.25)): `obtain ⟨m,
rfl⟩ := hn` (keep a copy `hn' : Odd (2m+1)`).  `abs_zero, mul_zero, zero_add`.  Right side:
`sum_Icc_of_even_eq_zero` with `g k = (σ̂_n k).re * ‖oddCoeff n p k‖` (zero for even `k`), giving
`∑_{l<m+1} (σ̂_n(2l+1)).re ‖oddCoeff (2m+1) p (2l+1)‖`; then
`fourierCoeffR_sigmaOdd_of_odd hn' … (odd_two_mul_add_one l) (by omega)`,
`oddCoeff … = p.coeff (m+1+l)`, `(2m+1+(2l+1))/2 = m+1+l`.  Left side:
`show 2*m+1+1 = 2*m+2 by ring`, `sum_range_two_mul_add_two`, `Finset.mul_sum`; per `l ≤ m`:
`β_{m-l} = β_{m+1+l}` (`lemmaA_1_symm (j := m+1+l)`, `2m+1-(m+1+l) = m-l`) and
`‖a_{m-l}‖ = ‖a_{m+1+l}‖` (`coeff_reflect_of_conjRecip_eq`, `norm_conj`); `ring`.

### 3.8 Proposition 2.8

**`proposition2_8_even (hR : IsRefPoly (2m) R) (hβ) (hp) (hpc)`** ((2.18)):
`hRim := hR.im_coeff`, `σ := sigmaEven m R`.
* `h0 : 0 ≤ fourierCoeffR σ 0`: `rw [fourierCoeffR_sigmaEven_zero hR.natDegree_le hRim
  hR.coeff_symm]; exact hβ m (by omega)`.
* `hk : ∀ k ∈ Finset.Icc 1 m, 0 ≤ fourierCoeffR σ k`: `rw [fourierCoeffR_sigmaEven … hkm]; exact
  hβ (m + k) (by omega)`.
* `have := corollary2_7 (measurable_sigmaEven m R) (abs_sigmaEven_le m R) h0 hk
  (p.coeff m).re (fun k => p.coeff (m + k))`;
* `rw [sum_beta_mul_norm_eq_even hR.natDegree_le hRim hR.coeff_symm hpc,
  l1Norm_eq_integral_abs_realTrig_even hp hpc]; exact this`.

**`proposition2_8_odd (hn) (hR) (hβ) (hp) (hpc)`** ((2.25)): `σ := sigmaOdd n R`.
`h0`: `fourierCoeffR_sigmaOdd_of_even hn R Even.zero` gives `σ̂(0) = 0`.  `hk`: for
`k ∈ Icc 1 n`, `fourierCoeffR_sigmaOdd hn … hkn`, `split_ifs`: odd `k` gives
`hβ ((n+k)/2) (by omega)`, even `k` gives `le_refl 0`.  Then
`corollary2_7 (measurable_sigmaOdd n R) (abs_sigmaOdd_le n R) h0 hk 0 (oddCoeff n p)`, and rewrite
with `sum_beta_mul_norm_eq_odd` and `l1Norm_eq_integral_abs_realTrig_odd`.

**`proposition2_8`** (pinned): `rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩`;
`exact proposition2_8_even hR hβ hp hpc`; `exact proposition2_8_odd (odd_two_mul_add_one m) hR hβ
hp hpc`.  (`hR.ne_zero` and `hR.coeff_nonneg` are not used: Proposition 2.8 holds for `R = 0`,
where all weights vanish.)

## 4. Lean statements

Generated from the final Lean files by `scripts/sync_blueprint_statements.py`; proofs are elided (`:= …`).

### `WeightedL1/ConjRecip.lean`

```lean
/-- `σ_*(t) = sgn(e^{-imt} R(e^{it}))` of (2.2) (for `n = 2m`). -/
def sigmaEven (m : ℕ) (R : ℂ[X]) (t : ℝ) : ℝ :=
  Real.sign (exp (-(↑m * ↑t * I)) * R.eval (exp (↑t * I))).re

/-- `σ_n(t) = sgn(e^{-int} R(e^{2it}))` of (2.21). -/
def sigmaOdd (n : ℕ) (R : ℂ[X]) (t : ℝ) : ℝ :=
  Real.sign (exp (-(↑n * ↑t * I)) * R.eval (exp (2 * ↑t * I))).re

/-- The coefficients `ξ_k` of the centred odd trigonometric polynomial `V` of (2.19):
`ξ_k = a_{(n+k)/2}` for odd `k` and `ξ_k = 0` for even `k`. -/
def oddCoeff (n : ℕ) (p : ℂ[X]) (k : ℕ) : ℂ :=
  if Odd k then p.coeff ((n + k) / 2) else 0

/-- Pairing the indices `m + k` and `m - k` in `∑_{j=0}^{2m} f j`. -/
private theorem sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), f j =
      f m + ∑ k ∈ Finset.Icc 1 m, (f (m + k) + f (m - k)) := …

/-- Pairing the indices `m + 1 + l` and `m - l` in `∑_{j=0}^{2m+1} f j`. -/
private theorem sum_range_two_mul_add_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 2), f j =
      ∑ l ∈ Finset.range (m + 1), (f (m + 1 + l) + f (m - l)) := …

/-- A sum over `1 ≤ k ≤ 2m + 1` of a function vanishing at even `k` is a sum over odd `k`. -/
private theorem sum_Icc_of_even_eq_zero {M : Type*} [AddCommMonoid M] {g : ℕ → M}
    (hg : ∀ k, Even k → g k = 0) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * m + 1), g k = ∑ l ∈ Finset.range (m + 1), g (2 * l + 1) := …

/-- `Real.sign` is measurable. -/
private theorem measurable_realSign : Measurable Real.sign := …

/-- `|sgn x| ≤ 1`. -/
private theorem abs_realSign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := …

/-- `σ_*` is measurable. -/
theorem measurable_sigmaEven (m : ℕ) (R : ℂ[X]) : Measurable (sigmaEven m R) := …

/-- `|σ_*| ≤ 1` everywhere. -/
theorem abs_sigmaEven_le (m : ℕ) (R : ℂ[X]) (t : ℝ) : |sigmaEven m R t| ≤ 1 := …

/-- `σ_*` is `2π`-periodic. -/
theorem sigmaEven_periodic (m : ℕ) (R : ℂ[X]) : Function.Periodic (sigmaEven m R) (2 * π) := …

/-- `σ_n` is measurable. -/
theorem measurable_sigmaOdd (n : ℕ) (R : ℂ[X]) : Measurable (sigmaOdd n R) := …

/-- `|σ_n| ≤ 1` everywhere. -/
theorem abs_sigmaOdd_le (n : ℕ) (R : ℂ[X]) (t : ℝ) : |sigmaOdd n R t| ≤ 1 := …

/-- `σ_n` is `2π`-periodic (for every `n`). -/
theorem sigmaOdd_periodic (n : ℕ) (R : ℂ[X]) : Function.Periodic (sigmaOdd n R) (2 * π) := …

/-- (2.23): `σ_n(t + π) = -σ_n(t)` for odd `n`. -/
theorem sigmaOdd_antiperiodic {n : ℕ} (hn : Odd n) (R : ℂ[X]) :
    Function.Antiperiodic (sigmaOdd n R) π := …

/-- `e^{-imt} p(e^{it}) = a_m + ∑_{k=1}^m (a_{m+k} e^{ikt} + a_{m-k} e^{-ikt})` for
`deg p ≤ 2m`. -/
theorem centeredEven_eq_sum {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m) (t : ℝ) :
    exp (-(↑m * ↑t * I)) * p.eval (exp (↑t * I)) =
      p.coeff m + ∑ k ∈ Finset.Icc 1 m,
        (p.coeff (m + k) * exp (↑k * ↑t * I) + p.coeff (m - k) * exp (-(↑k * ↑t * I))) := …

/-- (1.8): for a conjugate reciprocal `p` of degree at most `2m`, `T(t) = e^{-imt} p(e^{it})` is
the real trigonometric polynomial `a_m + 2 Re ∑_{k=1}^m a_{m+k} e^{ikt}`. -/
theorem realTrig_centeredEven {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) (t : ℝ) :
    (realTrig m (p.coeff m).re (fun k => p.coeff (m + k)) t : ℂ) =
      exp (-(↑m * ↑t * I)) * p.eval (exp (↑t * I)) := …

/-- `e^{-int} p(e^{2it}) = ∑_{l=0}^m (a_{m+1+l} e^{i(2l+1)t} + a_{m-l} e^{-i(2l+1)t})` for
`n = 2m + 1` and `deg p ≤ n`. -/
theorem centeredOdd_eq_sum {n m : ℕ} (hnm : n = 2 * m + 1) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (t : ℝ) :
    exp (-(↑n * ↑t * I)) * p.eval (exp (2 * ↑t * I)) =
      ∑ l ∈ Finset.range (m + 1),
        (p.coeff (m + 1 + l) * exp ((2 * ↑l + 1) * ↑t * I) +
          p.coeff (m - l) * exp (-((2 * ↑l + 1) * ↑t * I))) := …

/-- The odd coefficients of `V` for `n = 2m + 1`: `ξ_{2l+1} = a_{m+1+l}`. -/
theorem oddCoeff_two_mul_add_one (m l : ℕ) (p : ℂ[X]) :
    oddCoeff (2 * m + 1) p (2 * l + 1) = p.coeff (m + 1 + l) := …

/-- (2.19): for odd `n` and a conjugate reciprocal `p` of degree at most `n`,
`V(t) = e^{-int} p(e^{2it})` is the real trigonometric polynomial
`2 Re ∑_{k ≤ n odd} a_{(n+k)/2} e^{ikt}`. -/
theorem realTrig_centeredOdd {n : ℕ} (hn : Odd n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (hpc : conjRecip n p = p) (t : ℝ) :
    (realTrig n 0 (oddCoeff n p) t : ℂ) = exp (-(↑n * ↑t * I)) * p.eval (exp (2 * ↑t * I)) := …

/-- (1.9): `‖p‖_{L¹} = ‖T‖_{L¹}` for a conjugate reciprocal `p` of degree at most `2m`. -/
theorem l1Norm_eq_integral_abs_realTrig_even {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) :
    l1Norm p = (2 * π)⁻¹ *
      ∫ t in (0 : ℝ)..2 * π, |realTrig m (p.coeff m).re (fun k => p.coeff (m + k)) t| := …

/-- (2.20): `‖p‖_{L¹} = ‖V‖_{L¹}` for odd `n` and a conjugate reciprocal `p` of degree at most
`n`. -/
theorem l1Norm_eq_integral_abs_realTrig_odd {n : ℕ} (hn : Odd n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p) :
    l1Norm p = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig n 0 (oddCoeff n p) t| := …

/-- `R(e^{it}) / |R(e^{it})| = e^{imt} σ_*(t)` **everywhere** (with `ph 0 = 0 = sgn 0`), for `R`
palindromic of degree at most `2m` with real coefficients. -/
theorem ph_eval_circle_eq_sigmaEven {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    (t : ℝ) :
    ph (R.eval (exp (↑t * I))) = exp (↑m * ↑t * I) * sigmaEven m R t := …

/-- (2.21): `R(e^{2it}) / |R(e^{2it})| = e^{int} σ_n(t)` everywhere, for odd `n` and `R`
palindromic of degree at most `n` with real coefficients. -/
theorem ph_eval_circle_eq_sigmaOdd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) (t : ℝ) :
    ph (R.eval (exp (2 * ↑t * I))) = exp (↑n * ↑t * I) * sigmaOdd n R t := …

/-- `β_j(R) = σ̂_*(m - j)` for every `j` (the identity before (2.3)). -/
theorem beta_eq_fourierCoeffR_sigmaEven {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    (j : ℕ) :
    beta R j = fourierCoeffR (sigmaEven m R) ((m : ℤ) - j) := …

/-- (2.3): `σ̂_*(k) = β_{m+k}(R)` for `0 ≤ k ≤ m`. -/
theorem fourierCoeffR_sigmaEven {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    {k : ℕ} (hk : k ≤ m) :
    fourierCoeffR (sigmaEven m R) k = beta R (m + k) := …

/-- `σ̂_*(0) = β_m(R)`. -/
theorem fourierCoeffR_sigmaEven_zero {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j) :
    fourierCoeffR (sigmaEven m R) 0 = beta R m := …

/-- `β_j(R) = σ̂_n(n - 2j)` for every `j` (the identity before (2.22)). -/
theorem beta_eq_fourierCoeffR_sigmaOdd {n : ℕ} (hn : Odd n) {R : ℂ[X]}
    (hdeg : R.natDegree ≤ n) (hR : ∀ j, (R.coeff j).im = 0)
    (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) (j : ℕ) :
    beta R j = fourierCoeffR (sigmaOdd n R) ((n : ℤ) - 2 * j) := …

/-- `σ̂_n(k) = 0` for even `k` and odd `n` (consequence of (2.23)). -/
theorem fourierCoeffR_sigmaOdd_of_even {n : ℕ} (hn : Odd n) (R : ℂ[X]) {k : ℤ} (hk : Even k) :
    fourierCoeffR (sigmaOdd n R) k = 0 := …

/-- (2.24), odd `k`: `σ̂_n(k) = β_{(n+k)/2}(R)` for odd `k ≤ n`. -/
theorem fourierCoeffR_sigmaOdd_of_odd {n : ℕ} (hn : Odd n) {R : ℂ[X]}
    (hdeg : R.natDegree ≤ n) (hR : ∀ j, (R.coeff j).im = 0)
    (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {k : ℕ} (hk : Odd k) (hkn : k ≤ n) :
    fourierCoeffR (sigmaOdd n R) k = beta R ((n + k) / 2) := …

/-- (2.24): `σ̂_n(k) = β_{(n+k)/2}(R)` for odd `k` and `0` for even `k`, `0 ≤ k ≤ n`. -/
theorem fourierCoeffR_sigmaOdd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {k : ℕ}
    (hkn : k ≤ n) :
    fourierCoeffR (sigmaOdd n R) k = if Odd k then beta R ((n + k) / 2) else 0 := …

/-- The weighted sum of a conjugate reciprocal `p` of degree at most `2m` in the form of
Corollary 2.7 for `T` and `σ_*` (the last equality of (2.18)). -/
theorem sum_beta_mul_norm_eq_even {m : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ 2 * m)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ 2 * m, R.coeff (2 * m - j) = R.coeff j)
    {p : ℂ[X]} (hpc : conjRecip (2 * m) p = p) :
    ∑ j ∈ Finset.range (2 * m + 1), (beta R j).re * ‖p.coeff j‖ =
      (fourierCoeffR (sigmaEven m R) 0).re * |(p.coeff m).re| +
        2 * ∑ k ∈ Finset.Icc 1 m, (fourierCoeffR (sigmaEven m R) k).re * ‖p.coeff (m + k)‖ := …

/-- The weighted sum of a conjugate reciprocal `p` of odd degree bound `n` in the form of
Corollary 2.7 for `V` and `σ_n` (the last equalities of (2.25)). -/
theorem sum_beta_mul_norm_eq_odd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {p : ℂ[X]}
    (hpc : conjRecip n p = p) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ =
      (fourierCoeffR (sigmaOdd n R) 0).re * |(0 : ℝ)| +
        2 * ∑ k ∈ Finset.Icc 1 n, (fourierCoeffR (sigmaOdd n R) k).re * ‖oddCoeff n p k‖ := …

/-- Proposition 2.8, even case `n = 2m` (including `m = 0`), (2.18). -/
theorem proposition2_8_even {m : ℕ} {R : ℂ[X]} (hR : IsRefPoly (2 * m) R)
    (hβ : ∀ j ≤ 2 * m, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p) :
    ∑ j ∈ Finset.range (2 * m + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := …

/-- Proposition 2.8, odd case, (2.25). -/
theorem proposition2_8_odd {n : ℕ} (hn : Odd n) {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := …

/-- **Proposition 2.8** (p. 10): if `β_j(R) ≥ 0` for `j ≤ n`, every conjugate reciprocal `p` of
degree at most `n` satisfies `‖p‖_{L¹} ≥ ∑_{j=0}^n β_j(R)|a_j|`. -/
theorem proposition2_8 {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) (hβ : ∀ j ≤ n, 0 ≤ beta R j)
    {p : ℂ[X]} (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := …
```

## 5. NOTEBOOK candidates

* **S (TeX 196–197, 634).** Printed: "conjugate reciprocal polynomial `p` of degree at most
  `n = 2m`, where `m ≥ 1`" and "The case `n = 0` is immediate, so assume `n ≥ 1`".  Correct: the
  even-case argument works verbatim for `m = 0` (`T = a_0` real, Corollary 2.7 with `d = 0` reads
  `σ̂_*(0)|a_0| ≤ |a_0|`).  Why: formalized as `proposition2_8_even` for all `m`; no separate case.
* **S (TeX 627–637 of the November 30 version).** The separate case `β_m(R) = 1` is unnecessary
  once Corollary 2.7 is stated without `σ̂(0) < 1` (coordinator's C-6); `proposition2_8_even`
  applies `corollary2_7` directly.  (Adopted in the December 7 version: Corollary 2.7 is stated
  with `σ̂(0) ≤ 1` and the proof of Proposition 2.8 has no such case.)
* **T (TeX 283).** Printed (November 30 version): "by definition of the weights …,
  `\widehat{R/|R|} = β_j(R)`".
  Correct: `\widehat{R/|R|}(j) = conj β_j(R)` by definition (the Fourier coefficient of
  `\overline{R}/|R|` at `-j` is `β_j(R)`); it equals `β_j(R)` only after Lemma A.1 (1).  The
  index `(j)` is also missing.  Why: (1.5) integrates `e^{ijt}\overline{R}/|R|`.  (The December 7
  version reads `\widehat{R/|R|}(j) = \overline{β_j(R)} = β_j(R)`, by definition and Lemma A.1.)
* **G (TeX 284–292, 287).** `σ_* = sgn(e^{-imt}R(e^{it}))` presupposes that `e^{-imt}R(e^{it})` is
  real, which uses that `R` is palindromic with real coefficients (`R* = R` relative to `2m`);
  the November 30 text says only "σ_* is real-valued" (the December 7 version adds this reason,
  TeX 287).  Also "`R/|R| = e^{imt}σ_*` almost everywhere" holds **everywhere** with
  `ph(0) = 0 = sgn 0`.  Formalized in `ph_eval_circle_eq_sigmaEven`.
* **G (TeX 686–691).** "By definition of `β_j(R)`, `β_j(R) = (2π)⁻¹∫₀^{2π} e^{2ijt}
  \overline{R(e^{2it})}/|R(e^{2it})| dt`" (November 30 version): this is the substitution `s = 2t`
  on `[0, 4π]` plus `2π`-periodicity (the same computation as (2.20)), not the definition.  (The
  December 7 version adds "after the change of variables `t ↦ 2t` and by periodicity (as in
  (2.20))".)  Formalized in `beta_eq_fourierCoeffR_sigmaOdd` via
  `integral_comp_two_mul_of_periodic`.
* **S (TeX 700–706).** `σ̂_n(k) = 0` for even `k` also follows in one line from the shift formula
  `\widehat{σ(·+π)}(k) = e^{ikπ} σ̂(k)` and `σ_n(·+π) = -σ_n`; the formalization uses this
  (`fourierCoeffR_sigmaOdd_of_even`), which needs only that `n` is odd (no hypothesis on `R`).
* **S (TeX 294–298, 693–695).** The identities `β_j(R) = σ̂_*(m - j)` and
  `β_j(R) = σ̂_n(n - 2j)` hold for every `j ≥ 0` (they are integrand identities); the
  restrictions `0 ≤ k ≤ m`, `0 ≤ j ≤ n` only enter through the symmetry `β_{n-j} = β_j`.
* **S (Proposition 2.8, TeX 619–631).** "nonzero" is not needed (for `R = 0` all weights vanish),
  and "of degree at most `n`" for `p` follows from `p* = p` (owner A's
  `natDegree_le_of_conjRecip_eq`); the pinned statement keeps `hp`, which the proof uses through
  `eval_circle`.

## 6. Requests

* **Owner A (M01/M02).** Please keep (with these forms) the drafted lemmas listed under "Depends
  on", in particular `coeff_reflect_of_conjRecip_eq`, `conjRecip_eq_self`, `IsRefPoly.im_coeff`,
  `ph_ofReal`, `ph_mul_of_norm_eq_one`, `integral_comp_two_mul_of_periodic`,
  `intervalIntegrable_beta_integrand`, `periodic_eval_circle`,
  `intervalIntegrable_norm_eval_circle`, `ofReal_realTrig`, `fourierCoeffR_shift` (none of the
  forms is fixed by README §5).  If `integral_comp_two_mul_of_periodic` is dropped from M01, it
  moves here as a private helper (proof: `intervalIntegral.integral_comp_mul_left`, then
  `Function.Periodic.intervalIntegral_add_zsmul_eq` with `n = 2` and
  `Function.Periodic.intervalIntegrable`).
* **Owner D (M08).** `corollary2_7` exactly as pinned (no `σ̂(0) < 1`).
* **Coordinator.** No change to `Defs.lean`.  Tau Ceti: nothing used (the `|cos|` integral, the
  doubling substitution and Fubini are all available in Mathlib; see M10).

## Changes after the quality pass

The final quality pass (`QUALITY_PASS.md`) changed some helpers of this module; the proof sections above describe the original plan, the "Lean statements" section the final code.

- The private `fourierCoeffR_fun_neg` was removed; the proofs use M01's `fourierCoeffR_neg_fun`.

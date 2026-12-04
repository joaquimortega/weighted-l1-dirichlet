# M03 — Lower triangular Toeplitz matrices (`WeightedL1/Toeplitz.lean`)

**Paper.** §4.2 (p. 5, TeX lines 292–365: definition of `T_d(c)`, Theorem 4.2, Proposition 4.3 and
its domination argument, lines 346–362); Lemma 7.6 (p. 19, lines 1271–1357); Lemma B.3 (p. 27,
lines 1823–1885).  Main results: `lemmaB_3`, `lemma7_6`.

**Files.**

| file | content |
|---|---|
| `WeightedL1/Toeplitz/OpNorm.lean` | general `opNorm` facts for `Matrix ι ι ℂ` (§1–§3 below) |
| `WeightedL1/Toeplitz/Basic.lean` | algebra and norm estimates of `toeplitz d c` (§4–§6) |
| `WeightedL1/Toeplitz.lean` | module file: imports both; Lemma B.3 (§7), Lemma 7.6 (§8) |

**Depends on.** M00 only (`WeightedL1.Defs`: `toeplitz`, `opNorm`).  Mathlib.

**Provides** (README §5 names in bold; all in namespace `WL1`).
* **`toeplitz_mul`**, **`opNorm_le_one_iff`**, **`opNorm_toeplitz_le_of_norm_le`**,
  **`opNorm_toeplitz_smul`**, **`opNorm_toeplitz_congr`**, **`lemmaB_3`**, **`lemma7_6`**.
* Used by M07: `opNorm_nonneg`, `toeplitz_congr`, `toeplitz_eq_toeplitz_iff`,
  `coeff_eq_of_coeff_mul_eq`, `norm_le_opNorm_toeplitz`, `eq_zero_of_opNorm_toeplitz_le_one`,
  `opNorm_toeplitz_of_eq_zero`, `opNorm_toeplitz_succ_of_eq_zero`,
  `opNorm_toeplitz_mobius_le_one`, `norm_sq_add_conj_mul_sub_norm_sq`,
  `one_add_conj_mul_ne_zero`, `one_sub_conj_mul_ne_zero`.
* For M12/M13: `opNorm_toeplitz_smul` (`‖T_d(r c)‖ = |r| ‖T_d(c)‖`, any `r : ℂ`; for real `r`
  use `Complex.norm_real`/`Complex.norm_of_nonneg`), `opNorm_toeplitz_congr`,
  `opNorm_toeplitz_le_of_norm_le` (ComplexOrder form) and `opNorm_toeplitz_le_of_norm_le_ofReal`
  (real majorant), `norm_eq_of_opNorm_toeplitz_eq` (Lemma B.3 for Toeplitz matrices:
  `0 < a_k`, `|c_k| ≤ a_k`, `‖T_d(a)‖ = ‖T_d(c)‖` ⇒ `|c_k| = a_k`), `toeplitz_apply`,
  `toeplitz_apply_of_lt`, `opNorm_toeplitz_odd_le`.

## 0. Overview and conventions

`T_d(c)` is the truncation to `ℂ^{d+1}` of multiplication by the power series `∑ c_k z^k`.  All
norm arguments are done with **plain vectors and sums of squares**: for `x : ι → ℂ` the squared
Euclidean norm is `∑ i, ‖x i‖ ^ 2`, and `opNorm A ≤ M ↔ ∀ x, ∑ ‖(A *ᵥ x) i‖² ≤ M² ∑ ‖x i‖²`
(`opNorm_le_iff`).  `WithLp`/`EuclideanSpace` appears only inside the proofs of §1 and §3.
For Toeplitz matrices we go one step further and index vectors by `ℕ`: `tconv c x i =
∑_{j ≤ i} c_{i-j} x_j` (`x : ℕ → ℂ`, values beyond `d` irrelevant), so that the shift lemma and
Lemma 7.6 become manipulations of sums over `Finset.range` (no `Fin` arithmetic).

Route differences with the paper (NOTEBOOK candidates in §10):
* Lemma B.3: the paper's (valid but terse) appeal to the spectral theorem at line 1858 is
  replaced by the shorter elementary computation
  `‖T*Ty − ‖T‖²y‖² ≤ ‖T‖²(‖T‖²‖y‖² − ‖Ty‖²) = 0` for a norm-attaining `y`
  (`adjoint_apply_apply_eq_of_norm_apply_eq`); positivity of `y` is proved via
  `(Ay)_d > 0` and `(Aᴴ A y)_i ≥ A_{di}(Ay)_d`, equivalent to the paper's `(A*A)_{ij} > 0`.
* Lemma 7.6: no reordering of rows/columns; the block decomposition is expressed by the two
  identities `tconv_two_mul_add_one`, `tconv_two_mul_add_two` and `sum_range_two_mul`.  The lower
  bound `‖T_m(c_1, c_3, …)‖ ≤ ‖T_{2m+1}(c)‖` holds without the parity hypothesis.

**Lean conventions used throughout (all verified in this Mathlib).**
* `open scoped Matrix` is needed for `*ᵥ` and `ᴴ` (already in the file headers).
* `(A *ᵥ x) i` unfolds definitionally to `∑ j, A i j * x j` (`Matrix.mulVec`, `dotProduct`);
  use `simp only [Matrix.mulVec, dotProduct]` or `change ‖∑ j, B i j * x j‖ ≤ _` (not `show`:
  under `mathlibStandardSet`, `show` used to change the goal triggers a linter warning).
* ComplexOrder (scoped, opened in the header): `Complex.le_def : z ≤ w ↔ z.re ≤ w.re ∧ z.im =
  w.im`, `Complex.lt_def`, `Complex.nonneg_iff : 0 ≤ z ↔ 0 ≤ z.re ∧ 0 = z.im`, `Complex.pos_iff`,
  `Complex.zero_le_real`, `Complex.real_le_real`.  ℂ is an ordered ring under it: `mul_pos`,
  `mul_nonneg`, `Finset.sum_nonneg`, `Finset.sum_pos'` work in ℂ (tested).  A real `z`
  (`z.im = 0`) satisfies `Complex.conj_eq_iff_im.2 h : conj z = z` and
  `Complex.conj_eq_iff_re.1 (…) : ((z.re : ℝ) : ℂ) = z`.
* **Deprecated here** (they would produce warnings): `if_pos`/`if_neg` (use `simp [h]`,
  `split_ifs`, `ite_eq_right_iff`), `Set.mem_setOf_eq` (use `Set.mem_ofPred_eq` or `simp`),
  `mul_le_one₀` (use `mul_le_mul` + `one_mul`, or `nlinarith`).
* Useful order lemmas: `pow_le_pow_left₀ (ha : 0 ≤ a) (hab : a ≤ b) 2 : a^2 ≤ b^2`,
  `pow_le_pow_iff_left₀ (ha : 0 ≤ a) (hb : 0 ≤ b) two_ne_zero : a^2 ≤ b^2 ↔ a ≤ b`,
  `sq_eq_sq₀ (ha) (hb) : a^2 = b^2 ↔ a = b`, `pow_le_one₀`, `pow_eq_zero_iff`,
  `Finset.sum_eq_zero_iff_of_nonneg`, `Finset.single_le_sum`, `Finset.sum_le_sum`,
  `norm_sum_le`, `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_sub_distrib`.
* Fin ↔ ℕ sums: `Fin.sum_univ_eq_sum_range (f : ℕ → M) (n) : ∑ i : Fin n, f ↑i = ∑ i ∈ range n,
  f i`.  Range sums: `Finset.sum_range_succ`, `Finset.sum_range_succ'` (peels off `f 0`),
  `Finset.sum_range_one`, `Finset.sum_eq_single`, `Finset.sum_subset`, `Finset.sum_filter`,
  `Finset.sum_Ico_eq_sum_range`, `Finset.sum_range_reflect`.

## 1. `Toeplitz/OpNorm.lean`: coordinates and sums of squares

### 1.1 `norm_toLp_sq`
`‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2`.  Proof (tested):
`rw [EuclideanSpace.norm_sq_eq]` (the `ofLp (toLp x) i` reduces to `x i` by `rfl`).

### 1.2 `norm_mulVec_le_sum_of_norm_le`
Hypothesis `h : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j`.  From `Complex.le_def` and `Complex.ofReal_re`,
`‖B i j‖ ≤ (A i j).re`.  Then
`‖∑ j, B i j * x j‖ ≤ ∑ j, ‖B i j‖ * ‖x j‖ ≤ ∑ j, (A i j).re * ‖x j‖`
(`norm_sum_le`, `norm_mul`, `Finset.sum_le_sum`, `mul_le_mul_of_nonneg_right _ (norm_nonneg _)`).

### 1.3 `mulVec_ofReal_norm`
Hypothesis `(A i j).im = 0` for all `i, j`.  `simp only [Matrix.mulVec, dotProduct,
Complex.ofReal_sum, Complex.ofReal_mul]`, then `Finset.sum_congr rfl`; for each `j` rewrite
`A i j` as `((A i j).re : ℂ)` using `Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (h i j))`.

### 1.4 `opNorm_nonneg`
`norm_nonneg _` (tested; `opNorm` unfolds to a norm).

### 1.5 `sum_norm_sq_mulVec_le`
Proof (tested):
```
have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 x)
rw [Matrix.toEuclideanCLM_toLp] at h
have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
rw [mul_pow, norm_toLp_sq, norm_toLp_sq] at h2
exact h2
```

### 1.6 `opNorm_le_of_sum_norm_sq_le`
Proof (tested):
```
refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
have hv := h v.ofLp
rw [← norm_toLp_sq, ← norm_toLp_sq, ← Matrix.toEuclideanCLM_toLp, WithLp.toLp_ofLp,
  ← mul_pow] at hv
exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) two_ne_zero).1 hv
```

### 1.7 `opNorm_le_iff`, `opNorm_le_one_iff`
(⇒) `sum_norm_sq_mulVec_le A x`, then `opNorm A ^ 2 ≤ M ^ 2` (`pow_le_pow_left₀ (opNorm_nonneg A)
h 2`) times `∑ ‖x i‖² ≥ 0` (`mul_le_mul_of_nonneg_right`, `Finset.sum_nonneg`).  (⇐)
`opNorm_le_of_sum_norm_sq_le hM`.  `opNorm_le_one_iff`: `opNorm_le_iff zero_le_one` and
`one_pow, one_mul`.

### 1.8 `opNorm_smul`
`unfold opNorm; rw [map_smul, norm_smul]` (tested; `toEuclideanCLM` is a `StarAlgEquiv` over ℂ).

### 1.9 `opNorm_le_of_norm_le` (entrywise domination; paper lines 346–362)
`opNorm_le_of_sum_norm_sq_le (opNorm_nonneg A) fun x => ?_`.  Put `y := fun j => (‖x j‖ : ℂ)`.
* `hAim : ∀ i j, (A i j).im = 0` from `(Complex.le_def.1 (h i j)).2` (`Complex.ofReal_im`).
* `hre : ∀ i j, ‖B i j‖ ≤ (A i j).re` as in 1.2; hence `s i := ∑ j, (A i j).re * ‖x j‖ ≥ 0`.
* `(A *ᵥ y) i = (s i : ℂ)` (1.3) so `‖(A *ᵥ y) i‖ = s i` (`Complex.norm_of_nonneg`).
* `‖(B *ᵥ x) i‖ ≤ s i` (1.2) gives `‖(B *ᵥ x) i‖ ^ 2 ≤ ‖(A *ᵥ y) i‖ ^ 2` (`pow_le_pow_left₀`).
* Sum over `i`, then `sum_norm_sq_mulVec_le A y`, and `‖y j‖ = ‖x j‖` (`Complex.norm_real`,
  `norm_norm`).

## 2. `Toeplitz/OpNorm.lean`: Möbius transforms of contractions

### 2.1 `norm_sq_add_conj_mul_sub_norm_sq`
`|u + ā v|² − |v + a u|² = (1 − |a|²)(|u|² − |v|²)`.  Proof (tested):
```
simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
  Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
ring
```
(Mathematically: both sides expand; the cross terms `2 Re(a u v̄)` and `2 Re(ā ū v)` are equal.)

### 2.2 `one_add_conj_mul_ne_zero`, `one_sub_conj_mul_ne_zero`
`|a| < 1`, `|w| ≤ 1`.  If `1 + ā w = 0` then `ā w = −1` (`eq_neg_of_add_eq_zero_right` or
`linear_combination h`), so `1 = ‖ā w‖ = ‖a‖ ‖w‖ ≤ ‖a‖ < 1` (`norm_mul`, `Complex.norm_conj`,
`norm_neg`, `norm_one`, `mul_le_of_le_one_right (norm_nonneg a) hw`), contradiction.  Same for
`1 − ā w = 0` (`ā w = 1`).

### 2.3 `opNorm_le_one_of_mul_eq` (Möbius lemma for matrices)
Hypotheses: `‖a‖ ≤ 1`, `opNorm X ≤ 1`, `hW : (1 + conj a • X) * W = 1`,
`hY : Y * (1 + conj a • X) = X + a • 1`.  Apply `opNorm_le_one_iff.2`; fix `x`.
1. `u := W *ᵥ x`, `v := X *ᵥ u`.
2. `x = (1 + conj a • X) *ᵥ u`: `Matrix.mulVec_mulVec : M *ᵥ (N *ᵥ v) = (M * N) *ᵥ v`, `hW`,
   `Matrix.one_mulVec`.  Coordinatewise `x i = u i + conj a * v i` (`Matrix.add_mulVec`,
   `Matrix.one_mulVec`, `Matrix.smul_mulVec` (form `(b • M) *ᵥ v = b • (M *ᵥ v)`; check the
   exact statement, there is also `Matrix.mulVec_smul`), `Pi.add_apply`, `Pi.smul_apply`,
   `smul_eq_mul`).
3. `Y *ᵥ x = Y *ᵥ ((1 + conj a • X) *ᵥ u) = (Y * (1 + conj a • X)) *ᵥ u = (X + a • 1) *ᵥ u`, so
   `(Y *ᵥ x) i = v i + a * u i`.
4. Summing 2.1 (with `u := u i`, `v := v i`) over `i` (`Finset.sum_sub_distrib`,
   `Finset.mul_sum`):
   `∑ ‖x i‖² − ∑ ‖(Y x) i‖² = (1 − ‖a‖²)(∑ ‖u i‖² − ∑ ‖v i‖²)`.
5. `1 − ‖a‖² ≥ 0` (`pow_le_one₀ (norm_nonneg a) ha`), `∑ ‖v i‖² ≤ ∑ ‖u i‖²`
   (`opNorm_le_one_iff.1 hX u`), so the right side is `≥ 0` (`mul_nonneg`, `sub_nonneg`);
   conclude with `linarith`.

## 3. `Toeplitz/OpNorm.lean`: maximizers and the eigenvector identity

### 3.1 `exists_sum_norm_sq_eq_one_and_eq_opNorm` (`[Nonempty ι]`)
Mathematics: the unit sphere `S` of `E := EuclideanSpace ℂ ι` is compact and nonempty, so
`w ↦ ‖T w‖` (`T := Matrix.toEuclideanCLM A`) attains its maximum on `S` at some `v`; scaling
shows `‖T w‖ ≤ ‖T v‖ ‖w‖` for every `w`, so `‖T‖ ≤ ‖T v‖ ≤ ‖T‖`; then `x := v.ofLp`.
Tested proof (referee rv2, appendix; compiles in a `module` file with the project linters):
```lean
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  set S := Metric.sphere (0 : EuclideanSpace ℂ ι) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hne : S.Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨v, hv, hmax⟩ := hS.exists_isMaxOn hne (continuous_norm.comp T.continuous).continuousOn
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  have hle : ‖T‖ ≤ ‖T v‖ := by
    refine T.opNorm_le_bound (norm_nonneg _) fun w => ?_
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      set u := ((‖w‖⁻¹ : ℝ) : ℂ) • w
      have hu : u ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
          inv_mul_cancel₀ hwn]
      have hTw : T w = (‖w‖ : ℂ) • T u := by
        rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hwn, Complex.ofReal_one,
          one_smul]
      have := hmax hu
      simp only [Set.mem_ofPred_eq, Function.comp_apply] at this
      rw [hTw, norm_smul, Complex.norm_real, norm_norm]
      nlinarith [norm_nonneg w]
  have hge : ‖T v‖ ≤ ‖T‖ := by simpa [hv1] using T.le_opNorm v
  refine ⟨v.ofLp, ?_, ?_⟩
  · rw [← EuclideanSpace.norm_sq_eq, hv1, one_pow]
  · have : T v = WithLp.toLp 2 (A *ᵥ v.ofLp) := by
      rw [← Matrix.toEuclideanCLM_toLp, WithLp.toLp_ofLp]
    rw [← norm_toLp_sq, ← this, le_antisymm hge hle]
    rfl
```
(`NormedSpace.sphere_nonempty` finds the `NontrivialTopology` instance of `EuclideanSpace ℂ ι`
under `[Nonempty ι]`.)

Optional shortcut (Tau Ceti, not vendored): `Matrix.exists_unit_eigenvector_conjTranspose_mul_self`
in `TauCeti/Analysis/Matrix/Eigenvalues/OperatorNorm.lean` gives a unit `v` with
`‖A.toEuclideanLin v‖ = ‖A‖`.  The Mathlib route above is short; use it.

### 3.2 `adjoint_apply_apply_eq_of_norm_apply_eq` (NOTEBOOK C-10)
Let `N := ‖T‖`, `w := adjoint T (T y)`, `z := ((N ^ 2 : ℝ) : ℂ) • y`, and use `hy : ‖T y‖ = N‖y‖`.
1. `‖w‖ ≤ ‖adjoint T‖ ‖T y‖ = N ‖T y‖ = N² ‖y‖` (`ContinuousLinearMap.le_opNorm`,
   `ContinuousLinearMap.adjoint.norm_map T : ‖adjoint T‖ = ‖T‖` — `adjoint` is a
   `LinearIsometryEquiv`, `LinearIsometryEquiv.norm_map`), so `‖w‖² ≤ N⁴ ‖y‖²`.
2. `⟪w, z⟫ = (N² : ℂ) * ⟪w, y⟫` (`inner_smul_right`) and
   `⟪w, y⟫ = ⟪T y, T y⟫` (`ContinuousLinearMap.adjoint_inner_left T y (T y)`)
   `= (‖T y‖ : ℂ) ^ 2` (`inner_self_eq_norm_sq_to_K`).  Hence `re ⟪w, z⟫ = N² ‖T y‖² = N⁴ ‖y‖²`
   (`RCLike.re_to_complex`, `Complex.ofReal_pow`, `Complex.ofReal_re`, `Complex.mul_re`).
3. `‖z‖² = N⁴ ‖y‖²` (`norm_smul`, `Complex.norm_real`, `Real.norm_of_nonneg (sq_nonneg N)`).
4. `norm_sub_sq (𝕜 := ℂ) w z : ‖w − z‖² = ‖w‖² − 2 re ⟪w, z⟫ + ‖z‖² ≤ N⁴‖y‖² − 2N⁴‖y‖² + N⁴‖y‖²
   = 0`.  So `‖w − z‖² ≤ 0`, `‖w − z‖ = 0` (`pow_eq_zero_iff`, `le_antisymm` with `sq_nonneg`),
   `w = z` (`norm_eq_zero`, `sub_eq_zero`).

### 3.3 `conjTranspose_mulVec_mulVec_eq`
Let `T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A`, `y' := WithLp.toLp 2 y`.
1. `T y' = toLp (A *ᵥ y)` (`Matrix.toEuclideanCLM_toLp`); with `norm_toLp_sq` twice and
   `opNorm A = ‖T‖` (`rfl`), `hy` becomes `‖T y'‖ ^ 2 = (‖T‖ * ‖y'‖) ^ 2`, hence
   `‖T y'‖ = ‖T‖ * ‖y'‖` (`sq_eq_sq₀`, both sides `≥ 0`).
2. 3.2 gives `adjoint T (T y') = ((‖T‖ ^ 2 : ℝ) : ℂ) • y'`.
3. `adjoint T = Matrix.toEuclideanCLM Aᴴ`: `← ContinuousLinearMap.star_eq_adjoint`,
   `← map_star` (`toEuclideanCLM` is a `StarAlgEquiv`), `Matrix.star_eq_conjTranspose`.
4. So `toLp (Aᴴ *ᵥ (A *ᵥ y)) = toLp (((opNorm A ^ 2 : ℝ) : ℂ) • y)` (`Matrix.toEuclideanCLM_toLp`,
   `WithLp.toLp_smul`); conclude with `WithLp.toLp_injective 2`.

## 4. `Toeplitz/Basic.lean`: entries and algebra

### 4.1 `toeplitz_apply`
`rfl` (tested: the `i - j` of `Defs.toeplitz` elaborates as `(i : ℕ) - (j : ℕ)`).

### 4.2 `toeplitz_apply_of_lt`
`rw [toeplitz_apply]`; `Fin.lt_def.1 h : (i : ℕ) < j`, so `¬ (j : ℕ) ≤ i` (`omega`);
`simp [this]` or `split_ifs`.

### 4.3 `toeplitz_congr`, `toeplitz_eq_toeplitz_iff`, `opNorm_toeplitz_congr`
`toeplitz_congr`: `ext i j; simp only [toeplitz_apply]; split_ifs; exacts [h _ ((Nat.sub_le _ _).trans
(Fin.is_le i)), rfl]`.  `toeplitz_eq_toeplitz_iff`: (⇐) `toeplitz_congr`.  (⇒) for `k ≤ d`, apply
`congrFun (congrFun h ⟨k, by omega⟩) 0`; `toeplitz_apply` with `(0 : ℕ) ≤ k` and `k - 0 = k`
(`simp`).  `opNorm_toeplitz_congr`: `rw [toeplitz_congr h]`.

### 4.4 `toeplitz_add`, `toeplitz_const_mul`
`ext i j; simp only [toeplitz_apply, Matrix.add_apply]; split_ifs <;> simp` (resp.
`Matrix.smul_apply`, `smul_eq_mul`, `mul_zero`).

### 4.5 `toeplitz_coeff_C`, `toeplitz_coeff_one`, `toeplitz_coeff_add`, `toeplitz_coeff_C_mul`
* `toeplitz_coeff_C`: `ext i j`; `toeplitz_apply`, `PowerSeries.coeff_C : coeff n (C a) = if n = 0
  then a else 0`, `Matrix.smul_apply`, `Matrix.one_apply`.  Case `i = j`: both sides `r`.  Case
  `i ≠ j`: `(i : ℕ) ≠ j` (`Fin.val_inj`/`Fin.ext`), so either `¬ j ≤ i` or `i − j ≠ 0`
  (`omega`); both sides `0`.
* `toeplitz_coeff_one`: `have := toeplitz_coeff_C d 1; rwa [map_one, one_smul] at this`.
* `toeplitz_coeff_add`: `simp only [map_add]; exact toeplitz_add d _ _`.
* `toeplitz_coeff_C_mul`: `simp only [PowerSeries.coeff_C_mul]; exact toeplitz_const_mul d r _`.

### 4.6 `toeplitz_mul_toeplitz_apply`
`rw [Matrix.mul_apply]`.  With `g : ℕ → ℂ := fun l => (if l ≤ (i : ℕ) then a (i - l) else 0) *
(if (j : ℕ) ≤ l then b (l - j) else 0)` the sum is `∑ l : Fin (d+1), g l`
(`toeplitz_apply`), `= ∑ l ∈ range (d+1), g l` (`Fin.sum_univ_eq_sum_range g (d + 1)`).
* Case `¬ (j : ℕ) ≤ i`: every `g l = 0` (`l ≤ i` and `j ≤ l` are incompatible); `Finset.sum_eq_zero`.
* Case `j ≤ i`, `n := i − j`:
  1. `∑ l ∈ range (d+1), g l = ∑ l ∈ Finset.Ico j (i+1), g l` (`Finset.sum_subset`: `Ico j (i+1) ⊆
     range (d+1)` since `i ≤ d`; outside `Ico` a factor is `0`).
  2. `Finset.sum_Ico_eq_sum_range g j (i+1) : … = ∑ m ∈ range (i + 1 − j), g (j + m)`;
     `i + 1 − j = n + 1` (`omega`); for `m ≤ n`, `g (j + m) = a (n − m) * b m` (both `if`s true,
     `i − (j + m) = n − m`, `j + m − j = m`, `omega`).
  3. `Finset.sum_range_reflect (fun m => a (n − m) * b m) (n + 1)` turns
     `∑_{m ≤ n} a (n − m) b m` into `∑_{k ≤ n} a k b (n − k)` (`n + 1 − 1 − k = n − k`,
     `n − (n − k) = k` for `k ≤ n`).  (Alternatively `Finset.sum_bij'`/`Finset.sum_nbij'` with
     `k ↦ i − k`.)

### 4.7 `toeplitz_mul` (README §5)
`ext i j; rw [toeplitz_mul_toeplitz_apply, toeplitz_apply]; split_ifs; · rw [PowerSeries.coeff_mul,
Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => PowerSeries.coeff p f *
PowerSeries.coeff q g)]; · rfl`.  (`Finset.Nat.sum_antidiagonal_eq_sum_range_succ f n :
∑ ij ∈ antidiagonal n, f ij.1 ij.2 = ∑ k ∈ range n.succ, f k (n − k)`; `n.succ = n + 1` is
`rfl`.)

### 4.8 `toeplitz_mul_inv`
`rw [← toeplitz_mul, PowerSeries.mul_inv_cancel P hP, toeplitz_coeff_one]`.

### 4.9 `coeff_eq_of_coeff_mul_eq`
Write `T(Q) := toeplitz n (fun k => coeff k Q)`.  `toeplitz_congr h : T(P*S) = T(P'*S)`; by
`toeplitz_mul`, `T(P) * T(S) = T(P') * T(S)`.  Multiply on the right by `T(S⁻¹)`:
`T(P) = T(P) * (T(S) * T(S⁻¹)) = (T(P) * T(S)) * T(S⁻¹) = … = T(P')` (`toeplitz_mul_inv n hS`,
`Matrix.mul_one`, `Matrix.mul_assoc`).  Conclude with `toeplitz_eq_toeplitz_iff.1`.

## 5. `Toeplitz/Basic.lean`: the action on vectors (`tconv`)

`tconv c x i = ∑ j ∈ range (i + 1), c (i − j) * x j` (a `def`, implemented).

### 5.1 `tconv_zero`
`simp [tconv]` (`Finset.sum_range_one`, `Nat.sub_self`).

### 5.2 `tconv_congr`
`unfold tconv; refine Finset.sum_congr rfl fun j hj => ?_`; `j ≤ i` from `Finset.mem_range`,
`Nat.lt_succ_iff`; `rw [hc (i - j) (Nat.sub_le i j), hx j hj']`.

### 5.3 `toeplitz_mulVec_apply`
`simp only [Matrix.mulVec, dotProduct, toeplitz_apply, ite_mul, zero_mul]` gives
`∑ j : Fin (d+1), if (j : ℕ) ≤ i then c (i − j) * x j else 0`.  Then
`Fin.sum_univ_eq_sum_range (fun j => if j ≤ (i : ℕ) then c (i − j) * x j else 0) (d + 1)`,
`← Finset.sum_filter`, and `(range (d+1)).filter (· ≤ i) = range (i+1)` (`ext`; `simp`;
`omega`, using `i < d + 1`).

### 5.4 `sum_norm_sq_tconv_le`
`sum_norm_sq_mulVec_le (toeplitz d c) (fun j : Fin (d+1) => x j)`, rewrite the coordinates with
5.3, and convert both `Fin` sums with `Fin.sum_univ_eq_sum_range (fun i => ‖tconv c x i‖ ^ 2)`
and `Fin.sum_univ_eq_sum_range (fun j => ‖x j‖ ^ 2)`.

### 5.5 `opNorm_toeplitz_le_of_tconv`
`opNorm_le_of_sum_norm_sq_le hM fun y => ?_`.  Put `x : ℕ → ℂ := fun j => if h : j < d + 1 then
y ⟨j, h⟩ else 0`; then `(fun j : Fin (d+1) => x j) = y`.  Rewrite `y` by this, use 5.3 and
`Fin.sum_univ_eq_sum_range` as in 5.4, and apply `h x`.  Tested (note `↓reduceDIte`: a plain
`simp [x, j.isLt]` does not close the `funext` goal):
```lean
  refine opNorm_le_of_sum_norm_sq_le hM fun y => ?_
  set x : ℕ → ℂ := fun j => if h : j < d + 1 then y ⟨j, h⟩ else 0
  have hxy : (fun j : Fin (d + 1) => x j) = y := by
    funext j; simp only [x, j.isLt, ↓reduceDIte]
  rw [← hxy]
  simp only [toeplitz_mulVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖tconv c x i‖ ^ 2) (d + 1),
    Fin.sum_univ_eq_sum_range (fun j => ‖x j‖ ^ 2) (d + 1)]
  exact h x
```

## 6. `Toeplitz/Basic.lean`: norm estimates

### 6.1 `sum_norm_sq_le_opNorm_toeplitz_sq` (first column)
`x := fun j => if j = 0 then (1 : ℂ) else 0`.  `tconv c x i = c i`: in the sum only `j = 0`
contributes (`Finset.sum_eq_single 0`; `0 ∈ range (i+1)`; `c (i − 0) * 1 = c i`).
`∑_{j ≤ d} ‖x j‖² = 1` (`Finset.sum_range_succ'`, the shifted terms vanish, or
`Finset.sum_eq_single 0`).  Apply 5.4.

### 6.2 `norm_le_opNorm_toeplitz`
`‖c k‖² ≤ ∑_{j ≤ d} ‖c j‖²` (`Finset.single_le_sum`, `k ∈ range (d+1)`) `≤ opNorm² ` (6.1);
`(pow_le_pow_iff_left₀ (norm_nonneg _) (opNorm_nonneg _) two_ne_zero).1`.

### 6.3 `eq_zero_of_opNorm_toeplitz_le_one`
`∑_{k ≤ d} ‖c k‖² ≤ opNorm² ≤ 1` (6.1, `pow_le_one₀ (opNorm_nonneg _) h`).
`Finset.sum_range_succ'` splits off `‖c 0‖² = 1`, so `∑_{k < d} ‖c (k+1)‖² ≤ 0`, hence every term
is `0` (`Finset.sum_eq_zero_iff_of_nonneg`).  For `1 ≤ k ≤ d` take the term `k − 1` (`k − 1 < d`,
`k − 1 + 1 = k`): `‖c k‖ ^ 2 = 0`, so `c k = 0` (`pow_eq_zero_iff`, `norm_eq_zero`).

### 6.4 `opNorm_toeplitz_of_eq_zero`
`le_antisymm`.  (≤) `opNorm_toeplitz_le_of_tconv (norm_nonneg _) fun x => ?_`: for `i ≤ d`,
`tconv c x i = c 0 * x i` (`Finset.sum_eq_single i`: for `j < i`, `1 ≤ i − j ≤ d` so
`c (i − j) = 0`; `i − i = 0`); hence `∑ ‖tconv c x i‖² = ‖c 0‖² ∑ ‖x i‖²` (`norm_mul`,
`mul_pow`, `Finset.mul_sum`, `Finset.sum_congr`).  (≥) `norm_le_opNorm_toeplitz c (Nat.zero_le d)`.

### 6.5 `opNorm_toeplitz_smul` (README §5)
`rw [toeplitz_const_mul, opNorm_smul]`.

### 6.6 `tconv_zero_of_eq_zero`, `tconv_succ_of_eq_zero`
`tconv_zero_of_eq_zero`: `rw [tconv_zero, he, zero_mul]`.  `tconv_succ_of_eq_zero`: unfold;
`Finset.sum_range_succ` peels off the term `j = i + 1`, equal to `e 0 * x (i+1) = 0`; the
remaining terms match after `i + 1 − j = (i − j) + 1` for `j ≤ i` (`Nat.sub_add_comm hj` or
`omega` inside `congr 1`).

### 6.7 `opNorm_toeplitz_succ_of_eq_zero` (shift lemma)
Let `e' := fun k => e (k + 1)`.  `le_antisymm`:
* (≤) `opNorm_toeplitz_le_of_tconv (opNorm_nonneg _) fun x => ?_`.
  `∑_{i < d+2} ‖tconv e x i‖² = ∑_{i < d+1} ‖tconv e x (i+1)‖² + ‖tconv e x 0‖²`
  (`Finset.sum_range_succ'`) `= ∑_{i < d+1} ‖tconv e' x i‖²` (6.6) `≤ N'² ∑_{j < d+1} ‖x j‖²`
  (5.4, `N' := opNorm (toeplitz d e')`) `≤ N'² ∑_{j < d+2} ‖x j‖²` (`Finset.sum_range_succ`,
  `le_add_of_nonneg_right`, `mul_le_mul_of_nonneg_left _ (sq_nonneg _)`).
* (≥) `opNorm_toeplitz_le_of_tconv (opNorm_nonneg _) fun x => ?_` with
  `x̃ := fun j => if j ≤ d then x j else 0`.
  `∑_{i<d+1} ‖tconv e' x i‖² = ∑_{i<d+1} ‖tconv e' x̃ i‖²` (`tconv_congr`, `x̃ k = x k` for
  `k ≤ i ≤ d`) `= ∑_{i<d+1} ‖tconv e x̃ (i+1)‖²` (6.6) `= ∑_{i<d+2} ‖tconv e x̃ i‖²`
  (`Finset.sum_range_succ'`, `tconv_zero_of_eq_zero`) `≤ N² ∑_{j<d+2} ‖x̃ j‖²` (5.4)
  `= N² ∑_{j<d+1} ‖x j‖²` (`Finset.sum_range_succ`: `x̃ (d+1) = 0`; `Finset.sum_congr` for the
  rest).

### 6.8 `opNorm_toeplitz_le_of_norm_le` (README §5), `opNorm_toeplitz_le_of_norm_le_ofReal`
`opNorm_le_of_norm_le` (1.9) with `fun i j => ?_`: `rw [toeplitz_apply, toeplitz_apply]; split_ifs`;
if `j ≤ i`: `h _ ((Nat.sub_le _ _).trans (Fin.is_le i))`; else `simp` (`‖0‖ = 0 ≤ 0`).
The real form: `opNorm_toeplitz_le_of_norm_le fun k hk => Complex.real_le_real.2 (h k hk)`.

### 6.9 `opNorm_toeplitz_mobius_le_one` (Möbius lemma for Toeplitz matrices)
Notation `T(R) := toeplitz d (fun k => coeff k R)`, `X := T(Q)`, `Y := T(P)`,
`S := 1 + C (conj a) * Q`.
1. `hS0 : constantCoeff S ≠ 0`.  `constantCoeff S = 1 + conj a * constantCoeff Q` (`map_add`,
   `map_one`, `map_mul`, `PowerSeries.constantCoeff_C`).  `‖constantCoeff Q‖ ≤ opNorm X ≤ 1`
   (`norm_le_opNorm_toeplitz _ (Nat.zero_le d)` and
   `PowerSeries.coeff_zero_eq_constantCoeff_apply`).  Conclude by `one_add_conj_mul_ne_zero ha`.
2. `T(S) = 1 + conj a • X` (`toeplitz_coeff_add`, `toeplitz_coeff_one`, `toeplitz_coeff_C_mul`).
3. `T(Q + C a) = X + a • 1` (`toeplitz_coeff_add`, `toeplitz_coeff_C`).
4. `hY : Y * (1 + conj a • X) = X + a • 1`: `← 2`, `← toeplitz_mul`, `toeplitz_congr hPQ`, `3`.
5. `hW : (1 + conj a • X) * T(S⁻¹) = 1`: `← 2`, `toeplitz_mul_inv d hS0`.
6. `opNorm_le_one_of_mul_eq ha.le hQ hW hY`.

## 7. `Toeplitz.lean`: Lemma B.3

### 7.1 `norm_eq_of_norm_sum_mul_eq`
`‖∑ b_j x_j‖ ≤ ∑ ‖b_j‖ ‖x_j‖ ≤ ∑ a_j ‖x_j‖ = ‖∑ b_j x_j‖` (`norm_sum_le`, `norm_mul`,
`Finset.sum_le_sum`).  Hence `∑ (a_j − ‖b_j‖) ‖x_j‖ = 0` (`Finset.sum_sub_distrib`, `sub_mul`,
`linarith`).  Each term is `≥ 0` (`mul_nonneg (sub_nonneg.2 (hb j)) (norm_nonneg _)`), so each is
`0` (`Finset.sum_eq_zero_iff_of_nonneg`, `Finset.mem_univ`); `mul_eq_zero` and `‖x_j‖ ≠ 0`
(`hx j`) give `a_j = ‖b_j‖`.

### 7.2 `norm_mulVec_eq_sum_of_opNorm_eq` (paper lines 1840–1856)
Let `s i := ∑ j, (A i j).re * ‖x j‖`, `y := fun j => (‖x j‖ : ℂ)`, `N := opNorm B = opNorm A`.
1. From `hdom`: `(A i j).im = 0` and `‖B i j‖ ≤ (A i j).re` (`Complex.le_def`); `s i ≥ 0`.
2. `‖(A *ᵥ y) i‖ = s i` (`mulVec_ofReal_norm`, `Complex.norm_of_nonneg`).
3. `‖(B *ᵥ x) i‖ ≤ s i` (`norm_mulVec_le_sum_of_norm_le hdom`).
4. `∑ ‖y i‖² = ∑ ‖x i‖² = 1` (`Complex.norm_real`, `norm_norm`, `hx1`).
5. Chain: `N² = ∑ ‖(B x)_i‖²` (`hxB`) `≤ ∑ (s i)²` (3, `pow_le_pow_left₀`) `= ∑ ‖(A y)_i‖²` (2)
   `≤ opNorm A² ∑ ‖y i‖²` (`sum_norm_sq_mulVec_le A y`) `= N²` (4, `hnorm`).
6. Second conjunct: all inequalities in 5 are equalities, so `∑ ‖(A y)_i‖² = opNorm A² =
   opNorm A² * ∑ ‖y i‖²` (4).
7. First conjunct: `∑ ((s i)² − ‖(B x)_i‖²) = 0` with nonnegative terms
   (`Finset.sum_eq_zero_iff_of_nonneg`), so `(s i)² = ‖(B x)_i‖²` and `s i = ‖(B x)_i‖`
   (`sq_eq_sq₀`).

### 7.3 `conjTranspose_mulVec_mulVec_pos` (paper lines 1861–1873, rearranged)
1. `hA0 : ∀ i j, 0 ≤ A i j` (`j ≤ i`: `(hA i j h).le`; else `hAu i j (not_le.1 h) ▸ le_rfl`).
2. `z := A *ᵥ y`; `0 ≤ z k` (`Finset.sum_nonneg`, `mul_nonneg`).
3. `Function.ne_iff.1 hy0` gives `j₀` with `y j₀ ≠ 0`, so `0 < y j₀`
   (`lt_of_le_of_ne (hy j₀) (Ne.symm _)`).
4. `0 < z (Fin.last d)`: `Finset.sum_pos'` with the term `j₀`:
   `mul_pos (hA _ _ (Fin.le_last j₀)) hj₀`.
5. `(Aᴴ *ᵥ z) i = ∑ k, star (A k i) * z k` (`Matrix.mulVec`, `dotProduct`,
   `Matrix.conjTranspose_apply`), and `star (A k i) = A k i` (`Complex.star_def`,
   `Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 (hA0 k i)).2.symm`).
6. `Finset.sum_pos'` again, nonnegative terms and the positive term `k = Fin.last d`:
   `mul_pos (hA _ _ (Fin.le_last i)) (4)`.

### 7.4 `lemmaB_3`
1. `obtain ⟨x, hx1, hxB⟩ := exists_sum_norm_sq_eq_one_and_eq_opNorm B`.
2. `hdom : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j`: if `j ≤ i`, `hBA`; else `i < j` and
   `rw [hBu i j h, hAu i j h]; simp`.
3. `obtain ⟨heq, hAy⟩ := norm_mulVec_eq_sum_of_opNorm_eq hdom hnorm hx1 hxB`.
4. `y := fun j => (‖x j‖ : ℂ)`; `heig := conjTranspose_mulVec_mulVec_eq A hAy :
   Aᴴ *ᵥ (A *ᵥ y) = ((opNorm A ^ 2 : ℝ) : ℂ) • y`.
5. `y ≠ 0` (else every `‖x j‖ = 0`, contradicting `hx1`) and `0 ≤ y j`
   (`Complex.zero_le_real.2 (norm_nonneg _)`).
6. `hpos : ∀ j, 0 < ‖x j‖`: `conjTranspose_mulVec_mulVec_pos hA hAu _ hy0 j` gives
   `0 < (Aᴴ *ᵥ (A *ᵥ y)) j = (opNorm A²) * ‖x j‖` (`heig`, `Pi.smul_apply`, `smul_eq_mul`); if
   `‖x j‖ = 0` the right side is `0`; so `‖x j‖ ≠ 0`, and `lt_of_le_of_ne`.
7. Fix `i j` with `j ≤ i`.  `norm_eq_of_norm_sum_mul_eq (b := B i ·) (a := fun j => (A i j).re)
   (fun j => …) hpos (heq i) j : ‖B i j‖ = (A i j).re` (the bound from `hdom` via `Complex.le_def`;
   `(B *ᵥ x) i = ∑ j, B i j * x j` is `rfl`).  Since `A i j` is real (`(A i j).im = 0`),
   `(‖B i j‖ : ℂ) = A i j` (`Complex.ext`; `simp`).

### 7.5 `norm_eq_of_opNorm_toeplitz_eq`
`lemmaB_3` with `A := toeplitz d a`, `B := toeplitz d c`: `hA` from `toeplitz_apply` (the `if`
is true; `a (i − j)` with `i − j ≤ d`) and `ha`; `hAu`, `hBu` from `toeplitz_apply_of_lt`; `hBA`
from `toeplitz_apply` and `hca`.  For `k ≤ d`, evaluate at `i := ⟨k, by omega⟩`, `j := 0`; `simp
[toeplitz_apply]` turns the entry identity into `(‖c k‖ : ℂ) = a k`.

## 8. `Toeplitz.lean`: Lemma 7.6

Notation: `c_odd := fun k => c (2 * k + 1)`, `c_even := fun k => c (2 * k)`,
`x_e := fun s => x (2 * s)`, `x_o := fun s => x (2 * s + 1)`.

### 8.1 `sum_range_two_mul`
Induction on `n`.  `zero`: `simp`.  `succ`: `2 * (n + 1) = 2 * n + 1 + 1` (`by ring`/`omega`),
`Finset.sum_range_succ` twice on the left, once on the right, `ih`, `add_assoc`.

### 8.2 `tconv_eq_zero_of_left`, `tconv_eq_zero_of_right`
`unfold tconv; exact Finset.sum_eq_zero fun j _ => by rw [hc (i - j) (Nat.sub_le i j), zero_mul]`
(the membership hypothesis is unused here: write `_`, not `hj`).  `_right`:
`unfold tconv; exact Finset.sum_eq_zero fun j hj => by rw [hx j (Nat.lt_succ_iff.1
(Finset.mem_range.1 hj)), mul_zero]` (tested).

### 8.3 `tconv_two_mul_add_one`
Unfold `tconv`.  `range (2 * r + 1 + 1) = range (2 * (r + 1))` (`congr 1; ring`); apply
`sum_range_two_mul (fun j => c (2 * r + 1 − j) * x j) (r + 1)` and `Finset.sum_add_distrib`.  For
`s < r + 1`: `2 * r + 1 − 2 * s = 2 * (r − s) + 1` and `2 * r + 1 − (2 * s + 1) = 2 * (r − s)`
(`omega`), so the two sums are `tconv c_odd x_e r` and `tconv c_even x_o r` (`Finset.sum_congr`).

### 8.4 `tconv_two_mul_add_two`
Unfold.  `Finset.sum_range_succ` splits the left sum over `range (2 * r + 2 + 1)` into
`∑_{j < 2(r+1)}` and `f (2r+2) = c 0 * x (2r+2)`.  `sum_range_two_mul _ (r + 1)` and
`Finset.sum_add_distrib` give `∑_{s<r+1} c (2(r+1−s)) x(2s) + ∑_{s<r+1} c (2(r−s)+1) x(2s+1)`
(`2r+2−2s = 2(r+1−s)`, `2r+2−(2s+1) = 2(r−s)+1`, `omega`).  The first sum plus `c 0 * x (2r+2)`
is `tconv c_even x_e (r + 1)` (`Finset.sum_range_succ` on the right; for `s = r+1`,
`2 * (r + 1 − (r + 1)) = 0`); the second is `tconv c_odd x_o r`.  Rearrange with `add_assoc`,
`add_comm` (or `abel`).

### 8.5 `opNorm_toeplitz_two_mul_add_one_le`
`opNorm_toeplitz_le_of_tconv (opNorm_nonneg _) fun x => ?_`; `N := opNorm (toeplitz m c_odd)`.
1. `range (2 * m + 1 + 1) = range (2 * (m + 1))`; `sum_range_two_mul` and
   `Finset.sum_add_distrib`: the left side is `Σ_even + Σ_odd` with
   `Σ_even = ∑_{r<m+1} ‖tconv c x (2r)‖²`, `Σ_odd = ∑_{r<m+1} ‖tconv c x (2r+1)‖²`.
2. Odd rows: for `r < m + 1`, `tconv c x (2r+1) = tconv c_odd x_e r` (8.3, and
   `tconv_eq_zero_of_left` for `c_even`: `c (2k) = 0` for `k ≤ r ≤ m` by `hc`).  So
   `Σ_odd ≤ N² ∑_{s<m+1} ‖x (2s)‖²` (`sum_norm_sq_tconv_le m c_odd x_e`).
3. Even rows: `Finset.sum_range_succ'` gives `Σ_even = ∑_{r<m} ‖tconv c x (2(r+1))‖² +
   ‖tconv c x 0‖²`; `tconv c x 0 = c 0 * x 0 = 0` (`tconv_zero`, `hc 0`).  For `r < m`,
   `2 (r+1) = 2r + 2` and `tconv c x (2r+2) = tconv c_odd x_o r` (8.4, `tconv_eq_zero_of_left`
   for `c_even` at `r + 1 ≤ m`).  So `Σ_even = ∑_{r<m} ‖tconv c_odd x_o r‖² ≤
   ∑_{r<m+1} ‖tconv c_odd x_o r‖²` (`Finset.sum_range_succ`, `sq_nonneg`)
   `≤ N² ∑_{s<m+1} ‖x (2s+1)‖²` (5.4).
4. Add: `≤ N² (∑_{s<m+1} ‖x(2s)‖² + ∑_{s<m+1} ‖x(2s+1)‖²) = N² ∑_{i<2m+2} ‖x i‖²`
   (`mul_add`, `Finset.sum_add_distrib`, `sum_range_two_mul`).

### 8.6 `opNorm_toeplitz_odd_le` (no hypothesis)
`opNorm_toeplitz_le_of_tconv (opNorm_nonneg _) fun x => ?_`; `N := opNorm (toeplitz (2m+1) c)`;
`x̃ := fun i => if i % 2 = 0 then x (i / 2) else 0`; `x̃ (2s) = x s`, `x̃ (2s+1) = 0`.
1. For every `r`: `tconv c x̃ (2r+1) = tconv c_odd x r` (8.3: `(fun s => x̃ (2s)) = x`, and
   `tconv_eq_zero_of_right` for the second term).
2. `∑_{r<m+1} ‖tconv c_odd x r‖² = ∑_{r<m+1} ‖tconv c x̃ (2r+1)‖² ≤
   ∑_{r<m+1} (‖tconv c x̃ (2r)‖² + ‖tconv c x̃ (2r+1)‖²)` (`le_add_of_nonneg_left`)
   `= ∑_{i<2m+2} ‖tconv c x̃ i‖²` (`sum_range_two_mul`) `≤ N² ∑_{i<2m+2} ‖x̃ i‖²` (5.4)
   `= N² ∑_{s<m+1} ‖x s‖²` (`sum_range_two_mul`, `x̃` facts, `add_zero`).

**Pitfall** (rv2): do not rewrite `2 * m + 1 + 1 = 2 * (m + 1)` in a term that mentions
`toeplitz (2 * m + 1) c` ("motive is not type correct": the matrix type is
`Fin (2 * m + 1 + 1)`).  Rewrite the `Finset.range` instead.  Tested proof:
```lean
  refine opNorm_toeplitz_le_of_tconv (opNorm_nonneg _) fun x => ?_
  set x' : ℕ → ℂ := fun i => if i % 2 = 0 then x (i / 2) else 0
  have he : ∀ s, x' (2 * s) = x s := fun s => by simp [x']
  have ho : ∀ s, x' (2 * s + 1) = 0 := fun s => by simp [x', Nat.add_mod]
  have hrow : ∀ r, tconv c x' (2 * r + 1) = tconv (fun k => c (2 * k + 1)) x r := fun r => by
    rw [tconv_two_mul_add_one, tconv_eq_zero_of_right _ (fun k _ => ho k), add_zero]
    simp only [he]
  have h2 := sum_norm_sq_tconv_le (2 * m + 1) c x'
  have hr : Finset.range (2 * m + 1 + 1) = Finset.range (2 * (m + 1)) := by ring_nf
  rw [hr, sum_range_two_mul, sum_range_two_mul] at h2
  simp only [he, ho, hrow, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h2
  refine le_trans ?_ h2
  exact Finset.sum_le_sum fun r _ => le_add_of_nonneg_left (sq_nonneg _)
```
The same `range` rewrite is the way to do step 1 of 8.5.

### 8.7 `lemma7_6`
`le_antisymm (opNorm_toeplitz_two_mul_add_one_le hc) (opNorm_toeplitz_odd_le m c)`.

## 9. Lean statements

Verbatim copy of the scaffold's docstrings, statements and definitions (generated mechanically; proof bodies normalized to `by sorry`).  Every file starts with the header of `Defs.lean`, `module`, the `public import`s, `@[expose] public noncomputable section`, `open Complex Polynomial Metric Real Filter Topology`, `open scoped ComplexConjugate ComplexOrder` (M03 files also `Matrix`), `namespace WL1`.

### `WeightedL1/Toeplitz/OpNorm.lean`

```lean
variable {ι : Type*} [Fintype ι]
-- (`variable [DecidableEq ι]` is added after `mulVec_ofReal_norm`)

/-- The squared Euclidean norm of `WithLp.toLp 2 x` is `∑ i, ‖x i‖ ^ 2`. -/
theorem norm_toLp_sq (x : ι → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by sorry

/-- If `|B_ij| ≤ A_ij` for all `i, j` (so that `A` is real and nonnegative), then
`|(B x)_i| ≤ ∑_j A_ij |x_j|`. -/
theorem norm_mulVec_le_sum_of_norm_le {A B : Matrix ι ι ℂ}
    (h : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j) (x : ι → ℂ) (i : ι) :
    ‖(B *ᵥ x) i‖ ≤ ∑ j, (A i j).re * ‖x j‖ := by sorry

/-- For a matrix with real entries, `A |x|` is the real vector `(∑_j A_ij |x_j|)_i`. -/
theorem mulVec_ofReal_norm {A : Matrix ι ι ℂ} (h : ∀ i j, (A i j).im = 0) (x : ι → ℂ)
    (i : ι) :
    (A *ᵥ fun j => (‖x j‖ : ℂ)) i = ((∑ j, (A i j).re * ‖x j‖ : ℝ) : ℂ) := by sorry

/-- The operator norm is nonnegative. -/
theorem opNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ opNorm A := by sorry

/-- `‖A x‖² ≤ ‖A‖² ‖x‖²`, with squared Euclidean norms written as sums. -/
theorem sum_norm_sq_mulVec_le (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ opNorm A ^ 2 * ∑ i, ‖x i‖ ^ 2 := by sorry

/-- If `‖A x‖² ≤ M² ‖x‖²` for every `x`, then `‖A‖ ≤ M`. -/
theorem opNorm_le_of_sum_norm_sq_le {A : Matrix ι ι ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖x i‖ ^ 2) :
    opNorm A ≤ M := by sorry

/-- The operator norm in terms of sums of squares. -/
theorem opNorm_le_iff {A : Matrix ι ι ℂ} {M : ℝ} (hM : 0 ≤ M) :
    opNorm A ≤ M ↔ ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖x i‖ ^ 2 := by sorry

/-- `A` is a contraction iff `‖A x‖² ≤ ‖x‖²` for every `x`. -/
theorem opNorm_le_one_iff {A : Matrix ι ι ℂ} :
    opNorm A ≤ 1 ↔ ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by sorry

/-- Homogeneity of the operator norm. -/
theorem opNorm_smul (r : ℂ) (A : Matrix ι ι ℂ) : opNorm (r • A) = ‖r‖ * opNorm A := by sorry

/-- **Entrywise domination**: if `|B_ij| ≤ A_ij` for all `i, j`, then `‖B‖ ≤ ‖A‖`
(the argument of the paper, lines 346–362). -/
theorem opNorm_le_of_norm_le {A B : Matrix ι ι ℂ} (h : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j) :
    opNorm B ≤ opNorm A := by sorry

/-- The scalar identity behind the Möbius lemma:
`|u + ā v|² - |v + a u|² = (1 - |a|²)(|u|² - |v|²)`. -/
theorem norm_sq_add_conj_mul_sub_norm_sq (u v a : ℂ) :
    ‖u + conj a * v‖ ^ 2 - ‖v + a * u‖ ^ 2 = (1 - ‖a‖ ^ 2) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by sorry

/-- `1 + ā w ≠ 0` for `|a| < 1`, `|w| ≤ 1`. -/
theorem one_add_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + conj a * w ≠ 0 := by sorry

/-- `1 - ā w ≠ 0` for `|a| < 1`, `|w| ≤ 1`. -/
theorem one_sub_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - conj a * w ≠ 0 := by sorry

/-- **Möbius lemma for matrices**: if `X` is a contraction, `|a| ≤ 1`, `1 + ā X` has a right
inverse `W` and `Y (1 + ā X) = X + a`, then `Y` is a contraction. -/
theorem opNorm_le_one_of_mul_eq {X Y W : Matrix ι ι ℂ} {a : ℂ} (ha : ‖a‖ ≤ 1)
    (hX : opNorm X ≤ 1) (hW : (1 + conj a • X) * W = 1) (hY : Y * (1 + conj a • X) = X + a • 1) :
    opNorm Y ≤ 1 := by sorry

/-- In finite dimension the operator norm is attained at a unit vector. -/
theorem exists_sum_norm_sq_eq_one_and_eq_opNorm [Nonempty ι] (A : Matrix ι ι ℂ) :
    ∃ x : ι → ℂ, ∑ i, ‖x i‖ ^ 2 = 1 ∧ ∑ i, ‖(A *ᵥ x) i‖ ^ 2 = opNorm A ^ 2 := by sorry

/-- A vector at which a bounded operator on a Hilbert space attains its norm is an eigenvector
of `T* T` for the eigenvalue `‖T‖²`:
`‖T*Ty - ‖T‖²y‖² ≤ ‖T‖²(‖T‖²‖y‖² - ‖Ty‖²) = 0` (a short route to line 1858; NOTEBOOK C-10). -/
theorem adjoint_apply_apply_eq_of_norm_apply_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) {y : E}
    (hy : ‖T y‖ = ‖T‖ * ‖y‖) :
    ContinuousLinearMap.adjoint T (T y) = ((‖T‖ ^ 2 : ℝ) : ℂ) • y := by sorry

/-- Matrix form of `adjoint_apply_apply_eq_of_norm_apply_eq`: if `‖A y‖ = ‖A‖ ‖y‖`, then
`Aᴴ A y = ‖A‖² y`. -/
theorem conjTranspose_mulVec_mulVec_eq (A : Matrix ι ι ℂ) {y : ι → ℂ}
    (hy : ∑ i, ‖(A *ᵥ y) i‖ ^ 2 = opNorm A ^ 2 * ∑ i, ‖y i‖ ^ 2) :
    Aᴴ *ᵥ (A *ᵥ y) = ((opNorm A ^ 2 : ℝ) : ℂ) • y := by sorry
```

### `WeightedL1/Toeplitz/Basic.lean`

```lean
/-- The entries of `toeplitz d c`. -/
theorem toeplitz_apply (d : ℕ) (c : ℕ → ℂ) (i j : Fin (d + 1)) :
    toeplitz d c i j = if (j : ℕ) ≤ i then c ((i : ℕ) - j) else 0 := by sorry

/-- `toeplitz d c` is lower triangular. -/
theorem toeplitz_apply_of_lt {d : ℕ} (c : ℕ → ℂ) {i j : Fin (d + 1)} (h : i < j) :
    toeplitz d c i j = 0 := by sorry

/-- `toeplitz d c` only depends on `c 0, …, c d`. -/
theorem toeplitz_congr {d : ℕ} {a b : ℕ → ℂ} (h : ∀ k ≤ d, a k = b k) :
    toeplitz d a = toeplitz d b := by sorry

/-- Two Toeplitz matrices are equal iff their sequences agree up to `d`. -/
theorem toeplitz_eq_toeplitz_iff {d : ℕ} {a b : ℕ → ℂ} :
    toeplitz d a = toeplitz d b ↔ ∀ k ≤ d, a k = b k := by sorry

/-- `opNorm (toeplitz d c)` only depends on `c 0, …, c d`. -/
theorem opNorm_toeplitz_congr {d : ℕ} {a b : ℕ → ℂ} (h : ∀ k ≤ d, a k = b k) :
    opNorm (toeplitz d a) = opNorm (toeplitz d b) := by sorry

/-- `toeplitz d` is additive. -/
theorem toeplitz_add (d : ℕ) (a b : ℕ → ℂ) :
    toeplitz d (fun k => a k + b k) = toeplitz d a + toeplitz d b := by sorry

/-- `toeplitz d` is homogeneous. -/
theorem toeplitz_const_mul (d : ℕ) (r : ℂ) (a : ℕ → ℂ) :
    toeplitz d (fun k => r * a k) = r • toeplitz d a := by sorry

/-- The Toeplitz matrix of the constant power series `r` is `r • 1`. -/
theorem toeplitz_coeff_C (d : ℕ) (r : ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (PowerSeries.C r)) = r • 1 := by sorry

/-- The Toeplitz matrix of the power series `1` is the identity. -/
theorem toeplitz_coeff_one (d : ℕ) :
    toeplitz d (fun k => PowerSeries.coeff k (1 : PowerSeries ℂ)) = 1 := by sorry

/-- `toeplitz d` is additive on power series. -/
theorem toeplitz_coeff_add (d : ℕ) (P Q : PowerSeries ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (P + Q)) =
      toeplitz d (fun k => PowerSeries.coeff k P) +
        toeplitz d (fun k => PowerSeries.coeff k Q) := by sorry

/-- `toeplitz d` is homogeneous on power series. -/
theorem toeplitz_coeff_C_mul (d : ℕ) (r : ℂ) (P : PowerSeries ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (PowerSeries.C r * P)) =
      r • toeplitz d (fun k => PowerSeries.coeff k P) := by sorry

/-- Entries of a product of two Toeplitz matrices: a truncated Cauchy product. -/
theorem toeplitz_mul_toeplitz_apply {d : ℕ} (a b : ℕ → ℂ) (i j : Fin (d + 1)) :
    (toeplitz d a * toeplitz d b) i j =
      if (j : ℕ) ≤ i then ∑ k ∈ Finset.range ((i : ℕ) - j + 1), a k * b ((i : ℕ) - j - k)
      else 0 := by sorry

/-- **`toeplitz d` is multiplicative** on power series: `T_d(fg) = T_d(f) T_d(g)`. -/
theorem toeplitz_mul {d : ℕ} (f g : PowerSeries ℂ) :
    toeplitz d (fun k => PowerSeries.coeff k (f * g)) =
      toeplitz d (fun k => PowerSeries.coeff k f) *
        toeplitz d (fun k => PowerSeries.coeff k g) := by sorry

/-- The Toeplitz matrix of `P⁻¹` is a right inverse of that of `P` when `P(0) ≠ 0`. -/
theorem toeplitz_mul_inv (d : ℕ) {P : PowerSeries ℂ} (hP : PowerSeries.constantCoeff P ≠ 0) :
    toeplitz d (fun k => PowerSeries.coeff k P) * toeplitz d (fun k => PowerSeries.coeff k P⁻¹) =
      1 := by sorry

/-- Cancellation of an invertible factor in truncated products of power series: if
`P S ≡ P' S` modulo `z^{n+1}` and `S(0) ≠ 0`, then `P ≡ P'` modulo `z^{n+1}`. -/
theorem coeff_eq_of_coeff_mul_eq {n : ℕ} {P P' S : PowerSeries ℂ}
    (hS : PowerSeries.constantCoeff S ≠ 0)
    (h : ∀ k ≤ n, PowerSeries.coeff k (P * S) = PowerSeries.coeff k (P' * S)) :
    ∀ k ≤ n, PowerSeries.coeff k P = PowerSeries.coeff k P' := by sorry

/-- `tconv c x i = ∑_{j ≤ i} c_{i-j} x_j`: the `i`-th coordinate of `T(c) x` for sequences
(the action of the infinite lower triangular Toeplitz matrix). -/
def tconv (c x : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (i + 1), c (i - j) * x j

/-- `tconv c x 0 = c 0 * x 0`. -/
theorem tconv_zero (c x : ℕ → ℂ) : tconv c x 0 = c 0 * x 0 := by sorry

/-- `tconv c x i` only depends on `c 0, …, c i` and `x 0, …, x i`. -/
theorem tconv_congr {c c' x x' : ℕ → ℂ} {i : ℕ} (hc : ∀ k ≤ i, c k = c' k)
    (hx : ∀ k ≤ i, x k = x' k) : tconv c x i = tconv c' x' i := by sorry

/-- The Toeplitz matrix acts on (the restriction of) a sequence by `tconv`. -/
theorem toeplitz_mulVec_apply {d : ℕ} (c x : ℕ → ℂ) (i : Fin (d + 1)) :
    (toeplitz d c *ᵥ fun j : Fin (d + 1) => x j) i = tconv c x i := by sorry

/-- `‖T_d(c) x‖² ≤ ‖T_d(c)‖² ‖x‖²`, as sums over `range (d + 1)`. -/
theorem sum_norm_sq_tconv_le (d : ℕ) (c x : ℕ → ℂ) :
    ∑ i ∈ Finset.range (d + 1), ‖tconv c x i‖ ^ 2 ≤
      opNorm (toeplitz d c) ^ 2 * ∑ j ∈ Finset.range (d + 1), ‖x j‖ ^ 2 := by sorry

/-- A bound `‖T_d(c) x‖² ≤ M² ‖x‖²` for all sequences `x` gives `‖T_d(c)‖ ≤ M`. -/
theorem opNorm_toeplitz_le_of_tconv {d : ℕ} {c : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : ℕ → ℂ, ∑ i ∈ Finset.range (d + 1), ‖tconv c x i‖ ^ 2 ≤
      M ^ 2 * ∑ j ∈ Finset.range (d + 1), ‖x j‖ ^ 2) :
    opNorm (toeplitz d c) ≤ M := by sorry

/-- **First column**: `∑_{k ≤ d} |c_k|² ≤ ‖T_d(c)‖²`. -/
theorem sum_norm_sq_le_opNorm_toeplitz_sq (d : ℕ) (c : ℕ → ℂ) :
    ∑ k ∈ Finset.range (d + 1), ‖c k‖ ^ 2 ≤ opNorm (toeplitz d c) ^ 2 := by sorry

/-- `|c_k| ≤ ‖T_d(c)‖` for `k ≤ d`. -/
theorem norm_le_opNorm_toeplitz {d : ℕ} (c : ℕ → ℂ) {k : ℕ} (hk : k ≤ d) :
    ‖c k‖ ≤ opNorm (toeplitz d c) := by sorry

/-- If `‖T_d(c)‖ ≤ 1` and `|c_0| = 1`, then `c_k = 0` for `1 ≤ k ≤ d`. -/
theorem eq_zero_of_opNorm_toeplitz_le_one {d : ℕ} {c : ℕ → ℂ} (h : opNorm (toeplitz d c) ≤ 1)
    (h0 : ‖c 0‖ = 1) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) : c k = 0 := by sorry

/-- The norm of a Toeplitz matrix with `c_k = 0` for `1 ≤ k ≤ d` (a scalar matrix) is `|c_0|`. -/
theorem opNorm_toeplitz_of_eq_zero {d : ℕ} {c : ℕ → ℂ} (hc : ∀ k, 1 ≤ k → k ≤ d → c k = 0) :
    opNorm (toeplitz d c) = ‖c 0‖ := by sorry

/-- **Scaling**: `‖T_d(r c)‖ = |r| ‖T_d(c)‖`. -/
theorem opNorm_toeplitz_smul (d : ℕ) (r : ℂ) (c : ℕ → ℂ) :
    opNorm (toeplitz d fun k => r * c k) = ‖r‖ * opNorm (toeplitz d c) := by sorry

/-- `tconv e x 0 = 0` when `e 0 = 0`. -/
theorem tconv_zero_of_eq_zero {e : ℕ → ℂ} (he : e 0 = 0) (x : ℕ → ℂ) : tconv e x 0 = 0 := by sorry

/-- Shifting the sequence: `(T(0, e_1, e_2, …) x)_{i+1} = (T(e_1, e_2, …) x)_i`. -/
theorem tconv_succ_of_eq_zero {e : ℕ → ℂ} (he : e 0 = 0) (x : ℕ → ℂ) (i : ℕ) :
    tconv e x (i + 1) = tconv (fun k => e (k + 1)) x i := by sorry

/-- **Shift lemma**: `‖T_{d+1}(0, e_1, …, e_{d+1})‖ = ‖T_d(e_1, …, e_{d+1})‖`. -/
theorem opNorm_toeplitz_succ_of_eq_zero {d : ℕ} {e : ℕ → ℂ} (he : e 0 = 0) :
    opNorm (toeplitz (d + 1) e) = opNorm (toeplitz d fun k => e (k + 1)) := by sorry

/-- **Domination** (Proposition 4.3, lines 346–362): if `|c_k| ≤ a_k` for `k ≤ d` (in
`ComplexOrder`, so `a_k` is real), then `‖T_d(c)‖ ≤ ‖T_d(a)‖`. -/
theorem opNorm_toeplitz_le_of_norm_le {d : ℕ} {c a : ℕ → ℂ} (h : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ a k) :
    opNorm (toeplitz d c) ≤ opNorm (toeplitz d a) := by sorry

/-- Domination with a real majorant `φ`: if `|c_k| ≤ φ_k` for `k ≤ d`, then
`‖T_d(c)‖ ≤ ‖T_d(φ)‖`. -/
theorem opNorm_toeplitz_le_of_norm_le_ofReal {d : ℕ} {c : ℕ → ℂ} {φ : ℕ → ℝ}
    (h : ∀ k ≤ d, ‖c k‖ ≤ φ k) :
    opNorm (toeplitz d c) ≤ opNorm (toeplitz d fun k => (φ k : ℂ)) := by sorry

/-- **Möbius lemma for Toeplitz matrices**: if `‖T_d(Q)‖ ≤ 1`, `|a| < 1` and
`P (1 + ā Q) ≡ Q + a` modulo `z^{d+1}`, then `‖T_d(P)‖ ≤ 1`
(`T_d(P) = (T_d(Q) + a)(1 + ā T_d(Q))⁻¹`). -/
theorem opNorm_toeplitz_mobius_le_one {d : ℕ} {P Q : PowerSeries ℂ} {a : ℂ} (ha : ‖a‖ < 1)
    (hQ : opNorm (toeplitz d fun k => PowerSeries.coeff k Q) ≤ 1)
    (hPQ : ∀ k ≤ d, PowerSeries.coeff k (P * (1 + PowerSeries.C (conj a) * Q)) =
      PowerSeries.coeff k (Q + PowerSeries.C a)) :
    opNorm (toeplitz d fun k => PowerSeries.coeff k P) ≤ 1 := by sorry
```

### `WeightedL1/Toeplitz.lean`

```lean
/-- Equality in a weighted triangle inequality: if `‖∑_j b_j x_j‖ = ∑_j a_j ‖x_j‖`, `‖b_j‖ ≤ a_j`
and every `x_j ≠ 0`, then `‖b_j‖ = a_j` for every `j`. -/
theorem norm_eq_of_norm_sum_mul_eq {κ : Type*} [Fintype κ] {b x : κ → ℂ} {a : κ → ℝ}
    (hb : ∀ j, ‖b j‖ ≤ a j) (hx : ∀ j, 0 < ‖x j‖)
    (h : ‖∑ j, b j * x j‖ = ∑ j, a j * ‖x j‖) : ∀ j, ‖b j‖ = a j := by sorry

/-- First half of Lemma B.3 (lines 1840–1856): if `|B_ij| ≤ A_ij`, `‖A‖ = ‖B‖` and `x` is a unit
vector at which `B` attains its norm, then with `y = |x|` all the inequalities
`|(Bx)_i| ≤ ∑_j A_ij |x_j| = (Ay)_i` are equalities, and `A` attains its norm at `y`. -/
theorem norm_mulVec_eq_sum_of_opNorm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hdom : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j) (hnorm : opNorm A = opNorm B)
    {x : ι → ℂ} (hx1 : ∑ i, ‖x i‖ ^ 2 = 1) (hxB : ∑ i, ‖(B *ᵥ x) i‖ ^ 2 = opNorm B ^ 2) :
    (∀ i, ‖(B *ᵥ x) i‖ = ∑ j, (A i j).re * ‖x j‖) ∧
      ∑ i, ‖(A *ᵥ fun j => (‖x j‖ : ℂ)) i‖ ^ 2 =
        opNorm A ^ 2 * ∑ i, ‖(‖x i‖ : ℂ)‖ ^ 2 := by sorry

/-- Positivity (lines 1861–1873): for a lower triangular `A` with positive entries on and below
the diagonal and a nonzero `y ≥ 0`, every coordinate of `Aᴴ A y` is positive. -/
theorem conjTranspose_mulVec_mulVec_pos {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hA : ∀ i j, j ≤ i → 0 < A i j) (hAu : ∀ i j, i < j → A i j = 0) {y : Fin (d + 1) → ℂ}
    (hy : ∀ j, 0 ≤ y j) (hy0 : y ≠ 0) (i : Fin (d + 1)) :
    0 < (Aᴴ *ᵥ (A *ᵥ y)) i := by sorry

/-- **Lemma B.3** (p. 27): if `A, B` are lower triangular, `A_{ij} > 0` and `|B_{ij}| ≤ A_{ij}`
for `j ≤ i`, and `‖A‖ = ‖B‖`, then `|B_{ij}| = A_{ij}` for `j ≤ i`. -/
theorem lemmaB_3 {d : ℕ} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hA : ∀ i j, j ≤ i → 0 < A i j) (hAu : ∀ i j, i < j → A i j = 0)
    (hBu : ∀ i j, i < j → B i j = 0) (hBA : ∀ i j, j ≤ i → (‖B i j‖ : ℂ) ≤ A i j)
    (hnorm : opNorm A = opNorm B) :
    ∀ i j, j ≤ i → (‖B i j‖ : ℂ) = A i j := by sorry

/-- Lemma B.3 for Toeplitz matrices: if `0 < a_k`, `|c_k| ≤ a_k` for `k ≤ d` and
`‖T_d(a)‖ = ‖T_d(c)‖`, then `|c_k| = a_k` for `k ≤ d`. -/
theorem norm_eq_of_opNorm_toeplitz_eq {d : ℕ} {a c : ℕ → ℂ} (ha : ∀ k ≤ d, 0 < a k)
    (hca : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ a k) (h : opNorm (toeplitz d a) = opNorm (toeplitz d c)) :
    ∀ k ≤ d, (‖c k‖ : ℂ) = a k := by sorry

/-- Splitting a sum over `range (2n)` into even and odd indices. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ r ∈ Finset.range n, (f (2 * r) + f (2 * r + 1)) := by sorry

/-- `tconv c x i = 0` if `c_k = 0` for `k ≤ i`. -/
theorem tconv_eq_zero_of_left {c : ℕ → ℂ} {i : ℕ} (hc : ∀ k ≤ i, c k = 0) (x : ℕ → ℂ) :
    tconv c x i = 0 := by sorry

/-- `tconv c x i = 0` if `x_k = 0` for `k ≤ i`. -/
theorem tconv_eq_zero_of_right (c : ℕ → ℂ) {x : ℕ → ℂ} {i : ℕ} (hx : ∀ k ≤ i, x k = 0) :
    tconv c x i = 0 := by sorry

/-- Odd rows split by the parity of the column:
`(T(c) x)_{2r+1} = (T(c_1, c_3, …) x_even)_r + (T(c_0, c_2, …) x_odd)_r`. -/
theorem tconv_two_mul_add_one (c x : ℕ → ℂ) (r : ℕ) :
    tconv c x (2 * r + 1) = tconv (fun k => c (2 * k + 1)) (fun s => x (2 * s)) r +
      tconv (fun k => c (2 * k)) (fun s => x (2 * s + 1)) r := by sorry

/-- Even rows split by the parity of the column:
`(T(c) x)_{2r+2} = (T(c_0, c_2, …) x_even)_{r+1} + (T(c_1, c_3, …) x_odd)_r`. -/
theorem tconv_two_mul_add_two (c x : ℕ → ℂ) (r : ℕ) :
    tconv c x (2 * r + 2) = tconv (fun k => c (2 * k)) (fun s => x (2 * s)) (r + 1) +
      tconv (fun k => c (2 * k + 1)) (fun s => x (2 * s + 1)) r := by sorry

/-- Lemma 7.6, upper bound: `‖T_{2m+1}(c)‖ ≤ ‖T_m(c_1, c_3, …, c_{2m+1})‖` when `c_{2j} = 0`
for `j ≤ m`. -/
theorem opNorm_toeplitz_two_mul_add_one_le {m : ℕ} {c : ℕ → ℂ} (hc : ∀ j ≤ m, c (2 * j) = 0) :
    opNorm (toeplitz (2 * m + 1) c) ≤ opNorm (toeplitz m fun k => c (2 * k + 1)) := by sorry

/-- Lemma 7.6, lower bound (no hypothesis: `T_m(c_1, c_3, …)` is the submatrix of `T_{2m+1}(c)`
with odd rows and even columns): `‖T_m(c_1, c_3, …, c_{2m+1})‖ ≤ ‖T_{2m+1}(c)‖`. -/
theorem opNorm_toeplitz_odd_le (m : ℕ) (c : ℕ → ℂ) :
    opNorm (toeplitz m fun k => c (2 * k + 1)) ≤ opNorm (toeplitz (2 * m + 1) c) := by sorry

/-- **Lemma 7.6** (p. 19): if `c_{2j} = 0` for `0 ≤ j ≤ m`, then
`‖T_{2m+1}(c)‖ = ‖T_m(c_1, c_3, …, c_{2m+1})‖`. -/
theorem lemma7_6 {m : ℕ} {c : ℕ → ℂ} (hc : ∀ j ≤ m, c (2 * j) = 0) :
    opNorm (toeplitz (2 * m + 1) c) = opNorm (toeplitz m fun k => c (2 * k + 1)) := by sorry
```

## 10. NOTEBOOK candidates

(Verdicts of the referee report `reviews/rv2_M03-M07.md` applied.)

- **B3-1 (S)** = coordinator C-10, Lemma B.3, line 1858: "By the spectral theorem,
  `A*Ay = ‖A‖²y`".  The argument is valid but terse (expand `y` in an orthonormal eigenbasis of
  `A*A`: `∑ λ_i |y_i|² = ‖Ay‖² = λ_max ∑ |y_i|²` forces `y` into the top eigenspace).  The
  formalization takes the shorter route `‖A*Ay − ‖A‖²y‖² = ‖A*Ay‖² − 2‖A‖²‖Ay‖² + ‖A‖⁴‖y‖² ≤
  ‖A‖²(‖A‖²‖y‖² − ‖Ay‖²) = 0` (uses only `‖A*‖ = ‖A‖`): `adjoint_apply_apply_eq_of_norm_apply_eq`.
  (The norm-attaining unit vector of line 1840 exists by compactness in finite dimension:
  `exists_sum_norm_sq_eq_one_and_eq_opNorm`.)
- **B3-3 (S, optional)**, Lemma B.3, lines 1861–1873: positivity of `y` can be obtained without
  the entries of `A*A`: `(Ay)_d = ∑_j A_{dj} y_j > 0` and `(A*Ay)_i ≥ A_{di}(Ay)_d > 0`
  (an equivalent rearrangement of `(A*A)_{ij} ≥ A_{di}A_{dj}`).
- **76-1 (S)**, Lemma 7.6, lines 1341–1349: the lower bound `‖T_n(c)‖ ≥ ‖B‖ =
  ‖T_m(c_1, c_3, …)‖` does not use the hypothesis `c_{2j} = 0` (`B` is the submatrix of odd rows
  and even columns of `T_n(c)`); only the upper bound does.  Formalized as
  `opNorm_toeplitz_odd_le` without hypothesis.
- **76-2 (D)**, Lemma 7.6: the formalization avoids the row/column permutation and the block
  matrix `M`; it works with `ℕ`-indexed vectors (`tconv`) and splits sums by parity
  (`sum_range_two_mul`, `tconv_two_mul_add_one`, `tconv_two_mul_add_two`).
- (Proposition 4.3, "`φ_j ≥ 0`" implied by `|c_j| ≤ φ_j`: merged into M07's **CF-3** = C-7; the
  domination lemma `opNorm_toeplitz_le_of_norm_le` takes the single ComplexOrder hypothesis
  `(‖c k‖ : ℂ) ≤ a k`.)
- Rejected by rv2 and dropped: B3-2 (existence of a maximizer; kept as a remark in B3-1), 43-2
  (`‖|x|‖ = ‖x‖` is standard), 73-1 (homogeneity is exactly what the paper uses).

## 11. Requests

- None to `Defs.lean`.  (Observation: `toeplitz` elaborates `c (i - j)` as `c (↑i - ↑j)` with
  natural subtraction, as intended; `toeplitz_apply` is `rfl`.)
- Tau Ceti (coordinator message): nothing needs vendoring for M03.
  `Matrix.exists_unit_eigenvector_conjTranspose_mul_self`
  (`TauCeti/Analysis/Matrix/Eigenvalues/OperatorNorm.lean`) would give the maximizer of 3.1 but
  not the eigenvector identity for the specific vector `y = |x|` of Lemma B.3; the Mathlib route
  of §3 is short.  `TauCeti/Analysis/Matrix/EntrywiseOpNorm.lean` bounds by `max |A_ij|`, which
  is not the domination we need.

## 12. Implementation notes

T03 (OpNorm.lean, Basic.lean): all 48 declarations proved following the blueprint.
* `norm_toLp_sq`: `rw [EuclideanSpace.norm_sq_eq]` closes the goal (no trailing `rfl`).
* `adjoint_apply_apply_eq_of_norm_apply_eq`: the real part of the inner product is computed by
  `simp [pow_two, Complex.mul_re]` (the coercions are `RCLike.ofReal`).
* `toeplitz_mul_toeplitz_apply`: new private helper `sum_range_reflect_mul`
  (`∑ a(n-m) b m = ∑ a k b(n-k)`), avoiding a `set n` whose equation the linter flags.
* `if_pos` replaced by `simp only [show … by omega, ↓reduceIte]` (deprecated).
* (3.1 and 5.5 recipes pasted verbatim; they compile.)

T04 (Toeplitz.lean): all 13 declarations proved, following 7.x/8.x and the §13 proofs.
* `opNorm_toeplitz_two_mul_add_one_le`: the final add step is `simp only [Finset.sum_add_distrib, sq]`
  then `nlinarith [hE, hO]` (linear after unfolding).
* `tconv_two_mul_add_two`: after the rewrites, `simp only [Nat.sub_self, mul_zero]; ring`.

## 13. Appendix: tested assembly proofs

The following proofs were compiled (no errors, no warnings besides `sorry`, project linters
`weak.linter.mathlibStandardSet` and `unusedVariables.analyzeTactics` on) in a scratch file
importing the merged tree (`import WeightedL1`, main `914da42`).  They only use the helpers of
this module, so they can be pasted as the proofs of the corresponding declarations (replace
`example` by the declaration; the statements are identical).  `↓reduceIte` with a
`show (j : ℕ) ≤ i from _` simp argument replaces the deprecated `if_pos`/`if_neg`.  (rv2:
long lines wrapped; `intro i j _` in `lemmaB_3`, the hypothesis `j ≤ i` being unused.)

```lean
-- proof of `opNorm_toeplitz_mobius_le_one`
example {d : ℕ} {P Q : PowerSeries ℂ} {a : ℂ} (ha : ‖a‖ < 1)
    (hQ : opNorm (toeplitz d fun k => PowerSeries.coeff k Q) ≤ 1)
    (hPQ : ∀ k ≤ d, PowerSeries.coeff k (P * (1 + PowerSeries.C (conj a) * Q)) =
      PowerSeries.coeff k (Q + PowerSeries.C a)) :
    opNorm (toeplitz d fun k => PowerSeries.coeff k P) ≤ 1 := by
  set X := toeplitz d fun k => PowerSeries.coeff k Q
  have hQ0 : ‖PowerSeries.constantCoeff Q‖ ≤ 1 := by
    have := norm_le_opNorm_toeplitz (d := d) (fun k => PowerSeries.coeff k Q) (Nat.zero_le d)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    exact this.trans hQ
  have hS0 : PowerSeries.constantCoeff (1 + PowerSeries.C (conj a) * Q) ≠ 0 := by
    simpa using one_add_conj_mul_ne_zero ha hQ0
  have hTS : toeplitz d (fun k => PowerSeries.coeff k (1 + PowerSeries.C (conj a) * Q)) =
      1 + conj a • X := by
    rw [toeplitz_coeff_add, toeplitz_coeff_one, toeplitz_coeff_C_mul]
  have hTQa : toeplitz d (fun k => PowerSeries.coeff k (Q + PowerSeries.C a)) = X + a • 1 := by
    rw [toeplitz_coeff_add, toeplitz_coeff_C]
  have hY : (toeplitz d fun k => PowerSeries.coeff k P) * (1 + conj a • X) = X + a • 1 := by
    rw [← hTS, ← toeplitz_mul, toeplitz_congr hPQ, hTQa]
  have hW : (1 + conj a • X) * toeplitz d (fun k => PowerSeries.coeff k
      (1 + PowerSeries.C (conj a) * Q)⁻¹) = 1 := by
    rw [← hTS, toeplitz_mul_inv d hS0]
  exact opNorm_le_one_of_mul_eq ha.le hQ hW hY

-- proof of `coeff_eq_of_coeff_mul_eq`
example {n : ℕ} {P P' S : PowerSeries ℂ}
    (hS : PowerSeries.constantCoeff S ≠ 0)
    (h : ∀ k ≤ n, PowerSeries.coeff k (P * S) = PowerSeries.coeff k (P' * S)) :
    ∀ k ≤ n, PowerSeries.coeff k P = PowerSeries.coeff k P' := by
  have h1 := toeplitz_congr h
  rw [toeplitz_mul, toeplitz_mul] at h1
  have h2 : toeplitz n (fun k => PowerSeries.coeff k P) =
      toeplitz n (fun k => PowerSeries.coeff k P') := by
    calc _ = toeplitz n (fun k => PowerSeries.coeff k P) *
          toeplitz n (fun k => PowerSeries.coeff k S) *
          toeplitz n (fun k => PowerSeries.coeff k S⁻¹) := by
            rw [Matrix.mul_assoc, toeplitz_mul_inv n hS, Matrix.mul_one]
      _ = _ := by rw [h1, Matrix.mul_assoc, toeplitz_mul_inv n hS, Matrix.mul_one]
  exact toeplitz_eq_toeplitz_iff.1 h2

-- proof of `lemmaB_3`
example {d : ℕ} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hA : ∀ i j, j ≤ i → 0 < A i j) (hAu : ∀ i j, i < j → A i j = 0)
    (hBu : ∀ i j, i < j → B i j = 0) (hBA : ∀ i j, j ≤ i → (‖B i j‖ : ℂ) ≤ A i j)
    (hnorm : opNorm A = opNorm B) :
    ∀ i j, j ≤ i → (‖B i j‖ : ℂ) = A i j := by
  obtain ⟨x, hx1, hxB⟩ := exists_sum_norm_sq_eq_one_and_eq_opNorm B
  have hdom : ∀ i j, (‖B i j‖ : ℂ) ≤ A i j := by
    intro i j
    by_cases h : j ≤ i
    · exact hBA i j h
    · rw [hBu i j (not_le.1 h), hAu i j (not_le.1 h)]; simp
  obtain ⟨heq, hAy⟩ := norm_mulVec_eq_sum_of_opNorm_eq hdom hnorm hx1 hxB
  have heig := conjTranspose_mulVec_mulVec_eq A hAy
  have hyn : ∀ j, (0 : ℂ) ≤ (‖x j‖ : ℂ) := fun j => Complex.zero_le_real.2 (norm_nonneg _)
  have hy0 : (fun j => (‖x j‖ : ℂ)) ≠ 0 := by
    intro h0
    have : ∑ i, ‖x i‖ ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
      have := congrFun h0 i; simp at this; simp [this]
    rw [hx1] at this; exact one_ne_zero this
  have hpos : ∀ j, 0 < ‖x j‖ := by
    intro j
    have h := conjTranspose_mulVec_mulVec_pos hA hAu hyn hy0 j
    rw [heig] at h
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    simp [← h0] at h
  intro i j _
  have hb : ∀ j, ‖B i j‖ ≤ (A i j).re := fun j => by
    have := (Complex.le_def.1 (hdom i j)).1; simpa using this
  have := norm_eq_of_norm_sum_mul_eq (b := fun j => B i j) (a := fun j => (A i j).re) hb hpos
    (heq i) j
  have him : (A i j).im = 0 := by have := (Complex.le_def.1 (hdom i j)).2; simpa using this.symm
  apply Complex.ext <;> simp [this, him]

-- proof of `norm_eq_of_opNorm_toeplitz_eq`
example {d : ℕ} {a c : ℕ → ℂ} (ha : ∀ k ≤ d, 0 < a k)
    (hca : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ a k) (h : opNorm (toeplitz d a) = opNorm (toeplitz d c)) :
    ∀ k ≤ d, (‖c k‖ : ℂ) = a k := by
  have hB := lemmaB_3 (A := toeplitz d a) (B := toeplitz d c)
    (fun i j hji => by
      simp only [toeplitz_apply, show (j : ℕ) ≤ i from hji, ↓reduceIte]
      exact ha _ ((Nat.sub_le _ _).trans (Fin.is_le i)))
    (fun i j h => toeplitz_apply_of_lt a h) (fun i j h => toeplitz_apply_of_lt c h)
    (fun i j hji => by
      simp only [toeplitz_apply, show (j : ℕ) ≤ i from hji, ↓reduceIte]
      exact hca _ ((Nat.sub_le _ _).trans (Fin.is_le i))) h
  intro k hk
  have := hB ⟨k, by omega⟩ 0 (Fin.zero_le _)
  simpa [toeplitz_apply] using this

-- proof of `lemma7_6`
example {m : ℕ} {c : ℕ → ℂ} (hc : ∀ j ≤ m, c (2 * j) = 0) :
    opNorm (toeplitz (2 * m + 1) c) = opNorm (toeplitz m fun k => c (2 * k + 1)) :=
  le_antisymm (opNorm_toeplitz_two_mul_add_one_le hc) (opNorm_toeplitz_odd_le m c)

-- proof of `opNorm_toeplitz_succ_of_eq_zero`
example {d : ℕ} {e : ℕ → ℂ} (he : e 0 = 0) :
    opNorm (toeplitz (d + 1) e) = opNorm (toeplitz d fun k => e (k + 1)) := by
  apply le_antisymm
  · refine opNorm_toeplitz_le_of_tconv (opNorm_nonneg _) fun x => ?_
    rw [Finset.sum_range_succ', tconv_zero_of_eq_zero he x]
    simp only [tconv_succ_of_eq_zero he, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    refine (sum_norm_sq_tconv_le d (fun k => e (k + 1)) x).trans ?_
    have hs : ∑ j ∈ Finset.range (d + 1), ‖x j‖ ^ 2 ≤
        ∑ j ∈ Finset.range (d + 1 + 1), ‖x j‖ ^ 2 := by
      rw [Finset.sum_range_succ (fun j => ‖x j‖ ^ 2) (d + 1)]
      exact le_add_of_nonneg_right (sq_nonneg ‖x (d + 1)‖)
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  · refine opNorm_toeplitz_le_of_tconv (opNorm_nonneg _) fun x => ?_
    set x' : ℕ → ℂ := fun j => if j ≤ d then x j else 0
    have h1 : ∑ i ∈ Finset.range (d + 1), ‖tconv (fun k => e (k + 1)) x i‖ ^ 2 =
        ∑ i ∈ Finset.range (d + 1 + 1), ‖tconv e x' i‖ ^ 2 := by
      rw [Finset.sum_range_succ' (fun i => ‖tconv e x' i‖ ^ 2), tconv_zero_of_eq_zero he]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [tconv_succ_of_eq_zero he]
      congr 2
      refine tconv_congr (fun _ _ => rfl) fun k hk => ?_
      have := Finset.mem_range.1 hi
      simp only [x', show k ≤ d by omega, ↓reduceIte]
    have h2 : ∑ j ∈ Finset.range (d + 1 + 1), ‖x' j‖ ^ 2 =
        ∑ j ∈ Finset.range (d + 1), ‖x j‖ ^ 2 := by
      rw [Finset.sum_range_succ]
      simp only [x', show ¬ d + 1 ≤ d by omega, ↓reduceIte, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [show j ≤ d by have := Finset.mem_range.1 hj; omega, ↓reduceIte]
    rw [h1, ← h2]
    exact sum_norm_sq_tconv_le (d + 1) e x'
```

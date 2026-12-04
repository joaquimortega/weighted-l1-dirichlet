# rv7 — Cross-module interface reconciliation (all modules)

Referee rv7, branch `rv/rv7`, scaffold at `4a60aac`.  Scope: the interfaces *between* modules
M00–M13 (names, forms, imports, duplicates, pinned statements, Mathlib names cited by the docs).
Per-module truth and faithfulness are left to rv1–rv6.

## Verdict

The interfaces are in good shape.  **No blockers.  One major** (an import gap in M08, finding 1).
The other findings are minor: duplicated content (findings 2–5, 13), deprecated or misnamed Mathlib lemmas in the
proof sketches, one literal assembly that times out, and README drift.

## Method

I used Lean as the ground truth and scripts in a private scratch directory (not committed).
* **Declarations.**  A `MetaM` dump of every constant whose module is under `WeightedL1`.  For each
  one it records the module, the line of the declaration keyword (`selectionRange`), private or
  not, every binder (name, binder info, type, whether it is a proof) and the conclusion.  It also
  records a second form with M13's `tanHerglotz` and `tanTrigPhase` delta-unfolded.  That is 570
  source declarations, 16 of them private; the count matches a regex scan of the sources.
* **Doc citations.**  I extracted every identifier in backticks (multi-line spans included) and in
  code blocks of `blueprint/M01…M13`, 3300 distinct tokens.  Each was resolved with Lean's
  `ResolveName.resolveGlobalName` from namespace `WL1`, with the files' `open`s, and checked for
  `@[deprecated]`.  Tokens that resolve only as "constant + field projection" were `#check`ed
  separately.
* **Compiled checks** (`lake env lean`, one process at a time):
  * the docs' assembly appendices: M03 §13 (6 examples), M07 §13 (12 examples), M13 §13
    `Bridges.lean` and `Compose.lean`;
  * my own cross-module assemblies, transcribed from the doc steps with `sorry` only for local
    arithmetic: M08 §4.1 and §4.3, M09 §3.8, M10 §3.4 and §3.6, M11 §5.10 and §6.1–6.2, M12
    §2.2–2.5;
  * the proposed fixes below;
  * `WL1Challenge.lean`.

## Results by check

1. **Cited names exist and the forms match.**  Every `WL1` name that a doc relies on exists.  The
   only cited `WL1`-style names that do not exist are ones the docs themselves describe as removed
   or planned:
   * F's old defect lemmas (`continuous_defect`, `defect_nonneg`, `integral_defect_eq_zero`,
     `defect_eq_zero`), at `M10_Arbitrary.md:641`;
   * `conjRecip_C_mul_eq_conj_mul`, at `M13_Equality.md:605`;
   * the private helper `oddCoeff_eq`, planned at `M13_Equality.md:403`.

   Three checks found no mismatch:
   * the 74 cross-module signature quotes in the docs (binder names, explicitness, explicit-argument
     order, hypothesis types, conclusion), up to notation such as `coeff` for
     `PowerSeries.coeff` or `σ̂ 0`;
   * the 989 lemma applications in prose and sketches, checked for arity and for proof-versus-data
     position of each argument;
   * the 557 Lean statements quoted in the docs' "Lean statements" sections, all identical to the
     scaffold (whitespace-normalised).

   All compiled assemblies elaborate against the merged scaffold, except the one-shot `refine` of
   M12 §2.4 (finding 6).  The M07 appendix was previously checked only against stubs of M04; it now
   compiles against the real M04.  The "Depends on" module attributions are correct, with one
   cosmetic slip.  `M10_Arbitrary.md:25-26` lists M02's `IsRefPoly.beta_symm` and `lemma2_1_symm`
   under the M01 bullet; the text says "M02 draft".
2. **Duplicates.**  No name is declared twice, private names included (the merged tree builds).  No
   doc-planned helper (for example M13's `oddCoeff_eq`) collides with an existing public name.
   There is no exact statement duplicate except one, which is visible only after unfolding
   `tanHerglotz` (finding 2).  There are near-duplicates and re-derivations in findings 3–5 and 13.
   `norm_lt_one_of_schurClass` (M08) and `SchurClass.eqOn_of_norm_apply_zero_eq_one` (M07) are
   different facts.
3. **Import order.**  There are no cycles.  The README §3 "Depends on" column is consistent with the
   actual `import` lines; some transitive dependencies are not listed (finding 10).
   * The module-level check is exhaustive: every cross-module name cited in a doc lies in the
     import closure of that module's files.  The exceptions are mentions of downstream users
     ("provides to M12/M13"), which are not dependencies.
   * The per-file check is keyed on section headings and bold bullets naming the subject lemma.
     It found one cross-module name outside the closure of the subject's file (finding 1) and the
     within-file forward references of finding 9.  This matters for the split modules M03, M07,
     M08 and M13.
4. **Pinned statements.**  `python3 scripts/make_challenge.py`, run on a scratch copy, passes: all
   30 docstrings and statements occur verbatim exactly once, each in the module listed in README §3.
   The regenerated `WL1Challenge.lean` and `comparator/config.json` are byte-identical to the
   tracked ones, and `WL1Challenge.lean` compiles.  No tracked file was modified.
5. **Mathlib names.**  Confirmed with `#check`:
   * deprecated: `if_pos`, `if_neg`, `Fin.lt_iff_val_lt_val`, `Set.mem_setOf_eq`, `mul_le_one₀`,
     `div_left_inj'`, and also `Polynomial.ext` and `Polynomial.ext_iff`;
   * nonexistent: `continuous_finset_sum`, `even_zero`, `sq_eq_one_iff_of_nonneg`,
     `Polynomial.eval_finset_sum`.

   Uses in the docs are in findings 7–8.  Docs that mention them only as warnings (M03 §0, M07,
   M11, M13 notes) are fine.
6. **README §5.**  Every name listed is provided by its module.  The placeholders `abs_…_le_l1` and
   `intervalIntegrable_…` are `abs_integral_mul_le` and `intervalIntegrable_of_norm_le`,
   `intervalIntegrable_of_abs_le` and `intervalIntegrable_ofReal_mul`.  A few loose forms are listed
   in finding 10.

## Findings

### 1. [major] M08 §3.15 relies on M06 `analyticAt_tan`, which `Herglotz/Basic.lean` does not import

* **Doc:** `blueprint/M08_Herglotz.md:361-368` (§3.15 `analyticAt_tan_comp_of_cos_ne_zero`,
  primary route `(analyticAt_tan hc).comp hf`).  M06 is also listed in the doc's "Depends on"
  (`M08_Herglotz.md:61`) and Requests (`M08_Herglotz.md:1188-1189`).
* **Lean:** the declaration is `WeightedL1/Herglotz/Basic.lean:140`.  That file imports only
  `WeightedL1.Fourier`, `WeightedL1.Jets` and `WeightedL1.Strip` (`Basic.lean:8-10`).
  `analyticAt_tan` is at `WeightedL1/TanSeries.lean:162`.  As written, the primary route fails with
  "unknown identifier".  A Mathlib-only fallback is given in the same paragraph.
* **Fix (either):**
  * (a) Add `public import WeightedL1.TanSeries` to `WeightedL1/Herglotz/Basic.lean`.  There is no
    cycle, since `TanSeries` imports only `Jets`, and no name clash.  The proof becomes
    `(analyticAt_tan hc).comp hf`, which I checked compiles.  This needs coordinator approval
    because it changes imports.
  * (b) Make the Mathlib fallback the primary route in §3.15: `U := {w | Complex.cos w ≠ 0}` is
    open, `Complex.differentiableAt_tan.2`, then `DifferentiableOn.analyticAt`.  Delete the M06
    reference there.

  Optionally, move this generic lemma to M06 as a corollary of `analyticAt_tan`.

### 2. [minor] `taylorCoeff_tanHerglotz_pos` is a verbatim copy of `lemma4_6_pos`

* **Lean:** `WeightedL1/Equality/Common.lean:112` and `WeightedL1/Herglotz/TanJet.lean:64` have the
  same binders in the same order.  After unfolding `tanHerglotz` (`Equality/Common.lean:41`) they
  have the same conclusion.  This is the only exact duplicate in the project.
* **Doc:** `blueprint/M13_Equality.md:190-191`, which labels it a bridge.
* **Fix:** keep M08's `lemma4_6_pos`.  M13 may keep the bridge with the one-line proof
  `lemma4_6_pos hσm hσ h0 hk hkd hpos`, as its doc says.  Otherwise delete it and use
  `lemma4_6_pos` with `show`/`unfold tanHerglotz`.  No statement change is needed; record it as
  intentional.

### 3. [minor] `coeff_eq_conj_of_conjRecip_eq` (M13) duplicates M01's `coeff_reflect_of_conjRecip_eq`

* **Lean:** `WeightedL1/Equality/Common.lean:195` (`p.coeff j = conj (p.coeff (n - j))`) and
  `WeightedL1/Fourier.lean:335` (`p.coeff (n - j) = conj (p.coeff j)`): same hypotheses
  `(hpc : conjRecip n p = p) {j} (hj : j ≤ n)`, conjugate-flipped conclusions.
* **Doc:** `blueprint/M13_Equality.md:279-281` re-derives it from `coeff_conjRecip`.
* **Fix:** keep M01's lemma.  Either delete M13's and rewrite with the M01 lemma, or keep it as a
  corollary with the proof
  `by rw [coeff_reflect_of_conjRecip_eq hpc hj, Complex.conj_conj]` (checked).

### 4. [minor] M13 §3.1 re-proves "Lemma B.3 for Toeplitz matrices", which M03 provides

* **Doc:** `blueprint/M13_Equality.md:159-169`.  Steps 3–4 apply `lemmaB_3` and do the `Fin` entry
  bookkeeping by hand.
* **Lean:** `norm_eq_of_opNorm_toeplitz` (`WeightedL1/Equality/Common.lean:79`) versus M03's
  `norm_eq_of_opNorm_toeplitz_eq` (`WeightedL1/Toeplitz.lean:65`).  M07 already suggested this
  route (`blueprint/M07_CaratheodoryFejer.md:569-571`).
* **Fix:** replace steps 3–4 with the following (checked):
  ```lean
  norm_eq_of_opNorm_toeplitz_eq hpos hle
    (le_antisymm (hα.trans hη.ge) (opNorm_toeplitz_le_of_norm_le hle)) k hk
  ```

### 5. [minor] `taylorCoeff` of a constant multiple is re-proved in M12 and M13

* **Doc:** `blueprint/M12_Rigidity.md:95-96` (§2.3 step 3) and `blueprint/M13_Equality.md:206-208`
  (§4.3 `taylorCoeff_mul_herglotz`).  Both unfold `taylorCoeff` and use
  `iteratedDeriv_const_mul_field`.
* **Lean:** M07 provides `taylorCoeff_const_mul`
  (`WeightedL1/CaratheodoryFejer/Schur.lean:76`), imported by both files.
* **Fix:** cite it.  Both of these compile:
  * M12: `rw [taylorCoeff_const_mul, hFk k hk]`;
  * `taylorCoeff_mul_herglotz`: `rw [taylorCoeff_const_mul, taylorCoeff_herglotz hσm hσ]; split_ifs <;> ring`.

### 6. [minor] M12 §2.4: the doc's one-shot assembly hits the heartbeat limit

* **Doc:** `blueprint/M12_Rigidity.md:107-110`:
  `refine ⟨fun z => 4 / ↑π * Complex.arctan (B z), (arctan_comp_of_norm_lt hBd hB1).1, ⟨4 / π * M, ?_, fun z hz => ?_⟩, taylorCoeff_arctan_eq_of_taylorCoeff_eq … hBk⟩`
* **Lean:** with the scaffold statement `WeightedL1/Rigidity.lean:48`, this gives "(deterministic)
  timeout at `whnf`, maximum number of heartbeats (200000)".  The `.1, .2` variant times out as
  well.  Each cross-module piece typechecks on its own.  The trigger is that
  `(arctan_comp_of_norm_lt hBd hB1).1` sits inline in the anonymous constructor:
  * every variant with that term inline timed out;
  * every variant that supplies it by a separate `exact` or `have` elaborated.
* **Fix:** move that conjunct out and split the goals (checked):
  ```lean
  have hj := taylorCoeff_arctan_eq_of_taylorCoeff_eq hμ q
    (hBd.analyticAt (Metric.ball_mem_nhds 0 one_pos)) hBk
  refine ⟨fun z => 4 / ↑π * Complex.arctan (B z), ?_, ?_, ?_⟩
  · exact (arctan_comp_of_norm_lt hBd hB1).1
  · refine ⟨4 / π * M, ?_, fun z hz => ?_⟩ <;> …
  · exact hj
  ```

### 7. [minor] Deprecated or nonexistent Mathlib names used in proof sketches

All are confirmed with `#check` in this Mathlib.  Use the listed replacement.
* **`if_pos` / `if_neg`** (deprecated; use `ite_eq_left`/`ite_eq_right`, `simp [h]`, `↓reduceIte`
  or `split_ifs`):
  * `M06_TanSeries.md:121`, `137`, `304`;
  * `M08_Herglotz.md:274`, `437`;
  * `M09_ConjRecip.md:242`;
  * `M10_Arbitrary.md:104`;
  * inside M13's "verified" snippets, `M13_Equality.md:651`, `673`, `1085`.  These emit
    deprecation warnings, so the claim "compiled (only `sorry` warnings)" at `M13_Equality.md:621`
    is not quite true.
* **`Polynomial.ext`** (deprecated in favour of `AddMonoidAlgebra.ext`; `Polynomial.ext_iff` is
  deprecated too): `M01_Fourier.md:297`, `301`, `325`.  Use the `ext j` tactic, which raises no
  warning.
* **`Set.mem_setOf_eq`**: `M05_Strip.md:53`.  Use `Set.mem_ofPred_eq`, or note that membership in
  `strip` is `Iff.rfl`.
* **`div_left_inj'`**: `M05_Strip.md:174`.  Use `div_left_inj₀`.
* **`continuous_finset_sum`** (nonexistent): `M04_Jets.md:256`.  Use `continuous_finsetSum`.
* **`sq_eq_one_iff_of_nonneg`** (nonexistent): `M03_Toeplitz.md:175`.  Drop it and keep the listed
  alternatives `pow_eq_one_iff_of_nonneg` and `sq_eq_sq₀`.
* **`Polynomial.eval_finset_sum`** (nonexistent): `M13_Equality.md:199`.  Keep only
  `Polynomial.eval_finsetSum`.

### 8. [minor] Names cited without their namespace (unknown identifier under the files' `open`s)

* `Ico_subset_Icc_self` at `M01_Fourier.md:430`: use `Set.Ico_subset_Icc_self`.
* `intervalIntegral_add_zsmul_eq` at `M01_Fourier.md:190`: use
  `Function.Periodic.intervalIntegral_add_zsmul_eq`.
* `integral_congr` at `M09_ConjRecip.md:257` and `302`: use `intervalIntegral.integral_congr`.
* `integral_lt_integral_of_continuousOn_of_le_of_exists_lt` at `M10_Arbitrary.md:621`: add the
  `intervalIntegral.` prefix.
* `coeff_zero_eq_constantCoeff_apply` at `M06_TanSeries.md:306` and `coeff_zero_eq_constantCoeff`
  at `M07_CaratheodoryFejer.md:230`: add the `PowerSeries.` prefix.

### 9. [minor] Proof sketches that use a lemma declared later in the same file

* `norm_ph_le_one` (`WeightedL1/Fourier.lean:100`) is proved via `norm_ph`
  (`WeightedL1/Fourier.lean:104`); see `M01_Fourier.md:118`.
* `hasJet_id` (`WeightedL1/Jets.lean:141`) is proved via `hasJet_polynomial`
  (`WeightedL1/Jets.lean:150`); see `M04_Jets.md:212`.

**Fix:** move the used lemma above its user (`check_statements.py` accepts reordering), or use the
direct routes the docs also give.

### 10. [minor] README drift (`blueprint/README.md`)

* `:169-170`, `lemma4_5`: the description lists "jet `σ̂(0), 2σ̂(1), …`".  The actual `lemma4_5`
  (`WeightedL1/Herglotz/Basic.lean:161`) is: holomorphic, `|Re| < 1`, `AnalyticAt` of `b`, and
  `tan(π/4 · H_*) ∈ 𝒮`.  The jet is `hasJet_herglotz` and `taylorCoeff_herglotz`
  (`Basic.lean:83`, `:106`).  Fix the description.
* `:135-137`, `integral_realTrig_mul (σ) (hσ…)`, "against a bounded measurable function": the
  actual form is `integral_realTrig_mul (d) (ξ₀) (ξ) {σ} (hσ : IntervalIntegrable σ volume 0 (2 * π))`
  (`WeightedL1/Fourier.lean:420`).  Replace `abs_…_le_l1` with `abs_integral_mul_le`
  (`Fourier.lean:163`), and `intervalIntegrable_…` with the three actual names.
* `:129`, `l1Norm_comp_rotate (τ : ℝ)`: the actual form is `(p : ℂ[X]) (τ : ℝ)`
  (`Fourier.lean:284`).
* `:141`, `opNorm_toeplitz_le_of_norm_le`: the actual hypothesis is the ComplexOrder
  `(h : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ a k)` (`WeightedL1/Toeplitz/Basic.lean:173`).  It is equivalent but
  should be stated as such.
* `:83-84` (§3 table): M11 also uses M09 (`sigmaEven`, `sigmaOdd`), and M12 uses M03
  (`opNorm_toeplitz_smul`, `opNorm_nonneg`).  Both are transitive and fine, but they are not listed.
* `:199-204` (§6 graph):
  * the edge M10 → M11 is missing (`Dirichlet.lean` imports `Arbitrary`), and so is M09 → M11;
  * M01's branch is drawn into the M03 → M07 line, as if M07 depended on M01.  It does not; M08 is
    the module that needs M01;
  * M09 is drawn twice.

### 11. [minor] Stale or inaccurate statements in the docs

* `M09_ConjRecip.md:56`: "Private helpers (file-local, no name clashes possible)" is wrong in
  general.  A `private` declaration clashes with an imported public one; I checked that
  `private theorem ph_zero` after `import WeightedL1.Fourier` gives "a non-private declaration
  `WL1.ph_zero` has already been declared".  No current clash exists.  Change the wording, as M11
  does at `M11_Dirichlet.md:38-40`.
* `M10_Arbitrary.md:636-641`: the request to F about clashing `norm_coeff_Qθ` and
  `conjRecip_eq_of_Qθ_eq_zero` and the defect lemmas is resolved (M13 removed them,
  `M13_Equality.md:602-606`).  Mark it done.
* `M12_Rigidity.md:88-91`: the fallback "if M03's form differs" for `opNorm_toeplitz_smul` is no
  longer needed.  The form matches `WeightedL1/Toeplitz/Basic.lean:156`, and the §2.3 assembly
  compiles with it.

### 12. [nit] `WL1.differentiableAt_arctan` shadows `Real.differentiableAt_arctan`

`WeightedL1/Strip.lean:69`.  Inside `namespace WL1` with `open Real`, an unqualified
`differentiableAt_arctan` resolves to the `WL1` version (complex, with `‖z‖ < 1`).  No doc uses the
real one today.  Consider a distinguishing name, for example `differentiableAt_arctan_of_norm_lt`.
This is the only `WL1` name that shadows a Mathlib name under the opened namespaces.

### 13. [minor] `l1Norm_eq_of_eval_eq_rotate` (M13) is a special case of M01's `l1Norm_eq_of_eval_eq`

* **Lean:** `WeightedL1/Equality/Corollary.lean:34` is the case `c = exp(γI)`, `q = dirichlet n`
  of `WeightedL1/Fourier.lean:289`
  (`(h : ∀ z, p.eval z = c * q.eval (exp (↑τ * I) * z)) : l1Norm p = ‖c‖ * l1Norm q`).
* **Doc:** `blueprint/M13_Equality.md:459-463` re-derives it through `Polynomial.funext`,
  `l1Norm_C_mul` and `l1Norm_comp_rotate`.  M01's Requests (`M01_Fourier.md:866-871`) ask other
  modules to use the M01 lemma.
* **Fix:** keep M01's lemma.  The M13 corollary becomes a one-liner (checked):
  ```lean
  (l1Norm_eq_of_eval_eq h).trans (by rw [Complex.norm_exp_ofReal_mul_I, one_mul])
  ```

## Summary list

* Blockers: none.
* Major:
  * 1: M08 §3.15 (`Herglotz/Basic.lean:140`) relies on M06 `analyticAt_tan` (`TanSeries.lean:162`),
    which `Herglotz/Basic.lean` does not import.  Fix: add the import or promote the Mathlib
    fallback.
* Minor: findings 2–11 and 13.  Nit: finding 12.

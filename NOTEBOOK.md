# Formalization notebook

**Source.**  J. Gómez-Serrano, J. Ortega-Cerdà and Z. Tamura, *A weighted `L¹` lower bound for polynomials*,
version of December 7, 2026: `literature/main_2026-12-07.tex` (local snapshot, sha256 `7c6b78cc…`, 1857 lines)
with `literature/references_2026-12-07.bib`.  Statement, equation and page numbers are those of the PDF built
from it (28 pages; numbers read off its `.aux`); line numbers (l.) are TeX lines of the snapshot.

**What this notebook records.**  The paper's AI statement refers to this file for the differences between the
formalization and the text.  Every difference is an entry N-xx of one of these types:
- **P**: a result that the paper cites or states without proof, and that the formalization proves;
- **S**: simplification or strengthening (the paper is right; the Lean statement is more general, or the
  formalization takes a shorter route);
- **D**: formalization divergence (a convention, or a proof by a different route);
- **G**: gap or implicit step in the text; **T**: typo or notational slip.

No statement of the paper is false: no entry has ever been an erratum.

**Editions.**  The formalization and the first edition of this notebook (77 entries; git commit `bb166e0`) were
made from the version of November 30, 2026 (`literature/main_2026-11-30.tex`, sha256 `dd7cf49e…`, 1989 lines).
That edition also listed the gaps (G) and typos (T) of that text.  The version of December 7 reorders and
renumbers the paper (`blueprint/NUMBERING.md`: the old §§4–6 are §2, the old §7 is §3, the old Corollary 1.2 is
Theorem 1.2, the weights lemmas are Lemmas A.1–A.3) and incorporates most of those remarks.  For this second
edition (2026-12-07) every entry was checked again against the December 7 text, first by three independent
agents (each verdict with a verbatim quotation of the new TeX, checked by script), then by the coordinator:
- an entry that still applies is kept in full, with the numbering and the line numbers of the December 7 version
  (47 entries; four of them are new, N-78–N-81);
- an entry that the new text adopts, or whose passage no longer exists, is listed in the table "Remarks on the
  November 30 version, now incorporated or moot" (34 entries: 25 adopted, 9 moot).

Entry numbers are unchanged between the editions.

**Status of the project.**
- *Blueprint.*  Modules M00–M13 (`blueprint/M01_*.md` … `blueprint/M13_*.md`, index `blueprint/README.md`).
- *Review and freeze.*  Seven referee reports reviewed the blueprint and the scaffold (`reviews/rv1`–`rv7`, no
  blockers); the statements were frozen at the git tag `scaffold-reviewed`.  Where a referee confirmed, rejected,
  reclassified or reworded a candidate, the referee's verdict is the one recorded here.
- *Implementation.*  Complete: no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`; `lake
  comparator` accepts the 30 main results (`comparator/`).  No main statement changed after the freeze; the
  renumbering of 2026-12-07 changed only names and docstrings (`scripts/check_statements.py`).
- *Corrected text of the first edition.*  The first edition came with a corrected version of the November 30 text
  (39 TeX changes, one or more per G or T entry).  It is superseded by the version of December 7 and is not part
  of the repository.

**How to read an entry.**
- *Printed*: quotation of the TeX with its line numbers (`…` marks an omission).  Every quotation was checked by
  script against `literature/main_2026-12-07.tex`.
- *Correct* (or *Formalization*): the more general statement, the missing or shorter argument, or the route taken
  in Lean.  *Why*: the justification.
- *Status*: who checked it.  `C-k`: the coordinator's seed list (C-1 … C-12, see below); `Mxx id`: the NOTEBOOK
  candidate `id` of `blueprint/Mxx_*.md` (the M09 and M10 candidates have no ids and are cited by position,
  "M09 §5 item k"); `rvN` (`rvN Fk`): referee report `reviews/rvN_*.md` (finding `Fk`; the reports use the old
  numbering, `reviews/README.md`); "added while compiling": found by the compiler of the first edition, checked
  against the TeX, not by a referee.
- *December 7 version*: what the new text changed at this point, when it matters for the entry.

**Numbering of the entries.**  N-01–N-58 followed the order of the November 30 version; the kept ones are grouped
below by the sections of the December 7 version.  N-59–N-74 are the formalization divergences, N-75–N-77 the
findings of the final quality pass, N-78–N-81 the proofs that the December 7 version omits.  Rejected candidates
are R-01–R-13.  The coordinator's seed list maps as follows: C-1 → N-10 (route N-61), C-2 → N-41, C-3 → N-65,
C-4 → N-57, C-5 → N-58, C-6 → N-17, C-7 → N-11, C-8 → N-32, C-9 → N-51, C-10 → N-52, C-11 → N-35, C-12 → N-40.

---

## Differences at a glance

- **Theorems 1.2 and 1.3 are formalized as printed** (`corollary3_2`, `theorem1_2_eq_iff`, `theorem1_2_unique`;
  `theorem1_3`, `theorem1_3_weighted`, `theorem1_3_eq`), up to the conventions of N-59 and N-60.
- **Proved in the formalization, cited or stated without proof in the paper (P):** the Carathéodory–Fejér
  theorem, Theorem 2.2 (N-10; by the Schur algorithm, N-61); the conformal equivalence `Φ(w) = tan(πw/4)`
  between the strip and the disc (N-78); Lemma A.1, "trivial" (N-79); Lemma B.3, "a direct computation" (N-80);
  Lemma B.4, "immediate" (N-81).
- **Lean statements more general than the printed ones (S):** Theorem 1.3, equality for `p = R` (N-01);
  Lemmas A.1–A.3 (N-02, N-03, N-04); Propositions 2.3 and 2.4 (N-11); Lemmas 2.5 and 2.6 (N-12); Lemma 3.4, for
  `0 ≤ x < π/2` instead of `x < π/4` (N-32).  Corollary 2.7 is no longer in this list: the December 7 version
  states it with `0 ≤ σ̂(0) ≤ 1` (N-17).
- **Hypotheses that are not needed, kept in the Lean statements as in the paper (S):** "nonzero" in
  Proposition 2.8 (N-23); `j ≤ n` in Lemma 3.1 (N-28); real coefficients in Lemma A.1 (2) (N-75); `m ≥ 1` in
  Lemma 3.5 (N-76); the degree bound in Proposition 2.8 and Lemmas 3.5, 3.7 (N-77).
- **Shorter arguments used in the formalization (S):** N-09, N-14, N-19, N-20, N-22, N-24, N-31, N-38, N-40, N-41,
  N-42, N-52, N-53.
- **Different proof routes (D):** `H_*` is the Herglotz integral, not a power series (N-63); jets replace the
  composition of power series (N-64); Lemma 2.6 expands `tan` at the constant terms `πμ/4`, `πσ̂(0)/4` (N-65);
  Fourier coefficients of `H(re^{it})` by Cauchy's formula (N-66); Lemma 3.4 by induction after a rotation
  (N-67); Lemmas 3.5 and 3.7 (N-68, N-70, N-71); Lemma 3.6 without the permutation (N-69); Lemma 3.1 with a
  division-free identity for `D_n` (N-72); Lemma B.4 for periodic functions on `ℝ` (N-73); Theorem 1.2 (N-74).
- **Conventions (D):** N-59, N-60, N-62.
- **Remaining remark on the text:** one implicit step, `(2π)⁻¹ ∫ P_r = 1` in Lemma 2.5 (N-13, minor).
- **Not formalized:** Conjecture 1.1, the inequality (1.2), Remark 1.4 and the historical remarks (statements of
  the literature).
- **History.**  Of the 58 remarks of the first edition on the text of November 30 (N-01–N-58), the version of
  December 7 adopts 25 and makes 9 moot; the gaps of the first edition (the positivity `α_k > 0` in Lemmas 3.5
  and 3.7, the unchecked `T ≠ 0`, the signs of the Taylor coefficients of `tan` in Lemma 3.4, the missing
  bibliography entries, …) are all closed.

---

## §1. Introduction

Not formalized: Conjecture 1.1 and the inequality (1.2) (statements of the literature), Remark 1.4 (Hardy's
inequality and `‖D_n‖_{L¹} = (4/π²) log n + O(1)`, quoted from the literature) and the historical remarks
(`blueprint/README.md` §1).

### N-01 (S) — Theorem 1.3: "Equality holds when `p = R`" needs only `b_j ≥ 0`
- **Printed** (l. 153): "`Equality holds when $p=R$.`"
- **Correct:** for every `R = ∑ b_j z^j` with `b_j ≥ 0` (palindromy and `β_j(R) ≥ 0` are not needed):
  `∑ β_j(R)|b_j| = ∑ b_j β_j(R) = ‖R‖_{L¹}` by Lemma A.2, which holds for every polynomial (N-03).
- **Why:** `|b_j| = b_j`.
- **Status:** M10 §5 item 6 (`theorem1_3_eq`); rv4.

---

## §2.1. Construction of a bounded test function

### N-09 (S) — the identities `β_j(R) = σ̂_*(m − j)` and `β_j(R) = σ̂_n(n − 2j)` hold for every `j`
- **Printed** (l. 293): "`Setting $j = m-k$ and by symmetry of the weights (Lemma \ref{lem:weight_properties}), and by assumption $\beta_j(R) \ge 0$,`"; (l. 694): "`\beta_{n-j}(R) =\beta_j(R)= \widehat{\sigma}_n(2j-n), \qquad 0\le j\le n.`"
- **Correct:** both are identities of integrands and hold for every `j ≥ 0`; the ranges `0 ≤ k ≤ m`, `0 ≤ j ≤ n`
  only enter through the symmetry `β_{n−j} = β_j`.
- **Status:** M09 §5 item 7; rv4.

### N-10 (P) — Theorem 2.2 (Carathéodory–Fejér) is cited, not proved
- **Printed** (l. 327): "`The classical Carathéodory--Fejér interpolation criterion is the following \cite{sarason1967, AglerMcCarthy2002}.`"
- **Formalization:** the theorem is classical (Carathéodory–Fejér, Schur) and the paper uses both directions: "⇒"
  in Proposition 2.3 (l. 355–358), Lemma 3.3 (l. 997), Lemmas 3.5 (l. 1193) and 3.7 (l. 1411); "⇐" in
  Proposition 2.3 (l. 377) and in Lemma 3.3 after scaling by `ρ` (l. 1007).  The formalization proves it, by the
  Schur algorithm (`theorem2_2`; N-61), so the main results do not depend on any unformalized statement.
- **Status:** C-1; M07 CF-1; rv2.
- **December 7 version:** the two cited references (`sarason1967`, `AglerMcCarthy2002`), missing from the
  bibliography of the November 30 version, are now there (N-57).  In the first edition this entry had type G.

### N-11 (S) — redundant sign hypotheses in Propositions 2.3 and 2.4
- **Printed** (l. 345): "`where $\phi_j \ge 0$ for $0 \le j \le d$`"; (l. 391): "`0 \le \widehat{\sigma}(0) <1, \quad \widehat{\sigma}(k) \ge 0`"
- **Correct:** in Proposition 2.3, `φ_j ≥ 0` follows from `|c_j| ≤ φ_j`.  In Proposition 2.4, `0 ≤ σ̂(0)` and
  `σ̂(k) ≥ 0` follow from `|μ| ≤ σ̂(0)` and `|q_k| ≤ σ̂(k)`; only `σ̂(0) < 1` is needed.  (Corollary 2.7 does need
  `σ̂(0) ≥ 0` and `σ̂(k) ≥ 0`; it lists them among its own hypotheses.)
- **Status:** C-7; M07 CF-3 (merges M03 43-1); M08 N08-11; rv2; rv5.  The pinned `proposition2_3`
  (`(‖c k‖ : ℂ) ≤ taylorCoeff G k`) and `proposition2_4` omit them.

### N-12 (S) — minimal hypotheses of Lemmas 2.5 and 2.6
- **Printed** (l. 402): "`Let $\sigma, \mu, q_1, \ldots, q_d$ satisfy the hypotheses of Proposition \ref{prop:real_strip}.`"
- **Correct:** Lemma 2.5 (2) uses only `‖σ‖_∞ ≤ 1` and `0 ≤ σ̂(0) < 1`; (1) and (4) use only `‖σ‖_∞ ≤ 1`
  (always `|Re H_*| ≤ 1`, and `|Re w| ≤ 1` gives `|tan(πw/4)| ≤ 1`, so `G ∈ 𝒮`); (3) only `|μ| < 2`.  Lemma 2.6
  does not need `σ̂(0) < 1`: `σ̂(0) ≤ ‖σ‖_∞ ≤ 1` already gives `πσ̂(0)/4 ≤ π/4 < π/2`.
- **Status:** M08 N08-4 (`lemma2_5`, `lemma2_6`); rv5; quality pass Q3 (`schurClass_tan_herglotz` without
  `0 ≤ σ̂(0) < 1`, via `abs_re_herglotz_le_one`).

### N-13 (G, minor) — Lemma 2.5 (2): the mean of the Poisson kernel
- **Printed** (l. 447): "`\abs{\Re H_*(re^{i\theta}) }\le \frac{1}{2\pi} \int_0^{2\pi} P_r(\theta -t)|\sigma(t)| \, dt \le \frac{1}{2\pi} \int_0^{2\pi} P_r(\theta -t )\, dt = 1.`"
- **Correct:** `(2π)⁻¹ ∫₀^{2π} P_r(t) dt = 1` is the term `k = 0` of the series `P_r(t) = ∑_k r^{|k|} e^{ikt}`, integrated
  term by term (uniform convergence, as two lines above).  It is not said.
- **Status:** M08 N08-2; rv5 (very minor).  In the formalization `Re H_* = (2π)⁻¹ ∫ σ Re K(·, z)` is immediate from
  the integral definition of `H_*` (N-63), and the mean `1` of the Poisson kernel is Mathlib's Poisson formula for
  `f ≡ 1`.
- **December 7 version:** the other half of this entry of the first edition, the interchange of sum and integral
  in the Poisson representation, is now justified by uniform convergence (l. 439).

### N-14 (S) — Lemma 2.5 (2): strictness without the a.e. argument
- **Printed** (l. 450): "`Since $P_r(\theta -t) > 0$, this would imply $\sigma(t) = 1$ almost everywhere`"
- **Correct:** the paper's argument is correct.  The formalization uses the quantitative bound
  `Re K ≥ (1 − |z|)/(1 + |z|)` of the Poisson kernel (Mathlib `le_re_herglotzRieszKernel`):
  `1 ∓ Re H_*(z) ≥ (1 − |z|)/(1 + |z|) · (1 ∓ σ̂(0)) > 0`.
- **Status:** M08 N08-3 (`le_one_sub_re_herglotz`, `le_one_add_re_herglotz`); rv5.

### N-78 (P) — the conformal equivalence `Φ(w) = tan(πw/4)` between the strip and the disc is used without proof
- **Printed** (l. 382): "`We will use the fact that $A =\{w \in \C: \abs{\Re w}<1 \}$ is conformally equivalent to $\D$ under the map $\Phi: A \to \D$ defined by`"; (l. 1020): "`The inverse map $(4/\pi)\arctan$ maps $\D$ conformally onto the strip $\{w\in\C: \abs{\Re w} <1\}$.`"
- **Formalization:** `strip_conformal` (M05, `WeightedL1/Strip.lean`): `Φ` is analytic on `A`, maps `A` bijectively
  onto `𝔻`, and its inverse `(4/π) arctan` (principal branch) is analytic on `𝔻`.  Ingredients:
  `|cos w|² − |sin w|² = cos(2 Re w)`, hence `|tan w| < 1` for `|Re w| < π/4`;
  `Re arctan z = ½ arg((1 + iz)/(1 − iz))` and `Re((1 + iz)/(1 − iz)) > 0` for `|z| < 1`, hence
  `|Re arctan z| < π/4`; the differentiability of `arctan` on the disc (Mathlib defines `Complex.arctan` and proves
  `tan (arctan z) = z` and `arctan (tan w) = w` for `|Re w| < π/2`, but not its analyticity).  The fact is used in
  Lemma 2.5 (3), (4) (l. 452–454), in Proposition 2.4 (l. 527, 533) and in Lemma 3.3 (l. 1020).
- **Status:** this was Lemma B.1 of the November 30 version, with a proof; the remarks of the first edition on that
  proof (N-47–N-50) are moot.  `strip_conformal` is one of the 30 main statements (`comparator/`).

### N-19 (S, optional) — (2.17) does not use the realness of `σ̂(k)`
- **Printed** (l. 603): "`2\sum_{k=1}^d \operatorname{Re}(\xi_k \overline{q_k})r^k = \widehat{\sigma}(0)|\xi_0| + 2\sum_{k=1}^d \widehat{\sigma}(k) |\xi_k|r^k`"
- **Correct:** `Re(ξ_k conj(a ph ξ_k)) = Re(a) |ξ_k|` for every complex `a`, so this step needs no realness of
  `σ̂(k)`.
- **Status:** M08 N08-13 (`phaseChoice_re_mul_conj`); rv5 F2.

---

## §2.2. Conjugate reciprocal polynomials

### N-20 (S) — no separate cases `m = 0` / `n = 0`
- **Printed** (l. 197): "`of degree at most $n = 2m$, where $m \ge 1$`"; (l. 634): "`The case $n=0$ is immediate, so assume $n\ge 1$.`"
- **Correct:** the even-case argument works verbatim for `m = 0`: `T = a_0` is real and Corollary 2.7 with `d = 0`
  reads `σ̂_*(0)|a_0| ≤ |a_0|`.
- **Status:** M09 §5 item 1 (`proposition2_8_even` for all `m`); rv4.

### N-22 (S) — `σ̂_n(k) = 0` for even `k` from the shift formula
- **Printed** (l. 700): "`We claim $\widehat{\sigma}_n(k) = 0$ when $k$ is even.`"
- **Correct:** the paper's computation (l. 701–706) is correct, and valid for every `k ∈ ℤ` (rv6).  A one-line
  alternative: `\widehat{σ(·+π)}(k) = e^{ikπ} σ̂(k)` and `σ_n(· + π) = −σ_n` give `(1 + (−1)^k) σ̂_n(k) = 0`; this
  needs only `n` odd (no hypothesis on `R`).
- **Status:** M09 §5 item 6 (`fourierCoeffR_sigmaOdd_of_even`); rv4; rv6.

### N-23 (S) — Proposition 2.8: "nonzero" is not needed
- **Printed** (l. 624): "`be a nonzero  polynomial satisfying $\beta_j(R)\ge 0$ for $0\le j\le n$.`"
- **Correct:** with `ph 0 = 0`, `R = 0` has all weights `0` and the claim is trivial; and "degree at most `n`" for
  `p` is part of the definition of `p*` in §1, l. 186–191 (it follows from `p* = p`).
- **Status:** M09 §5 item 8; rv4.

---

## §2.3. Arbitrary complex polynomials

### N-24 (S) — Lemma 2.9 from the equality case of Lemma B.3
- **Printed** (l. 748): "`so multiplying $Q_\theta(e^{it})$ by $e^{-int/2}$,`"
- **Correct:** with `a = p(e^{it})` and `b = e^{−int} p(e^{it})` (so `|a| = |b|`), `|Q_θ(e^{it})| = |a + e^{iθ} b̄|/2`, and
  the equality case of Lemma B.3 gives `(2π)⁻¹ ∫ |Q_θ(e^{it})| dθ = (1/2)(2/π)(2|p(e^{it})|)`.  This avoids the
  half-integer power `e^{−int/2}` and the argument `α`.
- **Status:** M10 §5 item 1 (`integral_norm_eval_Qθ_circle`); rv4.
- **December 7 version:** the proof of Lemma B.3, including its equality case, is omitted in the text (N-80).

---

## §3. The Dirichlet kernel

### N-28 (S, optional) — Lemma 3.1 holds for every `j ∈ ℕ`
- **Printed** (l. 896): "`Let $D_n(z)=\sum_{j=0}^n z^j$. Then, for $0\le j\le n$,`"
- **Correct:** the closed formula holds for every `j ≥ 0`: `e^{ix} ≠ −1` and `cos(x/2) ≠ 0` also hold for `j > n`,
  because `2j − n` and `(n + 1)(2k + 1)` have different parities.  Not needed.
- **Status:** M11 N11-3; rv6 (confirmed numerically and by the parity argument; low value).

### N-31 (S) — Corollary 2.7 and Lemma 3.3 share one estimate
- **Printed** (l. 1035): "`Repeating the Fourier orthogonality argument in the proof of Corollary \ref{cor:real_strip}, by \eqref{eq:T_Ur_integral},`"
- **Correct:** the two "pair with `U_r`, let `r ↑ 1`" arguments (l. 583–608 and l. 1031–1046) are one statement: if
  `H` is analytic on `𝔻` with `|Re H| ≤ M` and has the Taylor coefficients `μ, 2q_1, …, 2q_d`, then
  `σ̂(0)|ξ₀| + 2∑ σ̂(k)|ξ_k| ≤ M ‖T‖_{L¹}` (`M = 1`, resp. `M = M_ρ`).
- **Status:** M08 N08-12; M12 N12-4 (`weighted_sum_le_of_abs_re_le`); rv5.

### N-32 (S) — Lemma 3.4 holds for `0 ≤ x < π/2`
- **Printed** (l. 1060): "`Let $N\ge1$ and $0\le x<\pi/4$.`"
- **Correct:** `0 ≤ x < π/2` suffices: the proof only uses `c_r ≥ 0`, `c_1 > 0`, and `c_r > 0` for `x > 0` (N-33).
- **Status:** C-8; M06 N06-3 (the pinned `lemma3_4` has `x < π/2`); rv3.

### N-38 (S) — Lemma 3.6: the lower bound does not use `c_{2j} = 0`
- **Printed** (l. 1329): "`For the reverse direction, since \eqref{eq:Mv} holds for any $x,y \in \C^{m+1}$, taking $y= 0$ yields`"
- **Correct:** `‖T_n(c)‖ ≥ ‖B‖ = ‖T_m(c_1, c_3, …, c_n)‖` holds for every `c`: `B` is the submatrix of `T_n(c)` with
  odd rows and even columns.  Only the upper bound uses the hypothesis.
- **Status:** M03 76-1 (`opNorm_toeplitz_odd_le`, no hypothesis); rv2.

### N-40 (S) — only the sign changes in `(0, π)` are needed
- **Printed** (l. 1458): "`Therefore, $\sigma_n(t)$ changes sign at the $2n$ distinct points`"
- **Correct:** the `n` sign changes `πj/(n + 1)`, `1 ≤ j ≤ n`, in `(0, π)` already give the `n` distinct zeros
  `e^{2i(πj/(n+1) − τ)}` of `p`; the other `n` give the same points again (l. 1467).
- **Status:** C-12; M13 N13-7; rv6.

### N-41 (S) — Theorem 1.2: (3.28) also follows from (3.25)
- **Printed** (l. 1511): "`By the equality condition in Lemma \ref{lem:average_modulus},`"
- **Correct:** (3.28) `|a_j| = |a_{n−j}|` is used at l. 1546 ("By (3.28), `a_{n−j} ≠ 0` and `|−a_j/conj a_{n−j}| = 1`"),
  but there it also follows from (3.25) `|a_j| = 1`, so the equality case of Lemma B.3 is not needed.  The vanishing
  of `E` follows from the chain (3.27) alone.
- **Status:** C-2; M13 N13-8 (wording corrected by rv6); rv6.
- **December 7 version:** the proof of Lemma B.3 is omitted ("A direct computation shows", l. 1801; N-80), so its
  equality case, used here, is no longer proved in the text; (3.25) gives (3.28) without it.

### N-42 (S) — Theorem 1.2: take `j = 0`
- **Printed** (l. 1546): "`Choose $j$ with $a_j\ne 0$.`"
- **Correct:** every `a_j` is unimodular, so `j = 0` will do; the contradiction at l. 1561 then reads
  `0 = Q_{θ₀}(0) = c D_n(0) = c ≠ 0` (no coefficient comparison).
- **Status:** M13 N13-9; rv6.

---

## Appendix A. Proof of weight properties

### N-02 (S) — Lemma A.1 holds under weaker hypotheses
- **Printed** (l. 1614): "`For $0 \le j \le n$, the weights $\beta_j(R)$ satisfy`"
- **Correct:** (1) `β_j(R) ∈ ℝ` holds for every `j ≥ 0` and every `R` with real coefficients; (3)
  `|β_j(R)| ≤ 1` holds for every polynomial `R` (complex coefficients, even `R = 0` with `ph 0 = 0`) and every
  `j`; (2) `β_j = β_{n−j}` needs only real coefficients, `deg R ≤ n` and `b_j = b_{n−j}` (neither `b_j ≥ 0` nor
  `R ≠ 0`).
- **Why:** the proofs (N-79) use nothing else.
- **Status:** M02-2 (`lemmaA_1_im`, `lemmaA_1_norm_le`, `lemmaA_1_symm` have these hypotheses); rv1.
- **December 7 version:** the proof of Lemma A.1 is omitted ("trivial", l. 1611); see N-79.

### N-03 (S) — Lemma A.2 holds for every polynomial; the interchange of sum and integral
- **Printed** (l. 1626): "`\norm{R}_{L^1} = \sum_{j=0}^n b_j \beta_j(R).`"
- **Correct:** it holds for every polynomial `R` of degree `≤ n` with complex coefficients; more generally,
  `∑_{j≤n} a_j β_j(R) = (2π)⁻¹ ∫ p(e^{it}) conj(R/|R|)(e^{it}) dt` for every `p = ∑_{j≤n} a_j z^j`
  (`sum_coeff_mul_beta`).  The proof (l. 1633–1637) interchanges a finite sum with the integral, which needs the
  integrability of `e^{ijt} conj(R)/|R|` (measurable and bounded by `1`): routine, not mentioned.
- **Status:** M02-3; rv1.

### N-04 (S) — Lemma A.3 holds for complex `R`; only the right derivative is used
- **Printed** (l. 1676): "`= \Re\beta_j(R) = \beta_j(R),`"
- **Correct:** for every nonzero `R` with complex coefficients and every `j ≥ 0`,
  `d/dε ‖R + εz^j‖_{L¹}|_{ε=0} = Re β_j(R)`; the reality of `β_j(R)` (Lemma A.1) is only used to drop `Re`.  In
  Theorem 1.3, (2) ⇒ (1) (l. 862–870) only uses the right derivative at `0`; that the one-sided limit exists
  comes from Lemma A.3, which is cited one line after the limit is written (harmless).
- **Status:** M02-4; rv1; rv4.

### N-79 (P) — Lemma A.1: the proof is omitted
- **Printed** (l. 1611): "`The proof of Lemma \ref{lem:weight_properties} is trivial and will be omitted.`"
- **Formalization:** `lemmaA_1_im`, `lemmaA_1_symm`, `lemmaA_1_norm_le` (M02, `WeightedL1/Weights.lean`).
  (1) `conj β_j(R) = β_j(R)` by the substitution `t ↦ 2π − t`, since `R(e^{−it}) = conj R(e^{it})` for real
  coefficients; (2) `e^{int} conj R(e^{it}) = R(e^{it})` for a palindromic `R` with real coefficients, so the
  integrand of `β_{n−j}` is the conjugate of that of `β_j`, and (1) applies; (3) the integrand has modulus `≤ 1`.
  The hypotheses actually needed are in N-02 and N-75.
- **Status:** the November 30 version gave the proof (its l. 1626–1655; rv1 checked it line by line).

---

## Appendix B. Auxiliary lemmas

### N-52 (S) — Lemma B.2: "By the spectral theorem"
- **Printed** (l. 1772): "`By the spectral theorem,`"
- **Correct:** valid but terse: writing `y` in an orthonormal eigenbasis of `A*A`, `∑ λ_i |y_i|² = ‖Ay‖² =
  λ_max ∑ |y_i|²` forces `y` into the top eigenspace, i.e. `A*Ay = ‖A‖² y`.  The formalization uses the shorter
  `‖A*Ay − ‖A‖²y‖² = ‖A*Ay‖² − 2‖A‖²‖Ay‖² + ‖A‖⁴‖y‖² ≤ ‖A‖²(‖A‖²‖y‖² − ‖Ay‖²) = 0` (only `‖A*‖ = ‖A‖`).  The
  norm-attaining unit vector of l. 1754 exists by compactness.
- **Status:** C-10 (proposed as G; S per rv2); M03 B3-1 (`adjoint_apply_apply_eq_of_norm_apply_eq`,
  `exists_sum_norm_sq_eq_one_and_eq_opNorm`); rv2.

### N-53 (S, optional) — Lemma B.2: positivity of `y` without the entries of `A*A`
- **Printed** (l. 1780): "`(A^*A)_{ij} =\sum_{k=0}^d \overline{A_{ki}}A_{kj} \ge A_{di}A_{dj}>0,`"
- **Correct:** equivalently, `(Ay)_d = ∑_j A_{dj} y_j > 0` and `(A*Ay)_i ≥ A_{di}(Ay)_d > 0`.
- **Status:** M03 B3-3; rv2 (optional).

### N-80 (P) — Lemma B.3: the proof is "a direct computation"
- **Printed** (l. 1801): "`A direct computation shows:`"
- **Formalization:** `lemmaB_3` (M10, `WeightedL1/Arbitrary.lean`), inequality and equality case.  With
  `c = conj b` and `φ = (θ + arg(conj a · c))/2`,
  `|a + e^{iθ}c|² = (|a| + |c|)² cos² φ + (|a| − |c|)² sin² φ` (`norm_add_exp_mul_sq`), hence
  `|a + e^{iθ}c| ≥ (|a| + |c|)|cos φ|`, with equality for every `θ` when `|a| = |c|`; integrating,
  `(2π)⁻¹ ∫₀^{2π} |cos φ| dθ = 2/π`.  When `|a| ≠ |c|` the pointwise inequality is strict wherever `sin φ ≠ 0`, and
  both sides are continuous in `θ`, so the integrated inequality is strict (`integral_norm_add_exp_mul_gt`).
- **Why it matters:** the inequality is used in Proposition 2.10 (l. 796); the equality case is used in the proof
  of Theorem 1.2 (l. 1511; avoidable, N-41) and gives a shorter proof of Lemma 2.9 (N-24).
- **Status:** the November 30 version gave the computation (its l. 1894–1914); the remarks of the first edition on
  it (N-54, N-55) are moot.

### N-81 (P) — Lemma B.4: the proof is "immediate"
- **Printed** (l. 1833): "`That is immediate.`"
- **Formalization:** `lemmaB_4` (M12, `WeightedL1/Rigidity.lean`).  First part: `|T| − Tg ≥ 0` pointwise (as
  `|g| ≤ 1`) and its integral is `0`, so `Tg = |T|` a.e. (`ae_restrict_mul_eq_abs_of_integral_eq`).  Second part:
  if `g = 1` a.e. on `(t₀ − δ, t₀)` and `g = −1` a.e. on `(t₀, t₀ + δ)`, then `T = |T| ≥ 0` a.e. on the first
  interval and `T = −|T| ≤ 0` a.e. on the second; two continuous functions that agree a.e. on an open interval
  agree on its closure, so `T(t₀) ≥ 0` and `T(t₀) ≤ 0` (`eq_zero_of_ae_mul_eq_abs`).  This passage from "almost
  everywhere" to the point `t₀` is the only step that uses the continuity of `T`.  The lemma is used in
  Lemmas 3.5 and 3.7 (l. 1245, 1466).
- **Status:** the November 30 version gave the proof (its l. 1938–1966); the remark of the first edition on it
  (N-56) is moot.  The Lean statement is for `2π`-periodic functions on `ℝ` (N-73).

---

## Formalization divergences

### N-59 (D) — conventions of the formalization
- **Printed** (l. 389): "`Let $\sigma \in L^{\infty}(\T)$ be real-valued, satisfy $\norm{\sigma}_{L^\infty} \le 1$`"; (l. 186): "`Given a polynomial $p(z) = \sum_{j=0}^n a_j z^j$, write`"
- **Formalization** (`blueprint/README.md` §2): real functions on the circle are `σ : ℝ → ℝ`, measurable, with
  `|σ t| ≤ 1` everywhere, and circle integrals are interval integrals over `[0, 2π]` normalized by `(2π)⁻¹`
  (`2π`-periodicity is assumed only where shifts are used); polynomials are `p : ℂ[X]` with an explicit bound
  `p.natDegree ≤ n`, and `p*` is the total function `conjRecip n p`; the weights `beta R j` are complex-valued as in
  (1.5) (Lemma A.1 proves them real) and "`β_j(R) ≥ 0`" is `0 ≤ beta R j` in `ComplexOrder`; Taylor coefficients
  are `iteratedDeriv k F 0 / k!`.
- **Status:** README §2; M01-5 (rejected as G, "at most D", rv1).

### N-60 (D) — `ph 0 = 0` everywhere; identities hold everywhere, not only a.e.
- **Printed** (l. 214): "`Define the \emph{phase} of a complex number $z$ as $\ph(z) = z/|z|$ for $z \ne 0$ and $\ph(0) = 0$.`"; (l. 131): "`\beta_j(R) = \frac{1}{2\pi} \int_0^{2\pi} e^{ijt} \frac{\overline{R(e^{it})}}{|R(e^{it})|} \, dt.`"
- **Formalization:** `R/|R|` in (1.5) is `ph ∘ R`.  The identities `z · conj(ph z) = |z|` and `|z| ph z = z` hold for all
  `z`, so integrands such as `R conj(R)/|R|` (l. 1636) equal `|R|` everywhere.  `R(e^{it})/|R(e^{it})| = e^{imt}σ_*(t)`
  (l. 287) and `s_n(e^{it}) = e^{int/2} sgn(sin(Nt/2))` on `(0, 2π)` ((3.2), l. 921) hold everywhere, since
  `ph 0 = 0 = sgn 0`; no a.e. reasoning is needed in M09.  The paper itself uses `ph(0) = 0` consistently at l. 567 and
  976 (`μ = 0` when `ξ₀ = 0`; rv5).
- **Status:** M01-4; M09 §2 and §5 item 4; M11 N11-4 (`ph_dirichlet_eval_circle`); rv1; rv4; rv5; rv6.

### N-61 (D) — Theorem 2.2 proved by the Schur algorithm
- **Printed** (l. 335): "`if and only if $\norm{T_d(c)} \le 1$, where $\norm{\cdot}$ is the operator norm in $\ell^2$.`"
- **Formalization:** induction on `d`, both directions together (M07, `theorem2_2`).  Ingredients: `toeplitz d` is a
  ring homomorphism from power series (`T_d(fg) = T_d(f)T_d(g)`); for `‖X‖ ≤ 1` and `|a| < 1` the Möbius transform
  `(X + a)(1 + āX)⁻¹` is a contraction, by `‖(1 + āX)u‖² − ‖(X + a)u‖² = (1 − |a|²)(‖u‖² − ‖Xu‖²)`;
  `‖T_{d+1}(0, c'_0, …, c'_d)‖ = ‖T_d(c')‖`; Schwarz's lemma and the maximum modulus principle.  If `|c_0| = 1` both
  sides force `c_k = 0` for `k ≥ 1`; if `|c_0| < 1`, `F ↦ (F − c_0)/(z(1 − c̄_0F))` and `G ↦ (zG + c_0)/(1 + c̄_0 zG)`
  move between levels `d + 1` and `d`.
- **Status:** C-1; M07 CF-1 and §0; README §4; rv2.

### N-62 (D) — the Schur class constrains `F` only on the disc
- **Printed** (l. 312): "`\mathcal{S} = \{F:\D \to \C \text{ analytic} : |F(z)| \le 1 \text{ for } z \in \D  \}.`"
- **Formalization:** `SchurClass F` for `F : ℂ → ℂ` constrains `F` only on `ball 0 1`; Taylor coefficients only
  depend on the germ at `0` (`taylorCoeff_congr`).
- **Status:** M07 CF-2; rv2.

### N-63 (D) — `H_*` is the Herglotz integral
- **Printed** (l. 405–406): "`H_*(z) &= \widehat{\sigma}(0)`" … "`+ 2\sum_{k\ge 1}\widehat{\sigma}(k)z^k,`"; (l. 433): "`the series defining $H_*$ converges absolutely for $z \in \D$`"
- **Formalization:** `H_*(z) := (2π)⁻¹ ∫ σ(t) (e^{it} + z)/(e^{it} − z) dt` (`herglotz`).  It agrees with the series by
  the finite geometric expansion of the kernel, with remainder `≤ 2|z|^{d+1}/(1 − |z|)` (`herglotz_eq_add_remainder`,
  `norm_herglotz_sub_le`); analyticity by differentiation under the integral sign (`differentiableOn_herglotz`);
  `Re H_*` is the Poisson integral of `σ` by definition (N-13, N-14).  No infinite series is manipulated.
- **Status:** M08 N08-1; rv5.

### N-64 (D) — jets instead of the composition of power series
- **Printed** (l. 1208): "`truncating $H_*$ at degree $m$ does not change the first $m+1$ Taylor coefficients of $\Phi(H_*)$`"
- **Formalization:** "agrees to order `d`" is the big-O statement
  `HasJet F d c :⇔ F(z) − ∑_{k≤d} c_k z^k = O(z^{d+1})` at `0` (M04).  The jet of `ψ ∘ F` of order `d` is the finite sum
  `∑_{r≤d} ψ^{(r)}(F(0))/r! · (f − F(0))^r` (`HasJet.comp`), from Taylor's formula for `ψ` at `F(0)` with remainder.
  Lemma B.1 (N-51) and its uses (l. 529–538, 1025–1027, 1208–1212, 1430–1435) follow from this jet calculus; no power
  series is ever composed.
- **Status:** M04 N04-2; rv3.

### N-65 (D) — Lemma 2.6: `tan` expanded at the constant terms
- **Printed** (l. 470): "`Recall the Taylor expansion of $\tan$ near 0,`"; (l. 487): "`Therefore, by Cauchy's integral formula, we can compute the Taylor coefficients $\alpha_k$ and $\eta_k$ term by term.`"
- **Correct:** the paper's argument is complete: uniform convergence on `|z| ≤ r_0` is proved (l. 478–487), and
  termwise extraction of Taylor coefficients is Weierstrass's theorem.
- **Formalization:** `tan` is expanded at the real points `πμ/4` and `πσ̂(0)/4`.  For `k ≤ d` the coefficient is then the
  finite sum `∑_{r≤k} t_r(x) [z^k](f − x)^r`, and the domination uses `|t_r(πμ/4)| ≤ t_r(πσ̂(0)/4)`
  (`t_r(x) = S_r(tan x)/r!` with `S_r` of nonnegative integer coefficients (`tanPoly r`), and `|tan(πμ/4)| ≤ tan(πσ̂(0)/4)` since
  `|μ| ≤ σ̂(0) ≤ 1`).
- **Status:** C-3 (proposed as G; S/D per rv3 and rv5); M06 N06-1 (`abs_tanCoeff_le`); M08 N08-5
  (`exists_hasJet_tan_majorant`); rv3; rv5.

### N-66 (D) — Corollary 2.7 and Lemma 3.3: Fourier coefficients of `H(re^{it})` by Cauchy's formula
- **Printed** (l. 578): "`Expanding the definitions using \eqref{eq:cor_real_strip_H},`"
- **Formalization:** the orthogonality `(2π)⁻¹ ∫ T σ = ξ₀ Re σ̂(0) + 2 ∑_{k≤d} Re(ξ_k conj σ̂(k))` is proved once for
  every integrable real `σ` (`integral_realTrig_mul`; it also covers the sketch of §1, l. 220–226, and (3.17), (3.24)).
  The Fourier coefficients of `t ↦ H(re^{it})` come from Cauchy's integral formula and Cauchy's theorem
  (`circleCoeff_eq_taylorCoeff`, `circleCoeff_neg_eq_zero`); the pairing is computed on `T · H` before taking real
  parts (`integral_realTrig_mul_circle`).  The tail series `∑_{k≥d+1} δ_k r^k e^{ikt}` of l. 601 (N-18) never appears.
- **Status:** M01-1 (route); M08 N08-9; rv1; rv5.

### N-67 (D) — Lemma 3.4 by induction after a rotation
- **Printed** (l. 1131): "`all nonzero terms contributing to $\eta_k$ must have the same argument`"
- **Correct:** the paper's argument (compositions `j_1 + … + j_r = k`, equality in the triangle inequality) is correct:
  `c_1 u_k` and `c_k u_1^k` are both nonzero when `v_k > 0` (rv3).
- **Formalization:** rotate so that `u_1 = v_1 > 0` (`PowerSeries.rescale`), then induct on `k`: `η_k = c_1u_k + ρ_k`,
  where `ρ_k` depends only on `u_1, …, u_{k−1}` (hence equals its value at `v`, `ρ_k ≥ c_k v_1^k`), and
  `|c_1 u_k + ρ_k| = c_1 v_k + ρ_k` with `ρ_k > 0` forces `u_k = v_k`.
- **Status:** M06 N06-4 (`phase_rigidity_aux`, `phase_rigidity_series`); rv3.
- **December 7 version:** the signs of the Taylor coefficients `c_r` of `tan` at `x` are now proved in the text, by
  the recursion `(r+1)c_{r+1} = ∑_{j≤r} c_j c_{r−j}` from `tan′ = 1 + tan²` (l. 1092–1100; N-33).  The formalization
  gets them from the derivative polynomials `tanPoly r ∈ ℕ[X]` (`tan^{(r)} = tanPoly r ∘ tan`, `tanPoly (r+1) =
  (tanPoly r)′ · (1 + X²)`).

### N-68 (D) — Lemma 3.5: the WLOG `a_m > 0` via an auxiliary lemma
- **Printed** (l. 1202): "`By replacing $p$ by $-p$ if necessary`"
- **Correct:** the paper's WLOG is valid as written: for `−p`, `μ` and all `q_k` change sign, so `b ↦ −b` (`tan` is
  odd) and `|η_k|` is unchanged.
- **Formalization:** proves `lemma3_5_of_pos` (with `a_m > 0`) and applies it to `p` or `−p`.
- **Status:** M13 N13-5 (reworded per rv6); rv6.

### N-69 (D) — Lemma 3.6 without the permutation
- **Printed** (l. 1271): "`Reorder the rows and columns of $T_n(c)$ so that all the even indices precede the odd indices`"
- **Formalization:** no row/column permutation and no block matrix `M`; it works with `ℕ`-indexed vectors (`tconv`)
  and splits the sums by parity (`sum_range_two_mul`, `tconv_two_mul_add_one`, `tconv_two_mul_add_two`).
- **Status:** M03 76-2; rv2.

### N-70 (D) — Lemma 3.7: oddness of `H_*`, `G` and `b`
- **Printed** (l. 1391): "`Therefore $H_*$ is odd, and since $\Phi$ is odd, $G=\Phi(H_*)$ is also odd, and it follows that $\alpha_{2j}=0$ for $j\ge 0$.`"
- **Correct:** justified in the paper: l. 1391 recalls that `σ̂_n(k) = 0` for every even `k ∈ ℤ`, by the
  computation of l. 701–706 (only the display (2.24) restricts to `0 ≤ k ≤ n`).
- **Formalization:** `H_*(−z) = −H_*(z)` directly from `σ_n(t + π) = −σ_n(t)` by the substitution `t ↦ t + π` in the
  Herglotz integral (`herglotz_neg`); `α_{2j} = 0` from `f^{(k)}(0) = 0` for odd `f` and even `k`
  (`taylorCoeff_eq_zero_of_odd`); the same for `η_{2j} = 0` (l. 1401).  On the jet level: if `w` has no even
  coefficients up to `d`, neither has `tanJet d 0 w` (`tanJet_odd`).
- **Status:** M13 N13-3 (proposed as G; D per rv6); M06 N06-6 (S); rv3; rv6.

### N-71 (D) — Lemmas 3.5 and 3.7: the last step by counting `n + 1` common points
- **Printed** (l. 1249): "`Since $p$ is nonzero and has degree at most $2m$, we conclude that`"
- **Correct:** standard: a nonzero polynomial of degree `≤ n` with `n` prescribed distinct zeros `z_j` is
  `c ∏(z − z_j)`, and `D_n(e^{iθ}z) = e^{inθ} ∏(z − z_j)`.
- **Formalization:** with `c = p(e^{−iθ})/(n + 1)`, the polynomials `p` and `c D_n(e^{iθ} ·)` agree at `e^{−iθ}` and at the
  `n` zeros, hence coincide (degree `≤ n`).
- **Status:** M13 (overview; N13-6 rejected as G, kept as optional D by rv6); rv6.

### N-72 (D) — Lemma 3.1: a division-free identity for `D_n` on the circle
- **Printed** (l. 917): "`D_n(e^{it}) = \frac{e^{iNt}-1}{e^{it}-1} = e^{int/2}\frac{\sin(Nt/2)}{\sin(t/2)}, \qquad 0 < t < 2 \pi,`"
- **Formalization:** uses `D_n(e^{it}) sin(t/2) = e^{int/2} sin(Nt/2)`, valid for every `t`
  (`dirichlet_eval_circle_mul_sin`), instead of the quotient on `(0, 2π)`.
- **Status:** M11 N11-2 (rv6: a route choice, not a paper issue; filed as D).

### N-73 (D) — Lemma B.4 for periodic functions on `ℝ`
- **Printed** (l. 1811): "`Let $T$ be a real-valued continuous function on $\T$, and let $g \in L^{\infty}(\T)$ be real-valued and satisfy $\norm{g}_{L^{\infty}} \le 1$.`"
- **Formalization:** `T`, `g` are `2π`-periodic functions on `ℝ`, the integrals are over `[0, 2π]` (unnormalized on
  both sides), and `Tg = |T|` holds a.e. on `ℝ`: it is first obtained on `(0, 2π]` and transported by periodicity
  (`(0, 2π]` is a fundamental domain of `2πℤ`, Mathlib `isAddFundamentalDomain_Ioc`).  The jump hypotheses are a.e.
  on the one-sided intervals, as printed.
- **Status:** M12 N12-5; rv5.

### N-74 (D) — Theorem 1.2: `E ≡ 0` on all of `ℝ`
- **Printed** (l. 1542–1543): "`E(\theta)=0 \qquad`" … "`\text{for every }\theta\in[0,2\pi].`"
- **Correct:** the paper is right: it picks `θ₀ ∈ [0, 2π)` and has `E = 0` on `[0, 2π]`.
- **Formalization:** proves `E ≡ 0` on `ℝ`, using that `E` is `2π`-periodic (`Q_{θ+2π} = −Q_θ`;
  `l1Norm_Qθ_eq_weightedCoeff_of_eq`), so that `θ₀ = arg(−a_0/conj a_n) ∈ (−π, π]` need not be reduced to `[0, 2π)`.
- **Status:** M10 §5 item 7 (proposed as S; D per rv4); rv4; rv6.

---

## Hypotheses of the main statements that follow from the others (quality pass)

The final quality pass (`blueprint/QUALITY_PASS.md`, check Q3) tested every hypothesis of every theorem.  Its
findings about the paper's own statements are recorded here; the frozen main statements keep the paper's
hypotheses (Q3 `declined` for them), so these entries change nothing in the Lean statements of the main results.

### N-75 (S) — Lemma A.1 (2): real coefficients are not needed
- **Printed** (l. 1617): "`\item $\beta_j(R) = \beta_{n-j}(R)$,`" (for `R` as in (1.4), which has real coefficients).
- **Correct:** palindromy `b_j = b_{n−j}` alone suffices: `R(e^{−it}) = e^{−int} R(e^{it})`, and the substitution
  `t ↦ 2π − t` turns the integrand of `β_{n−j}` into that of `β_j`.
- **Status:** quality pass Q3 (the hypothesis `hR` of `lemmaA_1_symm` is derivable; kept, the statement is frozen).
- **December 7 version:** the proof of Lemma A.1 is omitted (N-79); the November 30 version derived the symmetry
  from real coefficients and from `β_j ∈ ℝ`.

### N-76 (S) — Lemma 3.5: `m ≥ 1` is not needed
- **Printed** (l. 1149): "`Let $n=2m\ge 2$`".
- **Correct:** for `n = 0` a nonzero conjugate reciprocal `p` is a nonzero real constant, i.e. `c D_0`; the lemma
  holds for all `m ≥ 0` (the paper only uses `n ≥ 1`).
- **Status:** quality pass Q3 (`hm` of `lemma3_5` derivable; kept, frozen).

### N-77 (S) — Proposition 2.8, Lemmas 3.5 and 3.7: the degree bound follows from `p* = p`
- **Printed** (l. 625, 1153, 1353): "`p(z)=\sum_{j=0}^n a_jz^j$ is conjugate reciprocal`".
- **Correct:** with `p*` taken relative to `n` (§1, l. 186–191), `p* = p` already forces `deg p ≤ n`.
- **Status:** extends N-23 to Lemmas 3.5 and 3.7; quality pass Q3 (`hp` dropped from ten helpers, kept in the frozen
  main statements).

---

## Remarks on the November 30 version, now incorporated or moot

These entries of the first edition described gaps, typos or simplifications in the version of November 30, 2026.
The version of December 7 either adopts the change (*adopted*) or no longer contains the passage (*moot*).  Their
full text (what was printed, the correction and its justification) is in the first edition of this notebook, git
commit `bb166e0`.  "Where" is the place in the December 7 version, with TeX lines of that version.

| Id | Type | Remark on the November 30 version | Where (December 7) | December 7 version |
|---|---|---|---|---|
| N-05 | T | Lemma A.3: the dangling quantifier "`ε ∈ ℝ`" | Lemma A.3, statement (l. 1643) | **adopted:** the statement now says that the derivative with respect to the real variable `ε` at `ε = 0` exists. |
| N-06 | T | `Û_r(k)` is used before `U_r` is defined | §2.1 (l. 267) | **adopted:** `Û_r(k)` is now `Û(k)`. |
| N-07 | T | `\widehat{R/\|R\|} = β_j(R)` is the conjugate, without index | §2.1 (l. 283) | **adopted:** Lemma A.1 is cited, and the identity reads `\widehat{R/\|R\|}(j) = conj β_j(R) = β_j(R)`. |
| N-08 | G | `σ_* = sgn(e^{−imt}R(e^{it}))` presupposes that `e^{−imt}R(e^{it})` is real | §2.1, after (2.2) (l. 287) | **adopted:** a sentence explains why `e^{−imt}R(e^{it})` is real. |
| N-15 | T | "by the hypothesis `\|μ\| < 1`" | Proposition 2.4, proof (l. 516) | **adopted:** now "since `\|μ\| ≤ σ̂(0) < 1` by the hypothesis". |
| N-16 | G | `(4/π) arctan b = h` and the analyticity of `arctan` at `b(0)` (Proposition 2.4, Lemma 3.3) | Proposition 2.4, proof (l. 529–533); Lemma 3.3, proof (l. 1026) | **adopted:** the analyticity of `arctan` at `B(0) = b(0)` (l. 529), `(4/π) arctan b = Φ⁻¹(Φ(h)) = h` near `0` (l. 533) and the corresponding remark in Lemma 3.3 (l. 1026) are stated. |
| N-17 | S | Corollary 2.7 holds without `σ̂(0) < 1`; the case `β_m(R) = 1` of Proposition 2.8 becomes unnecessary | Corollary 2.7 (l. 541–563); Proposition 2.8, proof | **adopted:** Corollary 2.7 is stated for `0 ≤ σ̂(0) ≤ 1` and its proof treats `σ̂(0) = 1` first (l. 556–563); the separate case `β_m(R) = 1` is gone from the proof of Proposition 2.8.  The Lean statement `corollary2_7` has these hypotheses (`σ̂(0) ≤ 1` follows from `\|σ\| ≤ 1`). |
| N-18 | G | Corollary 2.7: the tail `∑_{k≥d+1} δ_k r^k e^{ikt}` is integrated term by term | Corollary 2.7, proof (l. 601) | **adopted:** the uniform convergence of the Taylor series of `H` on `\|z\| = r` is stated. |
| N-21 | G | "By definition of `β_j(R)`" is a change of variables | Proposition 2.8, proof, odd case (l. 686) | **adopted:** the change of variables `t ↦ 2t` and the periodicity are stated. |
| N-25 | G, minor | Lemma 2.9: Fubini's theorem | Lemma 2.9, proof (l. 764) | **adopted:** the joint continuity that justifies Fubini's theorem is stated. |
| N-26 | G | Proposition 2.10: integrability of `θ ↦ ‖Q_θ‖_{L¹}` | Proposition 2.10, proof (l. 834) | **adopted:** the continuity in `θ` of both sides is stated. |
| N-27 | G | Lemma 3.1: the geometric sum | Lemma 3.1, proof (l. 932) | **adopted:** the rewritten proof states `(−e^{ix})^N = (−1)^{N+2q} = −1` and `\|x\| < π`. |
| N-29 | T | Lemma 3.3: `ρ > 0` | Lemma 3.3, proof (l. 999) | **adopted:** now "Choose `ρ > 0`". |
| N-30 | G | Lemma 3.3: the existence of `M_ρ < 1` | Lemma 3.3, proof (l. 1020) | **adopted:** `M_ρ < 1` is justified by compactness and continuity. |
| N-33 | G | Lemma 3.4: the signs of the Taylor coefficients of `tan` at `x` | Lemma 3.4, proof (l. 1092–1100) | **adopted:** the signs are proved from `tan′ = 1 + tan²`: `c_1 = 1 + tan² x` and `(r+1)c_{r+1} = ∑_{j≤r} c_j c_{r−j}`, by induction on `r` (the formalization uses the derivative polynomials of `tan`, N-67). |
| N-34 | T | "Tayor" | Lemma 3.4, proof (l. 1128) | **adopted:** spelled "Taylor". |
| N-35 | G | Lemmas 3.5 and 3.7: `α_k > 0` is not justified | Lemmas 3.5 and 3.7, proofs (l. 1184, 1418) | **adopted:** `α_k > 0` is justified in both lemmas by the term `p = 1` of (2.9): `α_k ≥ (π/2)σ̂(k) > 0`. |
| N-36 | G, minor | Lemmas 3.5 and 3.7 apply Lemma 3.3 without checking `T ≠ 0` | Lemmas 3.5 and 3.7, proofs (l. 1193, 1411) | **adopted:** `T ≠ 0` is checked before both applications of Lemma 3.3. |
| N-37 | G, minor | the shift formula needs periodicity, and (3.17) uses `k = 0` | Lemmas 3.5 and 3.7, proofs (l. 1221–1225, 1444) | **adopted:** the `2π`-periodicity is stated (l. 1221, 1444) and the term `k = 0` of (3.17) is treated (l. 1225). |
| N-39 | G, minor | Lemma 3.7 applies Lemma 3.4 with `\|η_k\| = α_k` shown only for odd `k` | Lemma 3.7, proof (l. 1434) | **adopted:** (3.22) is extended to even `k` before Lemma 3.4 is applied. |
| N-43 | T, minor | Theorem 1.2, converse: the relevant fact is `\|e^{iγ}\| = 1` | Theorem 1.2, proof, converse (l. 1591) | **adopted:** the converse now uses `\|e^{iγ}\| = 1`. |
| N-44 | T | Appendix A: the restated Lemmas 2.1–2.3 of the November 30 version were printed as "Lemma A.1–A.3" | Appendix A (l. 1613, 1623, 1642) | **moot:** the lemmas are stated only once, in Appendix A, as Lemmas A.1–A.3. |
| N-45 | S | Lemma A.1 (1): one substitution, no periodicity | Appendix A (l. 1611) | **moot:** the proof of Lemma A.1 is omitted (N-79). |
| N-46 | G, minor | Lemma A.3: dominated convergence for a continuous parameter | Lemma A.3, proof (l. 1673) | **adopted:** dominated convergence is applied along sequences `ε_k → 0`. |
| N-47 | G, minor | Lemma B.1 of the November 30 version (the map `Φ`): the analyticity of `Φ⁻¹ = (4/π) arctan` | §2.1.2 (l. 382) | **moot:** the lemma and its proof are gone; the conformal equivalence is used as a known fact (N-78). |
| N-48 | G | Lemma B.1 of the November 30 version: injectivity | §2.1.2 (l. 382) | **moot:** as N-47. |
| N-49 | S | Lemma B.1 of the November 30 version: the zeros of `cos` | §2.1.2 (l. 382) | **moot:** as N-47. |
| N-50 | S | Lemma B.1 of the November 30 version: `\|Φ\| < 1` without division | §2.1.2 (l. 382) | **moot:** as N-47. |
| N-51 | G | Lemma B.1: why `A` is analytic | Lemma B.1, proof (l. 1719) | **adopted:** the Weierstrass M-test is invoked. |
| N-54 | T | Lemma B.3: a silent shift, and `θ` reused for `φ` | Lemma B.3 (l. 1801) | **moot:** the proof of Lemma B.3 is omitted (N-80). |
| N-55 | G, minor | Lemma B.3: from a pointwise to an integrated strict inequality | Lemma B.3 (l. 1801) | **moot:** the proof of Lemma B.3 is omitted (N-80); its equality case is still used (N-41). |
| N-56 | G, minor | Lemma B.4: from "almost everywhere" to "everywhere" | Lemma B.4 (l. 1833) | **moot:** the proof of Lemma B.4 is "immediate" (N-81). |
| N-57 | T | five cited keys are missing from the bibliography | bibliography | **adopted:** the five keys (`AglerMcCarthy2002`, `courtney_sarason`, `Duren1970`, `sarason1967`, `Shields1983`) are in the bibliography, and every cited key is defined. |
| N-58 | T | empty Acknowledgments and AI Statement; no author | front matter (l. 51–66); §1 (l. 242–249) | **adopted:** the authors, the Acknowledgments and the AI Statement are present. |

---

## Implementation log (changes after the freeze)

No main statement changed after the freeze (tag `scaffold-reviewed`).  The quality pass removed two Mathlib
duplicates and nine project duplicates, moved one helper, and dropped derivable hypotheses from thirteen helpers;
all 24 changes are listed with their reasons in `scripts/check_statements.py` (`APPROVED`) and in
`blueprint/QUALITY_PASS.md`.  `lake comparator` accepts the 30 main results after the pass.

*Renumbering (2026-12-07).*  The declarations named after the paper's numbering were renamed to the numbering of
the December 7 version (`blueprint/NUMBERING.md`; table `RENAMED` of `scripts/check_statements.py`), for instance
`corollary1_2_eq_iff` → `theorem1_2_eq_iff`, `corollary4_7` → `corollary2_7`, `lemma7_4` → `lemma3_4`,
`lemma2_1_im` → `lemmaA_1_im`; the former `lemmaB_1` (the conformal map, no longer a numbered lemma) is
`strip_conformal`, and `lemmaB_2`–`lemmaB_6` are `lemmaB_1`–`lemmaB_5`.  Docstrings, `comparator/statements.lean`
(now in the order of the new version) and the blueprint cite the December 7 version.  Only names and docstrings
changed: `scripts/check_statements.py scaffold-reviewed` finds every statement identical up to the renaming, the
library builds without warnings, and `lake comparator` accepts the 30 main results.

---

## Rejected candidates

Candidates of the blueprint authors that the referees rejected as remarks on the paper (first edition; locations
updated to the December 7 version).

| Id | Candidate | Reason |
|---|---|---|
| R-01 | M01-3: l. 1051, `T ≠ 0 ⇒ ‖T‖_{L¹} > 0` | standard (rv1); formalized by `integral_abs_realTrig_pos` |
| R-02 | M01-5 (G): `deg p ≤ n` in §2.3 and Theorem 1.2 | part of the definition of `p*`, §1, l. 186–191 (rv1); at most D, see N-59 |
| R-03 | M02-7: the integral "`= 1`" in the proof of Lemma A.1 (3) (November 30 version, its l. 1651–1654) | for `R ≠ 0` the integrand has modulus `1` off a finite set, so the integral is exactly `1` (rv1); moot, the proof is omitted in the December 7 version (N-79) |
| R-04 | M03 B3-2: existence of a norm-attaining unit vector, l. 1754 | standard in finite dimension (rv2); kept as a remark in N-52 |
| R-05 | M03 43-2: `‖\|x\|‖ = ‖x‖`, l. 373 | standard (rv2) |
| R-06 | M03 73-1: homogeneity of the operator norm, l. 1005 | exactly what the paper uses (rv2) |
| R-07 | M07 CF-4: the scaling by `ρ` in Lemma 3.3 | fully justified in the paper (rv2); `ρ > 0` is now explicit (N-29) |
| R-08 | M07 CF-5: the form of Mathlib's Schwarz lemma | not about the paper (rv2); moved to the M07 implementation notes |
| R-09 | M04 N04-3: `α₀ = F₁(0) = F₂(0)`, l. 1689 | consistent with the hypothesis (rv3) |
| R-10 | M10 §5 item 5, polar-coordinates part: `a = x e^{iα}` with `x = 0`, in the proof of Lemma B.3 (November 30 version) | legitimate for arbitrary `α` (rv4); moot, the proof is omitted in the December 7 version (N-80) |
| R-11 | M13 N13-3 as G: "`H_*` is odd", l. 1391 | justified by l. 700–706 for every `k ∈ ℤ` (rv6), as the text now says at l. 1391; kept as D, N-70 |
| R-12 | M13 N13-6 as G: the last step of Lemmas 3.5, 3.7 | standard factorization (rv6); kept as D, N-71 |
| R-13 | M11 N11-2 as S: division-free Dirichlet identity | a proof-technique choice, not a paper issue (rv6); kept as D, N-72 |

**Reclassified or reworded in the first edition, not rejected:** C-3 G → S/D (N-65; rv3, rv5); C-9's "shown
bounded, not analytic" → implicit M-test (N-51; rv3); C-10 G → S (N-52; rv2); M01-1 S → G (N-18; rv1); M10 §5 item 7
S → D (N-74; rv4); N13-5 reworded (N-68; rv6); N13-8's parenthetical corrected (N-41; rv6); M01-2 extended to `k = 0`
(N-37; rv1).  N05-5 and N05-6 were added by rv3 (N-30, N-16), N08-13 by rv5 (N-19); N-06, N-34 and N-44 were added
while compiling.  **Second edition:** N-10 G → P (the theorem is cited, and its references are now in the
bibliography); N-75 reworded (the proof it commented is omitted); N-78–N-81 added.

## Checked, no issue

- l. 214, 567, 976: `ph(0) = 0` is used consistently (`μ = 0` when `ξ₀ = 0`) (rv5).
- l. 1193: the domination `|T(η)_{ij}| ≤ T(α)_{ij} ⇒ ‖T(η)‖ ≤ ‖T(α)‖` is proved in the paper at l. 359–375 (rv6).
- l. 1268–1290: `C_{rs} = c_{2(r−s)−1}` with negative indices for `r ≤ s` is covered by the convention `c_{i−j} = 0`
  for `i < j` of l. 1268 (rv2).
- l. 716–727 ((2.25), `V` with odd frequencies only) and l. 861–885 (proof of Theorem 1.3) (rv4); Lemmas A.2, A.3
  and B.5 with their proofs (l. 1622–1679, 1837–1852), line by line (rv1); the parts of §3 (l. 887–1604) that the
  December 7 version did not rewrite (rv6).
- Lemma 3.4: the hypothesis "if `x = 0`, `v_k = 0` for even `k`" is needed (`tan(z ∓ z²)` agree in `|η_k| = α_k` for
  `k ≤ 2` but `u_2 = −1 ≠ v_2 e^{2iθ}`) (rv3).
- Passages that are new in the December 7 version, read by the coordinator on 2026-12-07 (not by a referee): the
  case `σ̂(0) = 1` of Corollary 2.7 (l. 556–563); the proof of Lemma 3.1 by the geometric sum (l. 910–943); the
  signs of the Taylor coefficients `c_r` of `tan` at `x` from `(r+1)c_{r+1} = ∑_{j=0}^r c_j c_{r−j}` in Lemma 3.4
  (l. 1092–1100: for `x = 0` the induction gives `c_r = 0` for even `r`, since `j` and `r − j` then have opposite
  parity, and `c_r > 0` for odd `r` from the term `c_1 c_{r−1}`).

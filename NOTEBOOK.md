# Formalization notebook

**Source:** *A weighted `L¹` lower bound for polynomials* (manuscript dated November 30, 2026, no author
listed), `literature/main.tex` (snapshot of 2026-12-04, sha256 `dd7cf49e…`, 1989 lines) with
`literature/references.bib`.  Line numbers (l.) are TeX lines of the snapshot; page, equation and theorem
numbers are those of the PDF built from it (29 pages; numbers read off its `.aux`).

This notebook records what we noticed in the source while formalizing it: mistakes, gaps, clarifications,
simplifications and deliberate divergences of the formalization.

**Status (2026-12-04).**
- *Blueprint.* Modules M00–M13 (`blueprint/M01_*.md` … `blueprint/M13_*.md`, index `blueprint/README.md`);
  each module doc ends with a section "NOTEBOOK candidates".
- *Review and freeze.* Seven referee reports reviewed the blueprint and the scaffold: `reviews/rv1`–`rv6`, one
  per group of modules, and `rv7` on the cross-module interfaces (no blockers).  The fix passes applied their
  findings, and the statements were frozen at the git tag `scaffold-reviewed`.  Where a referee confirmed,
  rejected, reclassified or reworded a candidate, the referee's verdict is the one recorded here.
- STATUS-PLACEHOLDER
- *Corrected paper.* `fixed/weighted_l1_fixed.pdf` (and the red-marked `fixed/weighted_l1_fixed_red.pdf`,
  local) incorporate the TeX changes below with minimal edits: `fixed/changes.py` (one change list entry per
  TeX change, with the id of its notebook entry), `fixed/bib_additions.bib`, `fixed/CHANGES.md`.  Both PDFs
  compile with no undefined citation or reference; no theorem or equation number changes (the restated
  Lemmas 2.1–2.3 of Appendix A now carry these numbers instead of A.1–A.3, N-44).

**Entry types:**
- **E**: erratum (false as written);
- **G**: gap, missing hypothesis or implicit step;
- **T**: typo or notational slip;
- **S**: simplification or strengthening (the paper is right; the formalization takes a shorter or more general
  route);
- **D**: formalization divergence (section "Formalization divergences").

**How to read an entry.**
- *Printed*: quotation of the TeX with its line numbers (`…` marks an omission).  Every quotation was checked by
  script against `literature/main.tex` at the stated lines.
- *Correct*: the correction or the missing argument.  *Why*: the justification.
- *Status*: who checked it.  `C-k`: the coordinator's seed list (C-1 … C-12, see the end of this header);
  `Mxx id`: the NOTEBOOK candidate `id` of `blueprint/Mxx_*.md` (the M09 and M10 candidates have no ids and
  are cited by position, "M09 §5 item k"); `rvN` (`rvN Fk`): referee report `reviews/rvN_*.md` (finding `Fk`);
  "added while compiling": found by the compiler of this notebook, checked against the TeX, not by a referee.
- *TeX change*: the change made in `fixed/changes.py` (entries carry the same id), with line numbers of the unmodified
  file.  `old` → `new` for a replacement; "after `…` insert `…`" for an insertion; `⏎` marks a line break.
  "none (printed text correct)" when the paper is right as printed; "none (formalization only)" when the entry
  concerns only the formal route.

**Numbering.** N-01–N-58 follow the paper (§1–§7, Appendix A, Appendix B, bibliography and front matter);
N-59–N-74 are the formalization divergences; N-75–N-77 record findings of the final quality pass.  Rejected candidates are R-01–R-13.  Duplicates across modules and
reviews are merged into one entry, whose *Status* lists all aliases.  The coordinator's seed list maps as
follows: C-1 → N-10 (route N-61), C-2 → N-41, C-3 → N-65, C-4 → N-57, C-5 → N-58, C-6 → N-17, C-7 → N-11,
C-8 → N-32, C-9 → N-51, C-10 → N-52, C-11 → N-35, C-12 → N-40.

---

## Main points at a glance

- **No erratum.**  No statement of the paper is false: there is no E entry.  The findings are gaps (G), typos
  (T), simplifications (S) and formalization divergences (D).  Every gap has a short repair, now in the
  corrected paper, except the citation of Theorem 4.2 (N-10), which is left as a citation.
- **Theorem 4.2 (Carathéodory–Fejér) is only cited** (N-10), and both references it cites are missing from the
  bibliography (N-57).  It is used in both directions (Proposition 4.3, Lemmas 7.3, 7.5, 7.7).  The
  formalization proves it by the Schur algorithm (N-61).
- **The positivity `α_k > 0` is unjustified** in Lemmas 7.5 and 7.7 (l. 1197, 1430), where it is needed to apply
  Lemma B.3 (N-35).  It follows in one line from the nonnegative expansion (4.9): the term `p = 1` of `α_k` is
  `(π/2)σ̂(k) > 0`.  In the same two lemmas, Lemma 7.3 is applied without checking `T ≠ 0` (N-36), and Lemma
  7.7 applies Lemma 7.4 with `|η_k| = α_k` established only for odd `k` (N-39).
- **Corollary 4.7 holds without `σ̂(0) < 1`** (one estimate: `|σ̂(k)| ≤ 1 − σ̂(0)` for `k ≠ 0`).  This makes the
  separate case `β_m(R) = 1` in the proof of Proposition 5.1 unnecessary (N-17; a remark was added, the statement
  is unchanged).
- **Bibliography, front matter, typesetting.**  Five cited keys (`AglerMcCarthy2002`, `courtney_sarason`, `Duren1970`,
  `sarason1967`, `Shields1983`) are missing from `references.bib`, so the build shows "[?]" (N-57; entries
  added).  "Acknowledgments" and "AI Statement" are empty and there is no `\author` (N-58; left to the authors).
  In Appendix A the restated Lemmas 2.1–2.3 are printed as "Lemma A.1–A.3" (N-44; fixed).
- **Implicit analytic steps, all true.**  Termwise integration of the tail `∑_{k≥d+1} δ_k r^k e^{ikt}` in
  Corollary 4.7 (N-18); `(4/π) arctan b = h`, i.e. `arctan(tan w) = w`, which holds only on a strip
  (Proposition 4.4, Lemma 7.3; N-16); the constant `M_ρ < 1` of Lemma 7.3, in fact `(4/π) arctan ρ` (N-30); the
  analyticity of `A` in Lemma B.2 (Weierstrass M-test; N-51); analyticity of `Φ⁻¹` and injectivity of `Φ` in
  Lemma B.1 (N-47, N-48).
- **Lemma 7.4 relies on an unproved "Recall"** about the signs of the Taylor coefficients of `tan` at `x ≥ 0`
  (l. 1114; N-33).  The derivative polynomials `S_{r+1} = S_r'(1 + X²)` give it.
- **Main route changes of the formalization:** `H_*` is the Herglotz integral, not a power series (N-63); jets
  replace the composition of power series (N-64); Lemma 4.6 expands `tan` at the constant terms `πμ/4`,
  `πσ̂(0)/4` (N-65); Lemma 7.4 is proved by induction after a rotation (N-67).

---

## 1. Introduction (l. 59–150)

Remark 1.3 (Hardy's inequality and `‖D_n‖_{L¹} = (4/π²) log n + O(1)`, quoted from the literature) and the
historical remarks are not formalized (`blueprint/README.md` §1).  Front matter: N-58.

### N-01 (S) — Theorem 1.1: "Equality holds when `p = R`" needs only `b_j ≥ 0`
- **Printed** (l. 103): "`Equality holds when $p=R$.`"
- **Correct:** for every `R = ∑ b_j z^j` with `b_j ≥ 0` (palindromy and `β_j(R) ≥ 0` are not needed):
  `∑ β_j(R)|b_j| = ∑ b_j β_j(R) = ‖R‖_{L¹}` by Lemma 2.2, which holds for every polynomial (N-03).
- **Why:** `|b_j| = b_j`.
- **Status:** M10 §5 item 6 (`theorem1_1_eq`); rv4.
- **TeX change:** none (printed text correct).

---

## 2. The weights `β_j(R)` (l. 156–185)

The proofs are in Appendix A (N-45, N-46).

### N-02 (S) — Lemma 2.1 holds under weaker hypotheses
- **Printed** (l. 162): "`For $0 \le j \le n$, the weights $\beta_j(R)$ satisfy`"
- **Correct:** (1) `β_j(R) ∈ ℝ` holds for every `j ≥ 0` and every `R` with real coefficients; (3)
  `|β_j(R)| ≤ 1` holds for every polynomial `R` (complex coefficients, even `R = 0` with `ph 0 = 0`) and every
  `j`; (2) `β_j = β_{n−j}` needs only real coefficients, `deg R ≤ n` and `b_j = b_{n−j}` (neither `b_j ≥ 0` nor
  `R ≠ 0`).
- **Why:** the proofs (l. 1626–1655) use nothing else.
- **Status:** M02-2 (`lemma2_1_im`, `lemma2_1_norm_le`, `lemma2_1_symm` have these hypotheses); rv1.
- **TeX change:** none (printed text correct).

### N-03 (S) — Lemma 2.2 holds for every polynomial; the interchange of sum and integral
- **Printed** (l. 174): "`\norm{R}_{L^1} = \sum_{j=0}^n b_j \beta_j(R).`"
- **Correct:** it holds for every polynomial `R` of degree `≤ n` with complex coefficients; more generally,
  `∑_{j≤n} a_j β_j(R) = (2π)⁻¹ ∫ p(e^{it}) conj(R/|R|)(e^{it}) dt` for every `p = ∑_{j≤n} a_j z^j`
  (`sum_coeff_mul_beta`).  The proof (l. 1662–1666) interchanges a finite sum with the integral, which needs the
  integrability of `e^{ijt} conj(R)/|R|` (measurable and bounded by `1`): routine, not mentioned.
- **Status:** M02-3; rv1.
- **TeX change:** none (printed text correct).

### N-04 (S) — Lemma 2.3 holds for complex `R`; only the right derivative is used
- **Printed** (l. 1699): "`= \Re\beta_j(R) = \beta_j(R),`"
- **Correct:** for every nonzero `R` with complex coefficients and every `j ≥ 0`,
  `d/dε ‖R + εz^j‖_{L¹}|_{ε=0} = Re β_j(R)`; the reality of `β_j(R)` (Lemma 2.1) is only used to drop `Re`.  In
  Theorem 1.1, (2) ⇒ (1) (l. 851–859) only uses the right derivative at `0`; that the one-sided limit exists
  comes from Lemma 2.3, which is cited one line after the limit is written (harmless).
- **Status:** M02-4; rv1; rv4.
- **TeX change:** none (printed text correct).

### N-05 (T) — Lemma 2.3: the dangling quantifier "`ε ∈ ℝ`"
- **Printed** (l. 181): "`For $0 \le j \le n$ and $\varepsilon \in \R$,`"
- **Correct:** "`ε ∈ ℝ`" is the variable of differentiation, not a quantified variable; the claim is that the
  derivative at `ε = 0` exists and equals `β_j(R)` (its existence is proved by dominated convergence,
  l. 1696–1699).
- **Status:** M02-5; rv1.
- **TeX change:** l. 181: `For $0 \le j \le n$ and $\varepsilon \in \R$,` → `For $0 \le j \le n$, the derivative with respect to the real variable $\varepsilon$ at $\varepsilon = 0$ exists and`

---

## 3. Proof outline for conjugate reciprocal polynomials (l. 187–242)

No entry of its own.  The restriction "`where $m \ge 1$`" (l. 204) is N-20; the pairing (l. 227–233) is an
instance of the orthogonality lemma of N-66.

---

## 4. Constructing a bounded test function (l. 245–584)

### N-06 (T) — `Û_r(k)` is used before `U_r` is defined
- **Printed** (l. 254): "`while also requiring the condition on $\widehat{U}_r(k)$`"
- **Correct:** `Û(k)`: the condition is (⋆) on `U` (l. 224); `U_r` is only introduced at l. 260–262.
- **Status:** added while compiling.
- **TeX change:** l. 254 (in math mode): `\widehat{U}_r(k)` → `\widehat{U}(k)`

### N-07 (T) — `\widehat{R/|R|} = β_j(R)` is the conjugate, without index
- **Printed** (l. 270): "`by definition of the weights $\beta_j(R)$ in \eqref{eq:beta_weight_def}, $\widehat{R/|R|} = \beta_j(R)$`"
- **Correct:** `\widehat{R/|R|}(j) = conj β_j(R)` by definition (1.2), and this equals `β_j(R)` only by Lemma 2.1 (1);
  the index `(j)` is missing.
- **Why:** (1.2) integrates `e^{ijt} conj(R)/|R|`, the conjugate of the integrand of the `j`-th Fourier
  coefficient of `R/|R|`.
- **Status:** M09 §5 item 3; rv4.
- **TeX change:** 
  - l. 270: after `…$\beta_j(R)$ in \eqref{eq:beta_weight_def}` insert `and by Lemma \ref{lem:weight_properties}`
  - l. 270 (in math mode): `\widehat{R/|R|} = \beta_j(R)` → `\widehat{R/|R|}(j) = \overline{\beta_j(R)} = \beta_j(R)`

### N-08 (G) — `σ_* = sgn(e^{−imt}R(e^{it}))` presupposes that `e^{−imt}R(e^{it})` is real
- **Printed** (l. 272): "`\sigma_*(t) = \sgn(e^{-imt}R(e^{it})).`"; (l. 274): "`$\sigma_*$ is real-valued and satisfies $|\sigma_*(t)| \le 1$.`"
- **Correct:** `e^{−imt}R(e^{it}) = b_m + 2∑_{k=1}^m b_{m+k} cos(kt)` is real because `R` is palindromic with real
  coefficients (here `n = 2m`); only then is `sgn` defined.  (For `σ_n`, l. 673, the paper does give the
  reason.)  The identity "`R(e^{it})/|R(e^{it})| = e^{imt}σ_*(t)` almost everywhere" (l. 274) holds everywhere
  with `ph 0 = 0 = sgn 0` (N-60).
- **Status:** M09 §5 item 4 (`ph_eval_circle_eq_sigmaEven`); rv4.
- **TeX change:** l. 274: before `$\sigma_*$ is real-valued and …` insert `Since $R$ is palindromic with real coefficients, $e^{-imt}R(e^{it}) = b_m + 2\sum_{k=1}^m b_{m+k}\cos(kt)$ is real (here $n=2m$), so`

### N-09 (S) — the identities `β_j(R) = σ̂_*(m − j)` and `β_j(R) = σ̂_n(n − 2j)` hold for every `j`
- **Printed** (l. 280): "`Setting $j = m-k$ and by symmetry of the weights (Lemma \ref{lem:weight_properties}), and by assumption $\beta_j(R) \ge 0$,`"; (l. 683): "`\beta_{n-j}(R) =\beta_j(R)= \widehat{\sigma}_n(2j-n), \qquad 0\le j\le n.`"
- **Correct:** both are identities of integrands and hold for every `j ≥ 0`; the ranges `0 ≤ k ≤ m`, `0 ≤ j ≤ n`
  only enter through the symmetry `β_{n−j} = β_j`.
- **Status:** M09 §5 item 7; rv4.
- **TeX change:** none (printed text correct).

### N-10 (G) — Theorem 4.2 (Carathéodory–Fejér) is cited, not proved
- **Printed** (l. 314): "`The classical Carathéodory--Fejér interpolation criterion is the following \cite{sarason1967, AglerMcCarthy2002}.`"
- **Correct:** the theorem is true as stated (classical: Carathéodory–Fejér, Schur), and the paper uses both
  directions: "⇒" in Proposition 4.3 (l. 342–345), Lemma 7.3 (l. 1019), Lemmas 7.5 (l. 1206) and 7.7
  (l. 1423); "⇐" in Proposition 4.3 (l. 364) and in Lemma 7.3 after scaling by `ρ` (l. 1029).  Both cited
  references are missing from the bibliography (N-57).  The formalization proves it (N-61).
- **Why:** the paper's main construction rests on an external theorem; citing it is legitimate once the
  bibliography entries exist.
- **Status:** C-1; M07 CF-1; rv2.
- **TeX change:** none (the citation is repaired by the bibliography entries of N-57).

### N-11 (S) — redundant sign hypotheses in Propositions 4.3 and 4.4
- **Printed** (l. 332): "`where $\phi_j \ge 0$ for $0 \le j \le d$`"; (l. 379): "`0 \le \widehat{\sigma}(0) <1, \quad \widehat{\sigma}(k) \ge 0`"
- **Correct:** in Proposition 4.3, `φ_j ≥ 0` follows from `|c_j| ≤ φ_j`.  In Proposition 4.4, `0 ≤ σ̂(0)` and
  `σ̂(k) ≥ 0` follow from `|μ| ≤ σ̂(0)` and `|q_k| ≤ σ̂(k)`; only `σ̂(0) < 1` is needed.  (Corollary 4.7, which
  takes "the hypotheses of Proposition 4.4", does need `σ̂(0) ≥ 0`, `σ̂(k) ≥ 0`.)
- **Status:** C-7; M07 CF-3 (merges M03 43-1); M08 N08-11; rv2; rv5.  The pinned `proposition4_3`
  (`(‖c k‖ : ℂ) ≤ taylorCoeff G k`) and `proposition4_4` omit them.
- **TeX change:** none (printed text correct).

### N-12 (S) — minimal hypotheses of Lemmas 4.5 and 4.6
- **Printed** (l. 390): "`Let $\sigma, \mu, q_1, \ldots, q_d$ satisfy the hypotheses of Proposition \ref{prop:real_strip}.`"
- **Correct:** Lemma 4.5 (2) uses only `‖σ‖_∞ ≤ 1` and `0 ≤ σ̂(0) < 1`; (1) and (4) use only `‖σ‖_∞ ≤ 1`
  (always `|Re H_*| ≤ 1`, and `|Re w| ≤ 1` gives `|tan(πw/4)| ≤ 1`, so `G ∈ 𝒮`); (3) only `|μ| < 2`.  Lemma 4.6
  does not need `σ̂(0) < 1`: `σ̂(0) ≤ ‖σ‖_∞ ≤ 1` already gives `πσ̂(0)/4 ≤ π/4 < π/2`.
- **Status:** M08 N08-4 (`lemma4_5`, `lemma4_6`); rv5; quality pass Q3 (`schurClass_tan_herglotz` without
  `0 ≤ σ̂(0) < 1`, via `abs_re_herglotz_le_one`).
- **TeX change:** none (printed text correct).

### N-13 (G, minor) — Lemma 4.5 (2): the Poisson series is integrated term by term
- **Printed** (l. 429): "`(P_r * \sigma)(\theta) = \frac{1}{2\pi } \int_0^{2\pi} \bigg(\sum_{k\in\Z}r^{|k|}e^{ik(\theta - t)} \bigg) \sigma(t) \, dt`"; (l. 435): "`\le \frac{1}{2\pi} \int_0^{2\pi} P_r(\theta -t )\, dt = 1.`"
- **Correct:** the interchange of `∑` and `∫` is justified by uniform convergence (`∑_k r^{|k|} < ∞`, `σ`
  bounded), and `(2π)⁻¹ ∫ P_r = 1` is the term `k = 0`.  Neither is said.
- **Status:** M08 N08-2; rv5 (very minor).  In the formalization `Re H_* = (2π)⁻¹ ∫ σ Re K(·, z)` is immediate from
  the integral definition of `H_*` (N-63), and the mean `1` of the Poisson kernel is Mathlib's Poisson formula for
  `f ≡ 1`.
- **TeX change:** l. 427: after `…r^{|k|}e^{ikt}$ and \eqref{eq:real_part_H_star},` insert `and interchanging the sum and the integral (the series converges uniformly in $t$, since $\sum_{k\in\Z} r^{|k|}<\infty$; in particular $\frac{1}{2\pi}\int_0^{2\pi}P_r(t)\,dt=1$),`

### N-14 (S) — Lemma 4.5 (2): strictness without the a.e. argument
- **Printed** (l. 438): "`Since $P_r(\theta -t) > 0$, this would imply $\sigma(t) = 1$ almost everywhere`"
- **Correct:** the paper's argument is correct.  The formalization uses the quantitative bound
  `Re K ≥ (1 − |z|)/(1 + |z|)` of the Poisson kernel (Mathlib `le_re_herglotzRieszKernel`):
  `1 ∓ Re H_*(z) ≥ (1 − |z|)/(1 + |z|) · (1 ∓ σ̂(0)) > 0`.
- **Status:** M08 N08-3 (`le_one_sub_re_herglotz`, `le_one_add_re_herglotz`); rv5.
- **TeX change:** none (formalization only).

### N-15 (T) — "by the hypothesis `|μ| < 1`"
- **Printed** (l. 504): "`by the hypothesis $|\mu|<1$`"
- **Correct:** `|μ| < 1` is not a hypothesis of Proposition 4.4; it follows from `|μ| ≤ σ̂(0) < 1`.
- **Status:** M08 N08-7; rv5.
- **TeX change:** l. 504: `by the hypothesis $|\mu|<1$ and` → `since $|\mu|\le\widehat{\sigma}(0)<1$ by hypothesis, and`

### N-16 (G) — `(4/π) arctan b = h` and the analyticity of `arctan` at `b(0)` (Proposition 4.4, Lemma 7.3)
- **Printed** (l. 517): "`by Lemma \ref{lem:composition_analytic}, the compositions $\arctan \circ B$ and $\arctan \circ b$ share the first $d+1$ Taylor coefficients`"; (l. 523): "`\frac{4}{\pi} \arctan b(z) + \sum_{j \ge d+1} \tilde{\delta}_j z^j= h(z)`"; (l. 1047–1048): "`Applying Lemma \ref{lem:composition_analytic}, this implies that`" … "`$H(z)$ and the polynomial $h(z)$ defined in \eqref{eq:H_star_G} have the same first $d+1$ Taylor coefficients`"
- **Correct:** (a) Lemma B.2 needs `arctan` analytic at `B(0) = b(0) = tan(πμ/4) ∈ (−1, 1)` (true, N-47).  (b) The
  identity `(4/π) arctan b(z) = h(z)` is `arctan(tan w) = w` for `w = πh(z)/4`, which for the principal branch holds
  only on a strip (it fails at `w = π`).  It holds near `0`: `h(z) ∈ A` for `z` near `0` (proof of Lemma 4.5 (3)), and
  `Φ⁻¹(Φ(w)) = w` on `A` (Lemma B.1).  Near `0` is all Lemma B.2 needs.  The same two facts are used in Lemma 7.3.
- **Why:** the inverse relation is used implicitly, and it is false outside the strip.
- **Status:** M05 N05-6 (from rv3; `arctan_tan_eq`); M08 N08-8 (`eventuallyEq_arctan_tan_jetPoly`,
  `taylorCoeff_arctan_eq_of_taylorCoeff_eq`); M12 N12-3; rv3; rv5.
- **TeX change:** 
  - l. 517: after `by Lemma \ref{lem:composition_analytic}` insert `(note that $\arctan$ is analytic at $B(0)=b(0)\in(-1,1)$)`
  - l. 521: after `…$\delta_j$ to account for a factor of $4/\pi$,` insert `and since $\frac{4}{\pi}\arctan b(z) = \Phi^{-1}(\Phi(h(z))) = h(z)$ for $z$ near $0$ ($h(z) \in A$ for $z$ near $0$ by the proof of Lemma \ref{lem:construct_G}~(3), and $\Phi^{-1}\circ\Phi = \mathrm{id}$ on $A$ by Lemma \ref{lem:Phi_conformal}),`
  - l. 1048: after `…have the same first $d+1$ Taylor coefficients` insert `(as in the proof of Proposition \ref{prop:real_strip}, $\frac{4}{\pi}\arctan b = h$ near $0$, and $\arctan$ is analytic at $B_\rho(0) = b(0)$)`

### N-17 (S) — Corollary 4.7 holds without `σ̂(0) < 1`; the case `β_m(R) = 1` of Proposition 5.1 becomes unnecessary
- **Printed** (l. 530): "`Let $\sigma \in L^{\infty}(\T)$ satisfy the hypotheses of Proposition  \ref{prop:real_strip}.`"; (l. 258): "`Here, we will assume $\beta_m(R) < 1$. The case $\beta_m(R) = 1$ will be treated separately in Proposition \ref{prop:conjugate_reciprocal_both_degrees}.`"; (l. 627): "`If $\beta_m(R)=1$, then $\widehat{\sigma}_*(0)=1$.`"
- **Correct:** Corollary 4.7 holds for `0 ≤ σ̂(0) ≤ 1`.  If `σ̂(0) = 1`, then for `k ≠ 0`
  `|σ̂(k)| = |(2π)⁻¹ ∫ (σ − 1) e^{−ikt} dt| ≤ (2π)⁻¹ ∫ (1 − σ) = 1 − σ̂(0) = 0`, so the claim is
  `|ξ₀| = |T̂(0)| ≤ ‖T‖_{L¹}`.  With this, the even case of Proposition 5.1 is a single application of Corollary 4.7
  and the separate treatment of `β_m(R) = 1` (l. 627–637, correct as printed) is not needed.
- **Why:** one estimate, no a.e. argument.
- **Status:** C-6; M08 N08-10 (`norm_fourierCoeffR_le_one_sub_re`, `corollary4_7_of_eq_one`; the pinned
  `corollary4_7` has no `σ̂(0) < 1`); M09 §5 item 2; rv4; rv5.
- **TeX change:** the statement is left unchanged (strengthening it would also change l. 258, 529–531 and delete
  l. 627–637); a remark is added after the proof (it becomes Remark 4.8; no other number changes).  l. 584: after `\end{proof}` insert `\begin{remark}⏎Corollary \ref{cor:real_strip} also holds when $\widehat{\sigma}(0)=1$. Indeed, in that case, for $k \ne 0$,⏎\[⏎|\widehat{\sigma}(k)| = \bigg|\frac{1}{2\pi}\int_0^{2\pi} (\sigma(t)-1)e^{-ikt}\,dt\bigg| \le \frac{1}{2\pi}\int_0^{2\pi} (1-\sigma(t))\,dt = 1-\widehat{\sigma}(0) = 0,⏎\]⏎so the claim reads $|\xi_0| \le \norm{T}_{L^1}$, which holds because $\xi_0 = \frac{1}{2\pi}\int_0^{2\pi} T(t)\,dt$. In particular, the separate treatment of the case $\beta_m(R)=1$ in the proof of Proposition \ref{prop:conjugate_reciprocal_both_degrees} could be avoided.⏎\end{remark}`

### N-18 (G) — Corollary 4.7: the tail `∑_{k≥d+1} δ_k r^k e^{ikt}` is integrated term by term
- **Printed** (l. 576): "`Any term with $\operatorname{Re}\sum_{k \ge d+1} \delta_k r^k e^{ikt} $ vanishes because $k \ge d+1$.`"
- **Correct:** the product of `T` with an infinite series is integrated term by term.  This is justified because,
  for fixed `r < 1`, the series converges uniformly in `t` (`∑ |δ_k| r^k < ∞`, `H` being analytic on `𝔻`); it is
  not said.  Lemma 7.3 repeats the argument (l. 1057).
- **Status:** M01-1 (G; rv1 reclassified the original S as G); M08 N08-9 (G/D); rv1; rv5.  The formal route
  avoids the tail altogether (N-66).
- **TeX change:** l. 576: after `vanishes because $k \ge d+1$` insert `(for fixed $r<1$ the series $\sum_{k \ge d+1} \delta_k r^k e^{ikt}$ converges uniformly in $t$, since $\sum_{k} |\delta_k| r^k<\infty$ ($H$ being analytic on $\D$), so it can be integrated term by term)`

### N-19 (S, optional) — (4.17) does not use the realness of `σ̂(k)`
- **Printed** (l. 578): "`2\sum_{k=1}^d \operatorname{Re}(\xi_k \overline{q_k})r^k = \widehat{\sigma}(0)|\xi_0| + 2\sum_{k=1}^d \widehat{\sigma}(k) |\xi_k|r^k`"
- **Correct:** `Re(ξ_k conj(a ph ξ_k)) = Re(a) |ξ_k|` for every complex `a`, so this step needs no realness of
  `σ̂(k)`.
- **Status:** M08 N08-13 (`phaseChoice_re_mul_conj`); rv5 F2.
- **TeX change:** none (printed text correct).

---

## 5. Conjugate reciprocal polynomials (l. 587–718)

The separate case `β_m(R) = 1` (l. 627–637) is discussed in N-17; the identity `β_j(R) = σ̂_n(n − 2j)` for every
`j` (l. 682–684) in N-09.

### N-20 (S) — no separate cases `m = 0` / `n = 0`
- **Printed** (l. 204): "`of degree at most $n = 2m$, where $m \ge 1$`"; (l. 611): "`The case $n=0$ is immediate, so assume $n\ge 1$.`"
- **Correct:** the even-case argument works verbatim for `m = 0`: `T = a_0` is real and Corollary 4.7 with `d = 0`
  reads `σ̂_*(0)|a_0| ≤ |a_0|`.
- **Status:** M09 §5 item 1 (`proposition5_1_even` for all `m`); rv4.
- **TeX change:** none (printed text correct).

### N-21 (G) — "By definition of `β_j(R)`" is a change of variables
- **Printed** (l. 675): "`By definition of $\beta_j(R)$,`"; (l. 677): "`\beta_j(R) =\frac{1}{2\pi}\int_0^{2\pi} e^{2ijt}`"
- **Correct:** the first equality is the substitution `s = 2t` in (1.2), which gives an integral over `[0, 4π]`,
  followed by `2π`-periodicity: the same computation as (5.3), not the definition.
- **Status:** M09 §5 item 5 (`beta_eq_fourierCoeffR_sigmaOdd` via `integral_comp_two_mul_of_periodic`); rv4.
- **TeX change:** l. 675: after `By definition of $\beta_j(R)$,` insert `after the change of variables $t \mapsto 2t$ and by periodicity (as in \eqref{eq:prop_conjugate_reciprocal_T_L1}),`

### N-22 (S) — `σ̂_n(k) = 0` for even `k` from the shift formula
- **Printed** (l. 689): "`We claim $\widehat{\sigma}_n(k) = 0$ when $k$ is even.`"
- **Correct:** the paper's computation (l. 690–695) is correct, and valid for every `k ∈ ℤ` (rv6).  A one-line
  alternative: `\widehat{σ(·+π)}(k) = e^{ikπ} σ̂(k)` and `σ_n(· + π) = −σ_n` give `(1 + (−1)^k) σ̂_n(k) = 0`; this
  needs only `n` odd (no hypothesis on `R`).
- **Status:** M09 §5 item 6 (`fourierCoeffR_sigmaOdd_of_even`); rv4; rv6.
- **TeX change:** none (printed text correct).

### N-23 (S) — Proposition 5.1: "nonzero" is not needed
- **Printed** (l. 601): "`be a nonzero  polynomial satisfying $\beta_j(R)\ge 0$ for $0\le j\le n$.`"
- **Correct:** with `ph 0 = 0`, `R = 0` has all weights `0` and the claim is trivial; and "degree at most `n`" for
  `p` is part of Definition 3.1 (it follows from `p* = p`).
- **Status:** M09 §5 item 8; rv4.
- **TeX change:** none (printed text correct).

---

## 6. Arbitrary complex polynomials (l. 720–874)

The right derivative in the proof of Theorem 1.1 (l. 851–859) is discussed in N-04.

### N-24 (S) — Lemma 6.1 from the equality case of Lemma B.4
- **Printed** (l. 737): "`so multiplying $Q_\theta(e^{it})$ by $e^{-int/2}$,`"
- **Correct:** with `a = p(e^{it})` and `b = e^{−int} p(e^{it})` (so `|a| = |b|`), `|Q_θ(e^{it})| = |a + e^{iθ} b̄|/2`, and
  the equality case of Lemma B.4 gives `(2π)⁻¹ ∫ |Q_θ(e^{it})| dθ = (1/2)(2/π)(2|p(e^{it})|)`.  This avoids the
  half-integer power `e^{−int/2}` and the argument `α`.
- **Status:** M10 §5 item 1 (`integral_norm_eval_Qθ_circle`); rv4.
- **TeX change:** none (formalization only).

### N-25 (G, minor) — Lemma 6.1: Fubini's theorem
- **Printed** (l. 753): "`Finally, integrating over $t$ and by Fubini's theorem, we conclude`"
- **Correct:** Fubini applies because `(θ, t) ↦ |Q_θ(e^{it})|` is continuous on `[0, 2π]²`; this also shows that
  `θ ↦ ‖Q_θ‖_{L¹}` is continuous.
- **Status:** M10 §5 item 2 (`integral_integral_norm_eval_Qθ_swap`); rv4 (mild gap).
- **TeX change:** l. 753: after `…integrating over $t$ and by Fubini's theorem` insert `(the function $(\theta,t)\mapsto|Q_\theta(e^{it})|$ is continuous on $[0,2\pi]^2$; in particular, $\theta\mapsto\norm{Q_\theta}_{L^1}$ is continuous)`

### N-26 (G) — Proposition 6.2: integrability of `θ ↦ ‖Q_θ‖_{L¹}`
- **Printed** (l. 823): "`Integrating over $\theta$ and using \eqref{eq:beta_sum_estimate},`"
- **Correct:** integrating the inequality of l. 816–822 over `θ` needs the measurability (integrability) of
  `θ ↦ ‖Q_θ‖_{L¹}`; its continuity is only shown later, in the proof of Corollary 1.2 (l. 1538–1550).  It follows
  from N-25.
- **Status:** M10 §5 item 3 (`continuous_l1Norm_Qθ`); rv4.
- **TeX change:** l. 823: after `Integrating over $\theta$` insert `(both sides are continuous in $\theta$; see the proof of Lemma \ref{lem:Q_theta})`

---

## 7. The Dirichlet kernel (l. 876–1616)

### N-27 (G) — Lemma 7.1: the geometric sum
- **Printed** (l. 928): "`Therefore, since $(-e^{ix})^N=-1$,`"; (l. 933): "`\left(\frac{2}{1+e^{ix}}\right)`"
- **Correct:** two facts are used silently.  (a) `(−e^{ix})^N = (−1)^N e^{2πiq} = (−1)^{n+1}(−1)^n = −1`, because
  `2q = 2j − n ≡ n (mod 2)`.  (b) The geometric sum formula needs `e^{ix} ≠ −1`; this holds because
  `|x| = 2π|j − n/2|/(n + 1) ≤ πn/(n + 1) < π` (the only use of `0 ≤ j ≤ n`), and the same bound gives
  `cos(x/2) ≠ 0` in the last step (l. 934).
- **Status:** M11 N11-1 (`neg_exp_pow_eq_neg_one`, `integral_exp_mul_sign_sin_of_ne`); rv6.
- **TeX change:** l. 928: after `Therefore, since $(-e^{ix})^N=-1$` insert `(as $(-e^{ix})^N = (-1)^N e^{2\pi i q} = (-1)^{N+2q} = -1$, since $2q = 2j-n$ and $N = n+1$) and $e^{ix} \ne -1$ (as $|x| \le \pi n/(n+1) < \pi$, which also gives $\cos(x/2) \ne 0$ below)`

### N-28 (S, optional) — Lemma 7.1 holds for every `j ∈ ℕ`
- **Printed** (l. 884): "`Let $D_n(z)=\sum_{j=0}^n z^j$. Then, for $0\le j\le n$,`"
- **Correct:** the closed formula holds for every `j ≥ 0`: `e^{ix} ≠ −1` and `cos(x/2) ≠ 0` also hold for `j > n`,
  because `2j − n` and `(n + 1)(2k + 1)` have different parities.  Not needed.
- **Status:** M11 N11-3; rv6 (confirmed numerically and by the parity argument; low value).
- **TeX change:** none (printed text correct).

### N-29 (T) — Lemma 7.3: `ρ > 0`
- **Printed** (l. 1021–1023): "`Choose $\rho$ such that`" … "`\norm{T_d(\eta)} <\rho<1.`"
- **Correct:** the scaling by `1/ρ` (l. 1027) needs `ρ > 0`; this is automatic since `‖T_d(η)‖ ≥ 0` (and
  `‖T_d(η)‖ = 0` is possible, for `η = 0`).
- **Status:** M12 N12-2; rv5.
- **TeX change:** l. 1021: after `…that $\norm{T_d(\eta)} < 1$. Choose $\rho$` insert `(necessarily $\rho>0$)`

### N-30 (G) — Lemma 7.3: the existence of `M_ρ < 1`
- **Printed** (l. 1042): "`Since $|B_\rho(z)|\le\rho<1$, there exists a constant $M_\rho<1$ such that`"
- **Correct:** `w ↦ |Re (4/π) arctan w|` is continuous on the compact disc `|w| ≤ ρ` and `< 1` at each point
  (Lemma B.1), so its maximum `M_ρ` is `< 1`.  Explicitly, `Re arctan w = ½ arctan(2 Re w/(1 − |w|²))` for
  `|w| < 1`, which gives `M_ρ = (4/π) arctan ρ`; this value is recorded here only (not needed for the proof, and not
  added to the corrected paper, which keeps "a constant `M_ρ < 1`").
- **Why:** the existence of `M_ρ` is asserted without argument.
- **Status:** M05 N05-5 (from rv3; `exists_abs_re_arctan_le`); M12 N12-1; rv3; rv5.
- **TeX change:** l. 1042: after `Since $|B_\rho(z)|\le\rho<1$,` insert `and since $w \mapsto \abs{\Re \frac{4}{\pi}\arctan w}$ is continuous and $<1$ on the compact disc $\{|w| \le \rho\}$,`

### N-31 (S) — Corollary 4.7 and Lemma 7.3 share one estimate
- **Printed** (l. 1057): "`Repeating the Fourier orthogonality argument in the proof of Corollary \ref{cor:real_strip}, by \eqref{eq:T_Ur_integral},`"
- **Correct:** the two "pair with `U_r`, let `r ↑ 1`" arguments (l. 559–583 and l. 1053–1068) are one statement: if
  `H` is analytic on `𝔻` with `|Re H| ≤ M` and has the Taylor coefficients `μ, 2q_1, …, 2q_d`, then
  `σ̂(0)|ξ₀| + 2∑ σ̂(k)|ξ_k| ≤ M ‖T‖_{L¹}` (`M = 1`, resp. `M = M_ρ`).
- **Status:** M08 N08-12; M12 N12-4 (`weighted_sum_le_of_abs_re_le`); rv5.
- **TeX change:** none (printed text correct).

### N-32 (S) — Lemma 7.4 holds for `0 ≤ x < π/2`
- **Printed** (l. 1082): "`Let $N\ge1$ and $0\le x<\pi/4$.`"
- **Correct:** `0 ≤ x < π/2` suffices: the proof only uses `c_r ≥ 0`, `c_1 > 0`, and `c_r > 0` for `x > 0` (N-33).
- **Status:** C-8; M06 N06-3 (the pinned `lemma7_4` has `x < π/2`); rv3.
- **TeX change:** none (printed text correct).

### N-33 (G) — Lemma 7.4: the signs of the Taylor coefficients of `tan` at `x`
- **Printed** (l. 1114): "`Recall that if $x>0$, then $c_r>0$ for every $r$. If $x=0$, then $c_r>0$ for odd $r$ and $c_r=0$ for even $r$.`"
- **Correct:** no proof or reference is given, and `c_1 > 0` is also used implicitly (l. 1134, `c_1|u_k| < c_1 v_k`).
  Proof: `c_r = tan^{(r)}(x)/r! = S_r(tan x)/r!` with `S_0 = X`, `S_{r+1} = S_r'(1 + X²)` (called `S_r` because `P_r`
  is the Poisson kernel in §4).  By induction, `S_r` has
  nonnegative coefficients, positive exactly in the degrees `i ≤ r + 1` with `i ≡ r + 1 (mod 2)`.  For
  `0 < x < π/2`, `S_r(tan x) ≥ r! tan^{r+1} x > 0`; for `x = 0`, `S_r(0)` is the constant coefficient, positive iff `r`
  is odd; and `c_1 = 1 + tan² x > 0`.
- **Status:** M06 N06-2 (`coeff_tanPoly_*`, `tanCoeff_pos`, `tanCoeff_zero_even`, `tanCoeff_zero_odd_pos`,
  `tanCoeff_one_pos`); rv3.
- **TeX change:** l. 1114: after `…$c_r>0$ for odd $r$ and $c_r=0$ for even $r$.` insert `Indeed, $c_r = S_r(\tan x)/r!$, where $S_0(X)=X$ and $S_{r+1} = S_r'\,(1+X^2)$, so that $\frac{d^r}{du^r}\tan u = S_r(\tan u)$; by induction on $r$, the coefficient of $X^i$ in $S_r$ is positive if $i \le r+1$ and $i \equiv r+1 \pmod 2$, and zero otherwise. Since $\tan x > 0$ for $0 < x < \pi/2$, the claims follow; in particular $c_1 = 1 + \tan^2 x > 0$, which is used below.`

### N-34 (T) — "Tayor"
- **Printed** (l. 1142): "`Since the Tayor expansion for $\tan$ when $x=0$ contains only odd powers`"
- **Correct:** "Taylor".
- **Status:** added while compiling.
- **TeX change:** l. 1142: `Since the Tayor expansion` → `Since the Taylor expansion`

### N-35 (G) — Lemmas 7.5 and 7.7: `α_k > 0` is not justified
- **Printed** (l. 1197): "`Since $\widehat{\sigma}_*(k) = \beta_{m+k}(D_{2m}) >0$, we have $\alpha_k > 0 $ for $0 \le k \le m$.`"; (l. 1430): "`Since $\alpha_k>0$ for every odd $1\le k\le n$, applying Lemma`"
- **Correct:** the positivity is needed to apply Lemma B.3 (`A_ij > 0`), and Lemma 4.6 only gives `α_k ≥ 0`.  It
  follows from the expansion (4.9) `α_k = ∑_{p≥1} t_p (π/4)^p [z^k] H_*^p`: `α_0 = tan(πσ̂(0)/4) > 0` when `σ̂(0) > 0`;
  for `1 ≤ k ≤ d` every term is `≥ 0` (the coefficients of `H_*` up to order `d` are `≥ 0`), and the term `p = 1`
  is `t_1 (π/4) · 2σ̂(k) = (π/2) σ̂(k) > 0`.  (The formalization expands at `y = πσ̂(0)/4`, where the linear term is
  `(1 + tan² y)(π/2) σ̂(k)`; N-65.)
- **Why:** the step is asserted without argument.
- **Status:** C-11; M06 N06-5 (`coeff_zero_tanJet`, `le_coeff_tanJet`); M08 N08-6 (`lemma4_6_pos`); M13 N13-2;
  rv3; rv5; rv6 (one entry for both lines).
- **TeX change:** 
  - l. 1197: after `we have $\alpha_k > 0 $ for $0 \le k \le m$` insert `: indeed, $\alpha_0 = \tan(\pi\widehat{\sigma}_*(0)/4) > 0$, and for $1 \le k \le m$ all terms of the expansion \eqref{eq:G_b_taylor_expansion} of $\alpha_k$ are nonnegative (see the proof of Lemma \ref{lem:construct_G_2}), while the term with $p=1$ equals $t_1\frac{\pi}{4}\, 2\widehat{\sigma}_*(k) = \frac{\pi}{2}\widehat{\sigma}_*(k) > 0$`
  - l. 1430: after `Since $\alpha_k>0$ for every odd $1\le k\le n$` insert `(indeed $\alpha_k \ge \frac{\pi}{2}\widehat{\sigma}_n(k) > 0$, as in the proof of Lemma \ref{lem:even_equality})`

### N-36 (G, minor) — Lemmas 7.5 and 7.7 apply Lemma 7.3 without checking `T ≠ 0`
- **Printed** (l. 1206): "`First, by Lemma \ref{lem:interpolation_equality} and the hypothesis \eqref{eq:T_norm_assumption}, we have $\norm{T_m(\eta)}=1$.`"; (l. 1423): "`By Lemma \ref{lem:interpolation_equality}, $\norm{T_n(\eta)}=1$.`"
- **Correct:** Lemma 7.3 requires a nonzero `T` (l. 995).  Here `T ≠ 0` because `|T(t)| = |p(e^{it})|`
  (resp. `|p(e^{2it})|`) and `p ≠ 0`.
- **Status:** M13 N13-1 (now `exists_realTrig_ne_zero_of_l1Norm_eq` in `Fourier.lean`); rv6.
- **TeX change:** 
  - l. 1206: after `First, by Lemma \ref{lem:interpolation_equality}` insert `(applicable since $T \ne 0$, as $|T(t)| = |p(e^{it})|$ and $p \ne 0$)`
  - l. 1423: after `By Lemma \ref{lem:interpolation_equality}` insert `(applicable since $T \ne 0$, as $|T(t)| = |p(e^{2it})|$ and $p \ne 0$)`

### N-37 (G, minor) — the shift formula needs periodicity, and (7.18) uses `k = 0`
- **Printed** (l. 1234): "`By a change of variables $u = t+ \theta$,`"; (l. 1236): "`= q_k, \qquad 1 \le k \le m.`"; (l. 1242): "`&= a_m \beta_m(D_{2m})`"; (l. 1455): "`By a change of variables $u = t+\tau$,`"
- **Correct:** `ĝ(k) = e^{ikθ} σ̂_*(k)` also uses the `2π`-periodicity of `σ_*` (resp. `σ_n`) to move `[θ, 2π + θ]`
  back to `[0, 2π]` (true: these are functions of `e^{it}`, resp. of `e^{2it}` times `e^{−int}`, `n` an integer).  The
  second line of (7.18) also uses `k = 0`, `(2π)⁻¹ ∫ g = σ̂_*(0) = β_m(D_{2m})`, while the shift formula is displayed
  only for `1 ≤ k ≤ m`; the same argument applies.
- **Status:** M01-2 (`fourierCoeffR_shift`, all `k ∈ ℤ`); rv1 (confirmed, extended to `k = 0`).
- **TeX change:** 
  - l. 1234: after `By a change of variables $u = t+ \theta$` insert `and the $2\pi$-periodicity of $\sigma_*$`
  - l. 1238: before `By Fourier orthogonality, and using $T(t) = …` insert `Similarly, $\widehat{g}(0) = \widehat{\sigma}_*(0) = \beta_m(D_{2m})$.`
  - l. 1455: after `By a change of variables $u = t+\tau$` insert `and the $2\pi$-periodicity of $\sigma_n$`

### N-38 (S) — Lemma 7.6: the lower bound does not use `c_{2j} = 0`
- **Printed** (l. 1341): "`For the reverse direction, since \eqref{eq:Mv} holds for any $x,y \in \C^{m+1}$, taking $y= 0$ yields`"
- **Correct:** `‖T_n(c)‖ ≥ ‖B‖ = ‖T_m(c_1, c_3, …, c_n)‖` holds for every `c`: `B` is the submatrix of `T_n(c)` with
  odd rows and even columns.  Only the upper bound uses the hypothesis.
- **Status:** M03 76-1 (`opNorm_toeplitz_odd_le`, no hypothesis); rv2.
- **TeX change:** none (printed text correct).

### N-39 (G, minor) — Lemma 7.7 applies Lemma 7.4 with `|η_k| = α_k` shown only for odd `k`
- **Printed** (l. 1446): "`Applying Lemma \ref{lem:phase_rigidity} with $x=0$, this implies that there exists $\tau \in \R$ such that`"
- **Correct:** Lemma 7.4 (with `N = n`) requires `|η_k| = α_k` for all `1 ≤ k ≤ n`, while (7.23) covers odd `k` only.
  For even `k` both sides vanish (`α_{2j} = 0`, l. 1403; `η_{2j} = 0`, l. 1413).
- **Status:** M13 N13-4; rv6.
- **TeX change:** l. 1446: before `Applying Lemma \ref{lem:phase_rigidity} with …` insert `Since $\eta_k = \alpha_k = 0$ for even $k$, \eqref{eq:odd_coefficient_equality} holds for all $1 \le k \le n$.`

### N-40 (S) — only the sign changes in `(0, π)` are needed
- **Printed** (l. 1469): "`Therefore, $\sigma_n(t)$ changes sign at the $2n$ distinct points`"
- **Correct:** the `n` sign changes `πj/(n + 1)`, `1 ≤ j ≤ n`, in `(0, π)` already give the `n` distinct zeros
  `e^{2i(πj/(n+1) − τ)}` of `p`; the other `n` give the same points again (l. 1478).
- **Status:** C-12; M13 N13-7; rv6.
- **TeX change:** none (printed text correct).

### N-41 (S) — Corollary 1.2: (7.29) also follows from (7.26)
- **Printed** (l. 1522): "`By the equality condition in Lemma \ref{lem:average_modulus},`"
- **Correct:** (7.29) `|a_j| = |a_{n−j}|` is used at l. 1557 ("By (7.29), `a_{n−j} ≠ 0` and `|−a_j/conj a_{n−j}| = 1`"),
  but there it also follows from (7.26) `|a_j| = 1`, so the equality case of Lemma B.4 is not needed.  The vanishing
  of `E` follows from the chain (7.28) alone.
- **Status:** C-2; M13 N13-8 (wording corrected by rv6); rv6.
- **TeX change:** none (printed text correct).

### N-42 (S) — Corollary 1.2: take `j = 0`
- **Printed** (l. 1557): "`Choose $j$ with $a_j\ne 0$.`"
- **Correct:** every `a_j` is unimodular, so `j = 0` will do; the contradiction at l. 1572 then reads
  `0 = Q_{θ₀}(0) = c D_n(0) = c ≠ 0` (no coefficient comparison).
- **Status:** M13 N13-9; rv6.
- **TeX change:** none (printed text correct).

### N-43 (T, minor) — Corollary 1.2, converse: the relevant fact is `|e^{iγ}| = 1`
- **Printed** (l. 1603): "`Since $|a_j|=1$ for every $j$, and by rotation invariance of the $L^1$ norm,`"
- **Correct:** `‖e^{iγ} D_n(e^{iτ} ·)‖_{L¹} = ‖D_n‖_{L¹}` follows from `|e^{iγ}| = 1` and the rotation invariance;
  `|a_j| = 1` only says that `p` is admissible.
- **Status:** M13 N13-10; rv6 (trivial, optional).
- **TeX change:** l. 1603: `Since $|a_j|=1$ for every $j$, and by rotation invariance` → `Then $|a_j|=1$ for every $j$, and since $|e^{i\gamma}|=1$, by rotation invariance`

---

## Appendix A. Proof of weight properties (l. 1619–1702)

### N-44 (T) — Appendix A: the restated Lemmas 2.1–2.3 are printed as "Lemma A.1–A.3"
- **Printed** (l. 43): "`\usepackage{thm-restate}`"; (l. 1624): "`\weightproperties*`"; (l. 1657): "`\weightsum*`"; (l. 1670): "`\firstvariation*`"
- **Correct:** in the PDF the three restatements in Appendix A are headed "Lemma A.1", "Lemma A.2", "Lemma A.3"
  (p. 24–25): `thm-restate` restores the value of the counter, but `\thetheorem` = `\thesection.\arabic{theorem}`
  is evaluated in the appendix, where `\thesection` is `A`.  They should read "Lemma 2.1", "2.2", "2.3", the numbers
  of Section 2 and of every reference; there is no other Lemma A.1–A.3.
- **Why:** build of the snapshot.
- **Status:** added while compiling.
- **TeX change:** `\thesection` is set to `2` around each of the three restatements and restored right after it, so
  that the proofs, and the equation (A.1) in the proof of Lemma 2.3, keep the numbering of Appendix A.  In the red
  version the three changes are shown by a single note "Renumbered: … printed as Lemmas A.1–A.3" (key `red` of
  `fixed/changes.py`), so that the N-05 change in the restated Lemma 2.3 stays visible.  
  - l. 1624 (block): `\weightproperties*` → `\gdef\thesection{2}% the restated Lemmas 2.1--2.3 keep their numbers⏎\weightproperties*⏎\gdef\thesection{\Alph{section}}`
  - l. 1657 (block): `\weightsum*` → `\gdef\thesection{2}\weightsum*⏎\gdef\thesection{\Alph{section}}`
  - l. 1670 (block): `\firstvariation*` → `\gdef\thesection{2}\firstvariation*⏎\gdef\thesection{\Alph{section}}`

### N-45 (S) — Lemma 2.1 (1): one substitution, no periodicity
- **Printed** (l. 1628): "`By a change of variables and periodicity,`"
- **Correct:** the single substitution `t ↦ 2π − t` (`e^{i(2π−t)} = conj e^{it}`, `e^{−ij(2π−t)} = e^{ijt}`) suffices.
- **Status:** M02-1 (`integral_comp_two_pi_sub`); rv1.
- **TeX change:** none (printed text correct).

### N-46 (G, minor) — Lemma 2.3: dominated convergence for a continuous parameter
- **Printed** (l. 1696): "`By dominated convergence,`"
- **Correct:** dominated convergence is applied to the family `g_ε`, `ε → 0` (a continuous parameter); this is
  legitimate (along every sequence `ε_k → 0`, or the filter version), but not said.  The domination `|g_ε| ≤ 1`
  (l. 1684–1690) uses `|e^{ijt}| = 1`.
- **Status:** M02-6; rv1.
- **TeX change:** l. 1696: after `By dominated convergence` insert `(applied along an arbitrary sequence $\varepsilon_k \to 0$, $\varepsilon_k \ne 0$)`

---

## Appendix B. Auxiliary lemmas (l. 1706–1984)

### N-47 (G, minor) — Lemma B.1: the analyticity of `Φ⁻¹ = (4/π) arctan`
- **Printed** (l. 1767): "`Therefore, $\Phi:A \to \D$ is conformal with inverse $\Phi^{-1}(z) = \Psi(z) = \frac{4}{\pi}\arctan z$.`"
- **Correct:** the proof shows that `Φ` is analytic, maps `A` into `𝔻`, and is surjective and injective, but not that
  `Ψ` is analytic on `𝔻`, which "conformal with inverse" and its uses (Proposition 4.4, l. 512–515; Lemma 7.3,
  l. 1039–1042; N-16) need.  It follows from the printed `Ψ = (2/(πi)) log W`: `W = (1 + iz)/(1 − iz)` is analytic on
  `𝔻` with `Re W > 0` (l. 1756), and the principal `log` is analytic on the right half-plane.
- **Status:** M05 N05-1 (`differentiableAt_arctan`); rv3.
- **TeX change:** l. 1762: after `Thus $\Phi$ is surjective onto $\D$.` insert `Moreover, $\Psi$ is analytic on $\D$, since $W$ is analytic on $\D$ with $\Re W > 0$ and the principal branch of $\log$ is analytic on the half-plane $\{\Re \zeta > 0\}$.`

### N-48 (G) — Lemma B.1: injectivity
- **Printed** (l. 1765): "`This implies, $w_1 - w_2 = 4k$ for $k \in \Z$.`"
- **Correct:** if `cos a, cos b ≠ 0` and `tan a = tan b`, then `sin(a − b) = sin a cos b − cos a sin b = 0`, hence
  `a − b ∈ πℤ` because the complex zeros of `sin` are real; with `a = πw₁/4`, `b = πw₂/4` this gives
  `w₁ − w₂ ∈ 4ℤ`.
- **Why:** the step from equal tangents to congruence modulo `π` is not stated.
- **Status:** M05 N05-2; rv3.  (The formalization uses `arctan(tan w) = w` for `|Re w| < π/2`, Mathlib
  `Complex.arctan_tan`.)
- **TeX change:** l. 1765: after `This implies, $w_1 - w_2 = 4k$ for $k \in \Z$` insert `(indeed, $\sin(\pi(w_1-w_2)/4) = \sin(\pi w_1/4)\cos(\pi w_2/4) - \cos(\pi w_1/4)\sin(\pi w_2/4) = 0$, and all complex zeros of $\sin$ are integer multiples of $\pi$)`

### N-49 (S) — Lemma B.1: the zeros of `cos`
- **Printed** (l. 1725): "`The denominator vanishes when $w = 2 + 4k$ for $k \in \Z$`"
- **Correct:** this uses that all complex zeros of `cos` are real (`Complex.cos_eq_zero_iff`); correct but
  implicit.
- **Status:** M05 N05-3 (`cos_ne_zero_of_abs_re_lt`); rv3.
- **TeX change:** none (printed text correct).

### N-50 (S) — Lemma B.1: `|Φ| < 1` without division
- **Printed** (l. 1729): "`|\tan(u + iv)|^2 = \frac{\cosh(2v)- \cos(2u)}{\cosh(2v)+\cos(2u)}.`"
- **Correct:** the identity is equivalent to `|cos w|² − |sin w|² = cos(2 Re w)` (with `|cos w|² + |sin w|² =
  cosh(2 Im w)`); the formalization uses the latter, which needs no division.
- **Status:** M05 N05-4; rv3.
- **TeX change:** none (formalization only).

### N-51 (G) — Lemma B.2: why `A` is analytic
- **Printed** (l. 1801): "`We claim $A(z)$ is analytic near 0.`"; (l. 1804): "`|A(z)| \le \sum_{n=0}^\infty |c_n| \sum_{j=0}^{n-1} \rho^{n-1} = \sum_{n=0}^\infty n |c_n| \rho^{n-1} < \infty.`"
- **Correct:** the claim is true, but the display reads as if only the boundedness of `A` were shown.  The bound is
  termwise, `|c_n ∑_j (F₁ − α₀)^{n−1−j}(F₂ − α₀)^j| ≤ n|c_n|ρ^{n−1}` with `∑ n|c_n|ρ^{n−1} < ∞`; by the Weierstrass
  M-test the series converges uniformly near `0`, so `A` is analytic (uniform limit of analytic functions).
  (Boundedness alone would also suffice: `ψ(F₁) − ψ(F₂) = (F₁ − F₂)A = O(|z|^{d+1})`, and an analytic function that
  is `O(|z|^{d+1})` has vanishing Taylor coefficients up to order `d`.)
- **Why:** implicit step (C-9's "shown bounded, not analytic" was too strong, rv3).
- **Status:** C-9; M04 N04-1; rv3.  Formal route: N-64.
- **TeX change:** l. 1805: after `…n |c_n| \rho^{n-1} < \infty.⏎    \]` insert `Hence, by the Weierstrass $M$-test (the bound holds termwise), the series defining $A$ converges uniformly for $z$ near $0$, and $A$ is analytic near $0$ as a uniform limit of analytic functions.`

### N-52 (S) — Lemma B.3: "By the spectral theorem"
- **Printed** (l. 1858): "`By the spectral theorem,`"
- **Correct:** valid but terse: writing `y` in an orthonormal eigenbasis of `A*A`, `∑ λ_i |y_i|² = ‖Ay‖² =
  λ_max ∑ |y_i|²` forces `y` into the top eigenspace, i.e. `A*Ay = ‖A‖² y`.  The formalization uses the shorter
  `‖A*Ay − ‖A‖²y‖² = ‖A*Ay‖² − 2‖A‖²‖Ay‖² + ‖A‖⁴‖y‖² ≤ ‖A‖²(‖A‖²‖y‖² − ‖Ay‖²) = 0` (only `‖A*‖ = ‖A‖`).  The
  norm-attaining unit vector of l. 1840 exists by compactness.
- **Status:** C-10 (proposed as G; S per rv2); M03 B3-1 (`adjoint_apply_apply_eq_of_norm_apply_eq`,
  `exists_sum_norm_sq_eq_one_and_eq_opNorm`); rv2.
- **TeX change:** none (printed text correct).

### N-53 (S, optional) — Lemma B.3: positivity of `y` without the entries of `A*A`
- **Printed** (l. 1866): "`(A^*A)_{ij} =\sum_{k=0}^d \overline{A_{ki}}A_{kj} \ge A_{di}A_{dj}>0,`"
- **Correct:** equivalently, `(Ay)_d = ∑_j A_{dj} y_j > 0` and `(A*Ay)_i ≥ A_{di}(Ay)_d > 0`.
- **Status:** M03 B3-3; rv2 (optional).
- **TeX change:** none (printed text correct).

### N-54 (T) — Lemma B.4: a silent shift, and `θ` reused for `φ`
- **Printed** (l. 1899): "`Let $\phi = \theta + \gamma - \alpha$. Because we are integrating over $[0,2\pi]$, we can just consider $|x  + ye^{i\phi}|$.`"; (l. 1902): "`|x + ye^{i\theta}| &= |xe^{-i\theta/2} + y e^{i\theta / 2}| \\`"
- **Correct:** the step is the `2π`-periodicity (shift invariance) of the integrand, and (B.8)–(B.9) are written
  with the letter `θ` for `φ`.  (The formalization absorbs the shift into `cos((θ + ψ)/2)`, `ψ = arg(ā c)`.)
- **Status:** M10 §5 item 4; rv4.
- **TeX change:** l. 1899: after `we can just consider $|x  + ye^{i\phi}|$` insert `(the integrand is $2\pi$-periodic in $\phi$, so its integral over $\theta \in [0,2\pi]$ equals its integral over $\phi \in [0,2\pi]$; below we write $\theta$ again for $\phi$)`

### N-55 (G, minor) — Lemma B.4: from a pointwise to an integrated strict inequality
- **Printed** (l. 1913): "`When $x \ne y$, equality is not possible because $\sin^2(\theta/2) > 0$ for $\theta \in (0, 2\pi)$.`"
- **Correct:** passing from the pointwise strict inequality on `(0, 2π)` to a strict inequality of the integrals uses
  the continuity of both sides of (B.8).
- **Status:** M10 §5 item 5 (`integral_lt_integral_of_continuousOn_of_le_of_exists_lt`); rv4 (continuity part
  confirmed; the polar-coordinates part rejected, R-10).
- **TeX change:** l. 1913: before `Therefore, equality holds in …` insert `Since both sides of \eqref{eq:pointwise_ineq} are continuous in $\theta$, a strict inequality on $(0,2\pi)$ gives a strict inequality between the integrals in \eqref{eq:pointwise_integrate}.`

### N-56 (G, minor) — Lemma B.5: from "almost everywhere" to "everywhere"
- **Printed** (l. 1961): "`By continuity of $T$, we can pass from almost everywhere to every $t$`"
- **Correct:** this uses that nonempty open sets have positive Lebesgue measure (Mathlib
  `Measure.eqOn_open_of_ae_eq`).
- **Status:** M12 N12-6; rv5.
- **TeX change:** l. 1961: after `By continuity of $T$` insert `(and since nonempty open intervals have positive measure)`

---

## Bibliography and front matter

### N-57 (T) — five cited keys are missing from the bibliography
- **Printed** (l. 118): "`\cite{Shields1983}`"; (l. 122): "`\cite{Duren1970}`"; (l. 301): "`\cite{AglerMcCarthy2002}`"; (l. 314): "`\cite{sarason1967, AglerMcCarthy2002}`"; (l. 369): "`\cite{courtney_sarason}`"
- **Correct:** none of the five keys is in `references.bib` (the build prints "[?]" and warns about 6 undefined
  citations).  Added in `fixed/bib_additions.bib`:
  - J. Agler, J. E. McCarthy, *Pick Interpolation and Hilbert Function Spaces*, Graduate Studies in Mathematics
    44, AMS, Providence, RI, 2002;
  - D. Courtney, D. Sarason, A mini-max problem for self-adjoint Toeplitz matrices, *Math. Scand.* 110 (2012),
    no. 1, 82–98;
  - P. L. Duren, *Theory of `H^p` Spaces*, Pure and Applied Mathematics 38, Academic Press, New York–London, 1970;
  - D. Sarason, Generalized interpolation in `H^∞`, *Trans. Amer. Math. Soc.* 127 (1967), 179–203;
  - A. L. Shields, An analogue of a Hardy–Littlewood–Fejér inequality for upper triangular trace class operators,
    *Math. Z.* 182 (1983), 473–484.

  The data were checked against publisher, journal and library records; the sources and what could not be
  confirmed (the DOI and issue of Shields1983) are noted in the comment at the top of the file.  (`references.bib`
  also contains four entries that are never cited, `Yabuta1982`, `Klemes2011`, `bolotnikov`, `Fejer1911`;
  harmless, `amsplain` prints only cited entries.)
- **Status:** C-4; rv1; build log of the snapshot.
- **TeX change:** none in `main.tex`; the five entries are in `fixed/bib_additions.bib` (appended to `references.bib` by
  `fixed/patch.py`).

### N-58 (T) — empty Acknowledgments and AI Statement; no author
- **Printed** (l. 152): "`\subsection*{Acknowledgments}`"; (l. 154): "`\subsection*{AI Statement}`"; (l. 47–48): "`\title{A weighted $L^1$ lower bound for polynomials}`" … "`\date{November 30, 2026}`"
- **Correct:** the two sections are empty and the front matter has no `\author`; these are for the authors to fill.
- **Status:** C-5; rv1.
- **TeX change:** none (the authors' sections; left empty in the corrected version).

---

## Formalization divergences

### N-59 (D) — conventions of the formalization
- **Printed** (l. 377): "`Let $\sigma \in L^{\infty}(\T)$ be real-valued, satisfy $\norm{\sigma}_{L^\infty} \le 1$`"; (l. 193): "`Given a polynomial $p(z) = \sum_{j=0}^n a_j z^j$, write`"
- **Formalization** (`blueprint/README.md` §2): real functions on the circle are `σ : ℝ → ℝ`, measurable, with
  `|σ t| ≤ 1` everywhere, and circle integrals are interval integrals over `[0, 2π]` normalized by `(2π)⁻¹`
  (`2π`-periodicity is assumed only where shifts are used); polynomials are `p : ℂ[X]` with an explicit bound
  `p.natDegree ≤ n`, and `p*` is the total function `conjRecip n p`; the weights `beta R j` are complex-valued as in
  (1.2) (Lemma 2.1 proves them real) and "`β_j(R) ≥ 0`" is `0 ≤ beta R j` in `ComplexOrder`; Taylor coefficients
  are `iteratedDeriv k F 0 / k!`.
- **Status:** README §2; M01-5 (rejected as G, "at most D", rv1).
- **TeX change:** none (formalization only).

### N-60 (D) — `ph 0 = 0` everywhere; identities hold everywhere, not only a.e.
- **Printed** (l. 221): "`Define the \emph{phase} of a complex number $z$ as $\ph(z) = z/|z|$ for $z \ne 0$ and $\ph(0) = 0$.`"; (l. 80): "`\beta_j(R) = \frac{1}{2\pi} \int_0^{2\pi} e^{ijt} \frac{\overline{R(e^{it})}}{|R(e^{it})|} \, dt.`"
- **Formalization:** `R/|R|` in (1.2) is `ph ∘ R`.  The identities `z · conj(ph z) = |z|` and `|z| ph z = z` hold for all
  `z`, so integrands such as `R conj(R)/|R|` (l. 1665) equal `|R|` everywhere.  `R(e^{it})/|R(e^{it})| = e^{imt}σ_*(t)`
  (l. 274) and `s_n(e^{it}) = e^{int/2} sgn(sin(Nt/2))` on `(0, 2π)` ((7.2), l. 909) hold everywhere, since
  `ph 0 = 0 = sgn 0`; no a.e. reasoning is needed in M09.  The paper itself uses `ph(0) = 0` consistently at l. 543 and
  998 (`μ = 0` when `ξ₀ = 0`; rv5).
- **Status:** M01-4; M09 §2 and §5 item 4; M11 N11-4 (`ph_dirichlet_eval_circle`); rv1; rv4; rv5; rv6.
- **TeX change:** none (formalization only).

### N-61 (D) — Theorem 4.2 proved by the Schur algorithm
- **Printed** (l. 322): "`if and only if $\norm{T_d(c)} \le 1$.`"
- **Formalization:** induction on `d`, both directions together (M07, `theorem4_2`).  Ingredients: `toeplitz d` is a
  ring homomorphism from power series (`T_d(fg) = T_d(f)T_d(g)`); for `‖X‖ ≤ 1` and `|a| < 1` the Möbius transform
  `(X + a)(1 + āX)⁻¹` is a contraction, by `‖(1 + āX)u‖² − ‖(X + a)u‖² = (1 − |a|²)(‖u‖² − ‖Xu‖²)`;
  `‖T_{d+1}(0, c'_0, …, c'_d)‖ = ‖T_d(c')‖`; Schwarz's lemma and the maximum modulus principle.  If `|c_0| = 1` both
  sides force `c_k = 0` for `k ≥ 1`; if `|c_0| < 1`, `F ↦ (F − c_0)/(z(1 − c̄_0F))` and `G ↦ (zG + c_0)/(1 + c̄_0 zG)`
  move between levels `d + 1` and `d`.
- **Status:** C-1; M07 CF-1 and §0; README §4; rv2.
- **TeX change:** none (formalization only).

### N-62 (D) — the Schur class constrains `F` only on the disc
- **Printed** (l. 299): "`\mathcal{S} = \{F:\D \to \C \text{ analytic} : |F(z)| \le 1 \text{ for } z \in \D  \}.`"
- **Formalization:** `SchurClass F` for `F : ℂ → ℂ` constrains `F` only on `ball 0 1`; Taylor coefficients only
  depend on the germ at `0` (`taylorCoeff_congr`).
- **Status:** M07 CF-2; rv2.
- **TeX change:** none (formalization only).

### N-63 (D) — `H_*` is the Herglotz integral
- **Printed** (l. 393–394): "`H_*(z) &= \widehat{\sigma}(0)`" … "`+ 2\sum_{k\ge 1}\widehat{\sigma}(k)z^k,`"; (l. 421): "`the series defining $H_*$ converges absolutely for $z \in \D$`"
- **Formalization:** `H_*(z) := (2π)⁻¹ ∫ σ(t) (e^{it} + z)/(e^{it} − z) dt` (`herglotz`).  It agrees with the series by
  the finite geometric expansion of the kernel, with remainder `≤ 2|z|^{d+1}/(1 − |z|)` (`herglotz_eq_add_remainder`,
  `norm_herglotz_sub_le`); analyticity by differentiation under the integral sign (`differentiableOn_herglotz`);
  `Re H_*` is the Poisson integral of `σ` by definition (N-13, N-14).  No infinite series is manipulated.
- **Status:** M08 N08-1; rv5.
- **TeX change:** none (formalization only).

### N-64 (D) — jets instead of the composition of power series
- **Printed** (l. 1221): "`truncating $H_*$ at degree $m$ does not change the first $m+1$ Taylor coefficients of $\Phi(H_*)$`"
- **Formalization:** "agrees to order `d`" is the big-O statement
  `HasJet F d c :⇔ F(z) − ∑_{k≤d} c_k z^k = O(z^{d+1})` at `0` (M04).  The jet of `ψ ∘ F` of order `d` is the finite sum
  `∑_{r≤d} ψ^{(r)}(F(0))/r! · (f − F(0))^r` (`HasJet.comp`), from Taylor's formula for `ψ` at `F(0)` with remainder.
  Lemma B.2 (N-51) and its uses (l. 517–526, 1047–1049, 1221–1225, 1442–1446) follow from this jet calculus; no power
  series is ever composed.
- **Status:** M04 N04-2; rv3.
- **TeX change:** none (formalization only).

### N-65 (D) — Lemma 4.6: `tan` expanded at the constant terms
- **Printed** (l. 458): "`Recall the Taylor expansion of $\tan$ near 0,`"; (l. 475): "`Therefore, by Cauchy's integral formula, we can compute the Taylor coefficients $\alpha_k$ and $\eta_k$ term by term.`"
- **Correct:** the paper's argument is complete: uniform convergence on `|z| ≤ r_0` is proved (l. 466–475), and
  termwise extraction of Taylor coefficients is Weierstrass's theorem.
- **Formalization:** `tan` is expanded at the real points `πμ/4` and `πσ̂(0)/4`.  For `k ≤ d` the coefficient is then the
  finite sum `∑_{r≤k} t_r(x) [z^k](f − x)^r`, and the domination uses `|t_r(πμ/4)| ≤ t_r(πσ̂(0)/4)`
  (`t_r(x) = S_r(tan x)/r!` with `S_r` of nonnegative integer coefficients (`tanPoly r`), and `|tan(πμ/4)| ≤ tan(πσ̂(0)/4)` since
  `|μ| ≤ σ̂(0) ≤ 1`).
- **Status:** C-3 (proposed as G; S/D per rv3 and rv5); M06 N06-1 (`abs_tanCoeff_le`); M08 N08-5
  (`exists_hasJet_tan_majorant`); rv3; rv5.
- **TeX change:** none (formalization only).

### N-66 (D) — Corollary 4.7 and Lemma 7.3: Fourier coefficients of `H(re^{it})` by Cauchy's formula
- **Printed** (l. 554): "`Expanding the definitions using \eqref{eq:cor_real_strip_H},`"
- **Formalization:** the orthogonality `(2π)⁻¹ ∫ T σ = ξ₀ Re σ̂(0) + 2 ∑_{k≤d} Re(ξ_k conj σ̂(k))` is proved once for
  every integrable real `σ` (`integral_realTrig_mul`; it also covers the §3 sketch, l. 227–233, and (7.18), (7.25)).
  The Fourier coefficients of `t ↦ H(re^{it})` come from Cauchy's integral formula and Cauchy's theorem
  (`circleCoeff_eq_taylorCoeff`, `circleCoeff_neg_eq_zero`); the pairing is computed on `T · H` before taking real
  parts (`integral_realTrig_mul_circle`).  The tail of N-18 never appears.
- **Status:** M01-1 (route); M08 N08-9; rv1; rv5.
- **TeX change:** none (formalization only).

### N-67 (D) — Lemma 7.4 by induction after a rotation
- **Printed** (l. 1144): "`all nonzero terms contributing to $\eta_k$ must have the same argument`"
- **Correct:** the paper's argument (compositions `j_1 + … + j_r = k`, equality in the triangle inequality) is correct:
  `c_1 u_k` and `c_k u_1^k` are both nonzero when `v_k > 0` (rv3).
- **Formalization:** rotate so that `u_1 = v_1 > 0` (`PowerSeries.rescale`), then induct on `k`: `η_k = c_1u_k + ρ_k`,
  where `ρ_k` depends only on `u_1, …, u_{k−1}` (hence equals its value at `v`, `ρ_k ≥ c_k v_1^k`), and
  `|c_1 u_k + ρ_k| = c_1 v_k + ρ_k` with `ρ_k > 0` forces `u_k = v_k`.
- **Status:** M06 N06-4 (`phase_rigidity_aux`, `phase_rigidity_series`); rv3.
- **TeX change:** none (formalization only).

### N-68 (D) — Lemma 7.5: the WLOG `a_m > 0` via an auxiliary lemma
- **Printed** (l. 1215): "`By replacing $p$ by $-p$ if necessary`"
- **Correct:** the paper's WLOG is valid as written: for `−p`, `μ` and all `q_k` change sign, so `b ↦ −b` (`tan` is
  odd) and `|η_k|` is unchanged.
- **Formalization:** proves `lemma7_5_of_pos` (with `a_m > 0`) and applies it to `p` or `−p`.
- **Status:** M13 N13-5 (reworded per rv6); rv6.
- **TeX change:** none (formalization only).

### N-69 (D) — Lemma 7.6 without the permutation
- **Printed** (l. 1283): "`Reorder the rows and columns of $T_n(c)$ so that all the even indices precede the odd indices`"
- **Formalization:** no row/column permutation and no block matrix `M`; it works with `ℕ`-indexed vectors (`tconv`)
  and splits the sums by parity (`sum_range_two_mul`, `tconv_two_mul_add_one`, `tconv_two_mul_add_two`).
- **Status:** M03 76-2; rv2.
- **TeX change:** none (formalization only).

### N-70 (D) — Lemma 7.7: oddness of `H_*`, `G` and `b`
- **Printed** (l. 1403): "`Since $H_*$ is odd, $G=\Phi(H_*)$ is also odd, and therefore $\alpha_{2j}=0$ for $j\ge 0$.`"
- **Correct:** justified in the paper: l. 689 claims `σ̂_n(k) = 0` for every even `k`, and the computation of
  l. 690–695 is valid for every `k ∈ ℤ` (only the display (5.7) restricts to `0 ≤ k ≤ n`).
- **Formalization:** `H_*(−z) = −H_*(z)` directly from `σ_n(t + π) = −σ_n(t)` by the substitution `t ↦ t + π` in the
  Herglotz integral (`herglotz_neg`); `α_{2j} = 0` from `f^{(k)}(0) = 0` for odd `f` and even `k`
  (`taylorCoeff_eq_zero_of_odd`); the same for `η_{2j} = 0` (l. 1413).  On the jet level: if `w` has no even
  coefficients up to `d`, neither has `tanJet d 0 w` (`tanJet_odd`).
- **Status:** M13 N13-3 (proposed as G; D per rv6); M06 N06-6 (S); rv3; rv6.
- **TeX change:** none (formalization only).

### N-71 (D) — Lemmas 7.5 and 7.7: the last step by counting `n + 1` common points
- **Printed** (l. 1261): "`Since $p$ is nonzero and has degree at most $2m$, we conclude that`"
- **Correct:** standard: a nonzero polynomial of degree `≤ n` with `n` prescribed distinct zeros `z_j` is
  `c ∏(z − z_j)`, and `D_n(e^{iθ}z) = e^{inθ} ∏(z − z_j)`.
- **Formalization:** with `c = p(e^{−iθ})/(n + 1)`, the polynomials `p` and `c D_n(e^{iθ} ·)` agree at `e^{−iθ}` and at the
  `n` zeros, hence coincide (degree `≤ n`).
- **Status:** M13 (overview; N13-6 rejected as G, kept as optional D by rv6); rv6.
- **TeX change:** none (formalization only).

### N-72 (D) — Lemma 7.1: a division-free identity for `D_n` on the circle
- **Printed** (l. 905): "`D_n(e^{it}) = \frac{e^{iNt}-1}{e^{it}-1} = e^{int/2}\frac{\sin(Nt/2)}{\sin(t/2)}.`"
- **Formalization:** uses `D_n(e^{it}) sin(t/2) = e^{int/2} sin(Nt/2)`, valid for every `t`
  (`dirichlet_eval_circle_mul_sin`), instead of the quotient on `(0, 2π)`.
- **Status:** M11 N11-2 (rv6: a route choice, not a paper issue; filed as D).
- **TeX change:** none (formalization only).

### N-73 (D) — Lemma B.5 for periodic functions on `ℝ`
- **Printed** (l. 1917): "`Let $T$ be a real-valued continuous function on $\T$, and let $g \in L^{\infty}(\T)$ be real-valued and satisfy $\norm{g}_{L^{\infty}} \le 1$.`"
- **Formalization:** `T`, `g` are `2π`-periodic functions on `ℝ`, the integrals are over `[0, 2π]` (unnormalized on
  both sides), and `Tg = |T|` holds a.e. on `ℝ`: it is first obtained on `(0, 2π]` and transported by periodicity
  (`(0, 2π]` is a fundamental domain of `2πℤ`, Mathlib `isAddFundamentalDomain_Ioc`).  The jump hypotheses are a.e.
  on the one-sided intervals, as printed.
- **Status:** M12 N12-5; rv5.
- **TeX change:** none (formalization only).

### N-74 (D) — Corollary 1.2: `E ≡ 0` on all of `ℝ`
- **Printed** (l. 1553–1554): "`E(\theta)=0 \qquad`" … "`\text{for every }\theta\in[0,2\pi].`"
- **Correct:** the paper is right: it picks `θ₀ ∈ [0, 2π)` and has `E = 0` on `[0, 2π]`.
- **Formalization:** proves `E ≡ 0` on `ℝ`, using that `E` is `2π`-periodic (`Q_{θ+2π} = −Q_θ`;
  `l1Norm_Qθ_eq_weightedCoeff_of_eq`), so that `θ₀ = arg(−a_0/conj a_n) ∈ (−π, π]` need not be reduced to `[0, 2π)`.
- **Status:** M10 §5 item 7 (proposed as S; D per rv4); rv4; rv6.
- **TeX change:** none (formalization only).

## Additions after the quality pass

The final quality pass (`blueprint/QUALITY_PASS.md`, check Q3) tested every hypothesis of every theorem.  Its
findings about the paper's own statements are recorded here; the frozen main statements keep the paper's
hypotheses (Q3 `declined` for them), so these entries change nothing in the Lean statements of the main results.

### N-75 (S) — Lemma 2.1 (2): real coefficients are not needed
- **Printed** (l. 1637–1648): the symmetry `β_{n−j}(R) = β_j(R)` is derived from `e^{int} conj(R(e^{it})) = R(e^{it})`,
  which uses real coefficients, and then from `β_j ∈ ℝ`.
- **Correct:** palindromy `b_j = b_{n−j}` alone suffices: `R(e^{−it}) = e^{−int} R(e^{it})`, and the substitution
  `t ↦ 2π − t` turns the integrand of `β_{n−j}` into that of `β_j`.
- **Status:** quality pass Q3 (the hypothesis `hR` of `lemma2_1_symm` is derivable; kept, the statement is frozen).
- **TeX change:** none (printed text correct).

### N-76 (S) — Lemma 7.5: `m ≥ 1` is not needed
- **Printed** (l. 1162): "`Let $n=2m\ge 2$`".
- **Correct:** for `n = 0` a nonzero conjugate reciprocal `p` is a nonzero real constant, i.e. `c D_0`; the lemma
  holds for all `m ≥ 0` (the paper only uses `n ≥ 1`).
- **Status:** quality pass Q3 (`hm` of `lemma7_5` derivable; kept, frozen).
- **TeX change:** none (printed text correct).

### N-77 (S) — Proposition 5.1, Lemmas 7.5 and 7.7: the degree bound follows from `p* = p`
- **Printed** (l. 602, 1166, 1365): "`p(z)=\sum_{j=0}^n a_jz^j$ is conjugate reciprocal`".
- **Correct:** with `p*` taken relative to `n` (Definition 3.1), `p* = p` already forces `deg p ≤ n`.
- **Status:** extends N-23 to Lemmas 7.5 and 7.7; quality pass Q3 (`hp` dropped from ten helpers, kept in the frozen
  main statements).
- **TeX change:** none (Definition 3.1 includes the degree bound).

## Implementation log (changes after the freeze)

No main statement changed after the freeze (tag `scaffold-reviewed`).  The quality pass removed two Mathlib
duplicates and nine project duplicates, moved one helper, and dropped derivable hypotheses from thirteen helpers;
all 24 changes are listed with their reasons in `scripts/check_statements.py` (`APPROVED`) and in
`blueprint/QUALITY_PASS.md`.  `lake comparator` accepts the 30 main results after the pass.

---

## Rejected candidates

| Id | Candidate | Reason |
|---|---|---|
| R-01 | M01-3: l. 1073, `T ≠ 0 ⇒ ‖T‖_{L¹} > 0` | standard (rv1); formalized by `integral_abs_realTrig_pos` |
| R-02 | M01-5 (G): `deg p ≤ n` in §6 and Corollary 1.2 | part of Definition 3.1, l. 192–198 (rv1); at most D, see N-59 |
| R-03 | M02-7: l. 1651–1654, the integral "`= 1`" | for `R ≠ 0` the integrand has modulus `1` off a finite set, so the integral is exactly `1` (rv1) |
| R-04 | M03 B3-2: existence of a norm-attaining unit vector, l. 1840 | standard in finite dimension (rv2); kept as a remark in N-52 |
| R-05 | M03 43-2: `‖\|x\|‖ = ‖x‖`, l. 360 | standard (rv2) |
| R-06 | M03 73-1: homogeneity of the operator norm, l. 1027 | exactly what the paper uses (rv2) |
| R-07 | M07 CF-4: the scaling by `ρ` in Lemma 7.3 | fully justified in the paper (rv2); only `ρ > 0` is implicit, N-29 |
| R-08 | M07 CF-5: the form of Mathlib's Schwarz lemma | not about the paper (rv2); moved to the M07 implementation notes |
| R-09 | M04 N04-3: `α₀ = F₁(0) = F₂(0)`, l. 1776 | consistent with the hypothesis (rv3) |
| R-10 | M10 §5 item 5, polar-coordinates part: `a = x e^{iα}` with `x = 0` | legitimate for arbitrary `α` (rv4); the continuity part is N-55 |
| R-11 | M13 N13-3 as G: "`H_*` is odd", l. 1403 | justified by l. 689–695 for every `k ∈ ℤ` (rv6); kept as D, N-70 |
| R-12 | M13 N13-6 as G: the last step of Lemmas 7.5, 7.7 | standard factorization (rv6); kept as D, N-71 |
| R-13 | M11 N11-2 as S: division-free Dirichlet identity | a proof-technique choice, not a paper issue (rv6); kept as D, N-72 |

**Reclassified or reworded, not rejected:** C-3 G → S/D (N-65; rv3, rv5); C-9's "shown bounded, not analytic" →
implicit M-test (N-51; rv3); C-10 G → S (N-52; rv2); M01-1 S → G (N-18; rv1); M10 §5 item 7 S → D (N-74; rv4); N13-5
reworded (N-68; rv6); N13-8's parenthetical corrected (N-41; rv6); M01-2 extended to `k = 0` (N-37; rv1).  N05-5 and
N05-6 were added by rv3 (N-30, N-16), N08-13 by rv5 (N-19); N-06, N-34 and N-44 were added while compiling.

## Checked, no issue

- l. 221, 543, 998: `ph(0) = 0` is used consistently (`μ = 0` when `ξ₀ = 0`) (rv5).
- l. 1206: the domination `|T(η)_{ij}| ≤ T(α)_{ij} ⇒ ‖T(η)‖ ≤ ‖T(α)‖` is proved in the paper at l. 346–362 (rv6).
- l. 1280–1302: `C_{rs} = c_{2(r−s)−1}` with negative indices for `r ≤ s` is covered by the convention `c_{i−j} = 0`
  for `i < j` of l. 1280 (rv2).
- l. 705–716 ((5.8), `V` with odd frequencies only) and l. 850–874 (proof of Theorem 1.1) (rv4); Lemmas 2.1–2.3 and
  B.6 with their proofs (l. 156–186, 1619–1702, 1969–1984), line by line (rv1); l. 876–1616 (rv6).
- Lemma 7.4: the hypothesis "if `x = 0`, `v_k = 0` for even `k`" is needed (`tan(z ∓ z²)` agree in `|η_k| = α_k` for
  `k ≤ 2` but `u_2 = −1 ≠ v_2 e^{2iθ}`) (rv3).

# Formalization notebook

**Source:** *A weighted `L¹` lower bound for polynomials* (manuscript dated November 30, 2026),
`literature/main.tex` (snapshot of 2026-12-04, sha256 `dd7cf49e…`, 1989 lines).  Line numbers are
TeX lines of the snapshot; page numbers refer to the PDF built from it (29 pages).

This notebook records what we noticed in the source while formalizing it: mistakes, gaps,
clarifications, simplifications and deliberate divergences of the formalization.

**Entry types:** **E** erratum (false as written); **G** gap, missing hypothesis or implicit
step; **T** typo or notational slip; **S** simplification or strengthening (the paper is right;
the formalization takes a shorter or more general route); **D** formalization divergence.

Each entry: *Printed* (quotation, TeX lines), *Correct* (correction or missing argument), *Why*
(justification), *Status* (who checked it; `Mxx` = blueprint module doc, `rvN` = referee report,
`I` = implementation).

## Candidates collected by the coordinator (to be verified)

- C-1 (G). Theorem 4.2 (Carathéodory–Fejér) is quoted without proof and used in both directions
  (Proposition 4.3; Lemma 7.3 after scaling; Lemmas 7.5 and 7.7).  The formalization proves it
  (Schur algorithm, M07).
- C-2 (S). In the proof of Corollary 1.2 (lines 1522–1525) `|a_j| = |a_{n-j}|` is deduced from the
  equality case of Lemma B.4, but it already follows from `|a_j| = 1` (line 1506).
- C-3 (G). Lemma 4.6 (lines 445–499) composes the Taylor series of `tan` at `0` with `H_*`, whose
  constant term `σ̂(0)` is not `0`; the term-by-term rearrangement needs justification
  (absolute convergence on `|z| ≤ r₀`), and the domination argument is cleaner around the
  constant term (expansion of `tan` at `πμ/4` and `πσ̂(0)/4`).
- C-4 (T). Bibliography: `AglerMcCarthy2002`, `courtney_sarason`, `Duren1970`, `sarason1967`,
  `Shields1983` are cited but missing from `references.bib` (undefined citations in the build).
- C-5 (T). Empty "Acknowledgments" and "AI Statement" sections (lines 152–154) and no `\author`.
- C-6 (S). Corollary 4.7 holds without `σ̂(0) < 1`: if `σ̂(0) = 1` then `σ = 1` a.e., `σ̂(k) = 0`
  for `k ≠ 0` and the claim is `|ξ₀| = |T̂(0)| ≤ ‖T‖_{L¹}`.  Then Proposition 5.1 needs no separate
  treatment of `β_m(R) = 1` (lines 627–637).
- C-7 (S). Proposition 4.3: `φ_j ≥ 0` follows from `|c_j| ≤ φ_j`; Proposition 4.4: `0 ≤ σ̂(0)` and
  `σ̂(k) ≥ 0` follow from `|μ| ≤ σ̂(0)`, `|q_k| ≤ σ̂(k)`.
- C-8 (S). Lemma 7.4 only needs `0 ≤ x < π/2`; the proof is cleaner by induction on `k` after
  rotating `u_1` to `v_1`.
- C-9 (G). Lemma B.2 (lines 1771–1820): `A(z)` is shown bounded, not analytic; a Lipschitz
  estimate `|ψ(F₁) − ψ(F₂)| ≤ L|F₁ − F₂| = O(|z|^{d+1})` gives the claim directly.
- C-10 (G). Lemma B.3 (line 1858): "by the spectral theorem" — the maximizer `y` of `‖Ay‖` on the
  unit sphere satisfies `A*Ay = ‖A‖²y` by the computation
  `‖A*Ay − ‖A‖²y‖² ≤ ‖A‖²(‖A‖² − ‖Ay‖²) = 0`; not literally the spectral theorem.
- C-11 (G). Lemma 7.7 (line 1430): "`α_k > 0` for every odd `k ≤ n`" is not justified (it follows
  from the term `t_1 (π/4) 2σ̂_n(k) > 0` in the nonnegative expansion).  Same in Lemma 7.5
  (line 1197).
- C-12 (S). Lemma 7.7: only the sign changes in `(0, π)` are needed (they already give the `n`
  zeros).

## Entries

(to be filled from the module docs, reviews and implementation)

# Numbering: version of November 30 → version of December 7, 2026

The formalization was written against the manuscript dated November 30, 2026.  The version of December 7, 2026
reorders the material (the old §§4–6 are now §2, the old §7 is §3, the weights lemmas of the old §2 appear only in
Appendix A, the old Corollary 1.2 is now Theorem 1.2) and renumbers every statement and equation.  The Lean
declarations named after the paper's numbering were renamed accordingly; everything in this repository uses the
December 7 numbering, except the referee reports in `reviews/`, which are kept as written.

New in the December 7 version: Conjecture 1.1 (Littlewood's conjecture, a statement of the literature, not
formalized), equations (1.1) and (1.2).

## Statements and Lean names

| November 30 | December 7 | Lean name before | Lean name now (`WL1.…`) |
|---|---|---|---|
| Theorem 1.1 | Theorem 1.3 | `theorem1_1`, `theorem1_1_weighted`, `theorem1_1_eq` | `theorem1_3`, `theorem1_3_weighted`, `theorem1_3_eq` |
| Corollary 1.2 | Theorem 1.2 | `corollary1_2_eq_iff`, `corollary1_2_unique` | `theorem1_2_eq_iff`, `theorem1_2_unique` |
| Remark 1.3 | Remark 1.4 | — | — |
| Lemma 2.1 | Lemma A.1 | `lemma2_1_im`, `lemma2_1_symm`, `lemma2_1_norm_le` | `lemmaA_1_im`, `lemmaA_1_symm`, `lemmaA_1_norm_le` |
| Lemma 2.2 | Lemma A.2 | `lemma2_2` | `lemmaA_2` |
| Lemma 2.3 | Lemma A.3 | `lemma2_3` | `lemmaA_3` |
| Definition 3.1 (conjugate reciprocal) | unnumbered, §1 "Main ideas of the proof" | `conjRecip` | `conjRecip` |
| Definition 4.1 (Schur class) | Definition 2.1 | `SchurClass` | `SchurClass` |
| Theorem 4.2 (Carathéodory–Fejér) | Theorem 2.2 | `theorem4_2` | `theorem2_2` |
| Proposition 4.3 | Proposition 2.3 | `proposition4_3` | `proposition2_3` |
| Proposition 4.4 | Proposition 2.4 | `proposition4_4` | `proposition2_4` |
| Lemma 4.5 | Lemma 2.5 | `lemma4_5` | `lemma2_5` |
| Lemma 4.6 | Lemma 2.6 | `lemma4_6`, `lemma4_6_pos` | `lemma2_6`, `lemma2_6_pos` |
| Corollary 4.7 | Corollary 2.7 | `corollary4_7` | `corollary2_7` |
| Proposition 5.1 | Proposition 2.8 | `proposition5_1` | `proposition2_8` |
| Lemma 6.1 | Lemma 2.9 | `lemma6_1` | `lemma2_9` |
| Proposition 6.2 | Proposition 2.10 | `theorem1_1_weighted` | `theorem1_3_weighted` |
| Lemma 7.1 | Lemma 3.1 | `lemma7_1`, `lemma7_1_pos` | `lemma3_1`, `lemma3_1_pos` |
| Corollary 7.2 | Corollary 3.2 | `corollary7_2` | `corollary3_2` |
| Lemma 7.3 | Lemma 3.3 | `lemma7_3` | `lemma3_3` |
| Lemma 7.4 | Lemma 3.4 | `lemma7_4` | `lemma3_4` |
| Lemma 7.5 | Lemma 3.5 | `lemma7_5` | `lemma3_5` |
| Lemma 7.6 | Lemma 3.6 | `lemma7_6` | `lemma3_6` |
| Lemma 7.7 | Lemma 3.7 | `lemma7_7` | `lemma3_7` |
| Lemma B.1 (the map Φ) | no longer a numbered lemma: used without proof in §2.1.2, (2.5) | `lemmaB_1` | `strip_conformal` |
| Lemma B.2 | Lemma B.1 | `lemmaB_2` | `lemmaB_1` |
| Lemma B.3 | Lemma B.2 | `lemmaB_3` | `lemmaB_2` |
| Lemma B.4 | Lemma B.3 | `lemmaB_4` | `lemmaB_3` |
| Lemma B.5 | Lemma B.4 | `lemmaB_5` | `lemmaB_4` |
| Lemma B.6 | Lemma B.5 | `lemmaB_6` | `lemmaB_5` |

## Sections

| November 30 | December 7 |
|---|---|
| §1 Introduction | §1 Introduction |
| §2 The weights `β_j(R)` | the definitions (1.4), (1.5) are in §1; Lemmas A.1–A.3 only in Appendix A |
| §3 Proof outline for conjugate reciprocal polynomials | §1, unnumbered subsection "Main ideas of the proof" |
| §4 Constructing a bounded test function | §2.1 Construction of a bounded test function |
| §4.1 Reduction to analytic bounded functions on the disc | opening of §2.1 |
| §4.2 Analytic bounded functions on the disc | §2.1.1 |
| §4.3 Analytic functions with bounded real part | §2.1.2 |
| §5 Conjugate reciprocal polynomials | §2.2 |
| §6 Arbitrary complex polynomials | §2.3 |
| §7 The Dirichlet kernel (§7.1, §7.2) | §3 (§3.1, §3.2) |
| Appendix A, Appendix B | Appendix A, Appendix B |

## Equations

| November 30 | December 7 | | November 30 | December 7 |
|---|---|---|---|---|
| (1.1) | (1.4) | | (6.3) | (2.28) |
| (1.2) | (1.5) | | (7.1) | (3.1) |
| (1.3) | (1.6) | | (7.2) | (3.2) |
| (1.4) | (1.3) | | (7.3) | removed |
| (1.5) | (1.7) | | (7.4) | (3.3) |
| (3.1) | (1.8) | | (7.5) | (3.4) |
| (3.2) | (1.9) | | (7.6) | (3.5) |
| (3.3) | (1.10) | | (7.7) | (3.6) |
| (4.1) | (2.1) | | (7.8) | (3.7) |
| (4.2) | (2.2) | | (7.9) | (3.8) |
| (4.3) | (2.3) | | (7.10) | (3.9) |
| (4.4) | (2.4) | | (7.11) | (3.10) |
| (4.5) | (2.5) | | (7.12) | (3.11) |
| (4.6) | (2.6) | | (7.13) | (3.12) |
| (4.7) | (2.7) | | (7.14) | (3.13) |
| (4.8) | (2.8) | | (7.15) | (3.14) |
| (4.9) | (2.9) | | (7.16) | (3.15) |
| (4.10) | (2.10) | | (7.17) | (3.16) |
| (4.11) | (2.11) | | (7.18) | (3.17) |
| (4.12) | (2.12) | | (7.19) | (3.18) |
| (4.13) | (2.13) | | (7.20) | (3.19) |
| (4.14) | (2.14) | | (7.21) | (3.20) |
| (4.15) | (2.15) | | (7.22) | (3.21) |
| (4.16) | (2.16) | | (7.23) | (3.22) |
| (4.17) | (2.17) | | (7.24) | (3.23) |
| (5.1) | (2.18) | | (7.25) | (3.24) |
| (5.2) | (2.19) | | (7.26) | (3.25) |
| (5.3) | (2.20) | | (7.27) | (3.26) |
| (5.4) | (2.21) | | (7.28) | (3.27) |
| (5.5) | (2.22) | | (7.29) | (3.28) |
| (5.6) | (2.23) | | (7.30) | (3.29) |
| (5.7) | (2.24) | | (B.8) | removed |
| (5.8) | (2.25) | | (B.9) | removed |
| (6.1) | (2.26) | | (B.10) | (B.8) |
| (6.2) | (2.27) | | (B.11) | removed |

Equations (A.1) and (B.1)–(B.7) keep their numbers.  The removed equations belonged to proofs that the December 7
version shortens or omits (Lemmas 3.1, B.3 and B.4).  (3.3) → (1.10) and (7.21) → (3.20) are displays without a
TeX label.

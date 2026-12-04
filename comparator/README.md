# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs; Lean v4.36
ships it as `lake comparator`. For every theorem listed in `config.json` it checks that:
1. it is stated in `WL1Solution` exactly as in `WL1Challenge`, and every declaration used in the statements
   (here: the definitions of `WeightedL1/Defs.lean`) coincides;
2. it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. it is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../WL1Challenge.lean` | **The self-contained file with the main results.** It imports only `Mathlib`, contains every definition used in the statements (a verbatim copy of `WeightedL1/Defs.lean`), and states the 30 main theorems with `sorry`. Generated, do not edit. |
| `statements.lean` | The main-theorem statements (docstring, name, binders, statement), verbatim copies of the project declarations, proof `by sorry`. |
| `../scripts/make_challenge.py` | Regenerates `WL1Challenge.lean` and `config.json` from `Defs.lean` and `statements.lean`, after checking that every docstring + statement of `statements.lean` occurs verbatim in exactly one file of `WeightedL1/`. |
| `../WL1Solution.lean` | `import WeightedL1`: the project proves the theorems with the same names (namespace `WL1`). |
| `config.json` | The comparator configuration (30 theorems). |
| `axioms.txt` | `#print axioms` of the 30 theorems. |
| `last_run.log` | The log of the last run. |

## The 30 theorems

| Lean (`WL1.…`) | Paper |
|---|---|
| `theorem1_1`, `theorem1_1_weighted`, `theorem1_1_eq` | Theorem 1.1: the equivalence (1) ⟺ (2), the weighted inequality (1.3) (= Proposition 6.2), equality for `p = R` |
| `corollary7_2`, `corollary1_2_eq_iff`, `corollary1_2_unique` | Corollary 1.2 (= Corollary 7.2 for the inequality): the Dirichlet kernel minimizes `‖p‖_{L¹}` among `|a_j| ≥ 1`; equality iff `p(z) = e^{iγ}D_n(e^{iτ}z)`; uniqueness with `a_0 = a_1 = 1` |
| `lemma2_1_im`, `lemma2_1_symm`, `lemma2_1_norm_le`, `lemma2_2`, `lemma2_3` | Lemmas 2.1–2.3 (the weights `β_j(R)`) |
| `theorem4_2` | Theorem 4.2, Carathéodory–Fejér (cited in the paper, proved here by the Schur algorithm) |
| `proposition4_3`, `proposition4_4`, `corollary4_7` | Propositions 4.3, 4.4, Corollary 4.7 (stated without the unnecessary hypothesis `σ̂(0) < 1`) |
| `proposition5_1`, `lemma6_1` | Proposition 5.1 (conjugate reciprocal polynomials), Lemma 6.1 (averaging `Q_θ`) |
| `lemma7_1`, `lemma7_1_pos`, `lemma7_3`, `lemma7_4`, `lemma7_5`, `lemma7_6`, `lemma7_7` | Lemma 7.1 (weights of `D_n`, positivity), Lemmas 7.3–7.7 (rigidity, phase rigidity, equality cases, Toeplitz parity) |
| `lemmaB_1` … `lemmaB_6` | Appendix B: the strip map, compositions, the matrix equality lemma, the averaged modulus, sign-change rigidity, the derivative of the modulus |

## How to run

From the repository root (Lean `v4.36.0`, Mathlib `v4.36.0`):

```sh
lake exe cache get                     # prebuilt Mathlib
python3 scripts/make_challenge.py      # (re)generate WL1Challenge.lean and comparator/config.json
lake build WL1Challenge WL1Solution    # optional: warms the cache
lake comparator --config comparator/config.json
```

`lake comparator` builds and exports `WL1Challenge` and `WL1Solution` inside a `bwrap` sandbox (bubblewrap must
be installed) and runs the Lean kernel on the export. If `.lake/packages` is a symlink to a directory outside the
project (as in the development checkout, where it points to a shared prebuilt Mathlib), the symlink dangles
inside the sandbox; use `COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json`,
where `scripts/bwrap-pkgs` adds a read-only bind of the symlink target.

Expected final output (`last_run.log`):

```
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

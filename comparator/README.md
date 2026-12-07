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

Numbering of the paper's version of December 7, 2026 (the correspondence with the earlier numbering is in
`../blueprint/NUMBERING.md`). The order is that of `statements.lean`.

| Lean (`WL1.…`) | Paper |
|---|---|
| `theorem2_2` | Theorem 2.2, Carathéodory–Fejér (cited in the paper, proved here by the Schur algorithm) |
| `proposition2_3`, `proposition2_4`, `corollary2_7` | Propositions 2.3, 2.4 and Corollary 2.7 (§2.1, the bounded test function) |
| `proposition2_8` | Proposition 2.8 (§2.2, conjugate reciprocal polynomials) |
| `lemma2_9` | Lemma 2.9 (§2.3, averaging over `Q_θ`) |
| `theorem1_3`, `theorem1_3_weighted`, `theorem1_3_eq` | Theorem 1.3: the equivalence (1) ⟺ (2), the weighted inequality (1.6) (= Proposition 2.10), equality for `p = R` |
| `lemma3_1`, `lemma3_1_pos` | Lemma 3.1: the weights of `D_n` and their positivity |
| `corollary3_2`, `theorem1_2_eq_iff`, `theorem1_2_unique` | Theorem 1.2 (Corollary 3.2 is its inequality (1.3)): the Dirichlet kernel minimizes `‖p‖_{L¹}` among `|a_j| ≥ 1`; equality iff `p(z) = e^{iγ}D_n(e^{iτ}z)`; uniqueness with `a_0 = a_1 = 1` |
| `lemma3_3`, `lemma3_4`, `lemma3_5`, `lemma3_6`, `lemma3_7` | Lemmas 3.3–3.7 (rigidity, phase rigidity, even equality case, Toeplitz parity, odd equality case) |
| `lemmaA_1_im`, `lemmaA_1_symm`, `lemmaA_1_norm_le`, `lemmaA_2`, `lemmaA_3` | Lemmas A.1–A.3 (the weights `β_j(R)`; the paper omits the proof of Lemma A.1) |
| `strip_conformal` | the conformal equivalence `Φ(w) = tan(πw/4)` between the strip and the disc, (2.5), which the paper uses without proof in §2.1.2 |
| `lemmaB_1` … `lemmaB_5` | Lemmas B.1–B.5: compositions, the matrix equality lemma, the averaged modulus, sign-change rigidity, the derivative of the modulus (the paper gives no proof of B.3 and B.4) |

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

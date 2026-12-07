/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

*A weighted `L¹` lower bound for polynomials*, by J. Gómez-Serrano, J. Ortega-Cerdà and Z. Tamura
(version of December 7, 2026; statement, equation and page numbers are those of that version).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems.  It is copied verbatim into `WL1Challenge.lean` (the self-contained file
checked by `comparator`), so it must stay free of project imports.

Conventions (see `blueprint/README.md` §2):

* The circle is parametrized by `t ↦ exp (t * I)`, `t ∈ [0, 2π]`; all integrals over the circle
  are interval integrals `∫ t in (0 : ℝ)..2 * π`, normalized by `(2 * π)⁻¹`.
* A polynomial of degree at most `n` is a `p : ℂ[X]` with `p.natDegree ≤ n`; its coefficients are
  `p.coeff j`.  The degree bound `n` is an explicit parameter, because the conjugate reciprocal
  `p*` (§1, "Main ideas of the proof") depends on `n`, not on the degree of `p`.
* Real numbers inside `ℂ` are compared with the order `ComplexOrder`: `0 ≤ z` means that `z` is
  real and nonnegative.
* The phase `ph z = z / |z|` is `0` at `z = 0`; so `R / |R|` in (1.5) is `ph ∘ R`, defined
  everywhere (it differs from the paper's a.e.-defined quotient only on the finite zero set).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-- The phase `ph z = z / |z|` of a complex number, with `ph 0 = 0` (paper, §1). -/
def ph (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- The normalized `L¹` norm of a polynomial on the unit circle,
`‖p‖_{L¹} = (2π)⁻¹ ∫₀^{2π} |p(e^{it})| dt` (paper, §1). -/
def l1Norm (p : ℂ[X]) : ℝ :=
  (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖p.eval (exp (↑t * I))‖

/-- The weights (1.5): `β_j(R) = (2π)⁻¹ ∫₀^{2π} e^{ijt} conj(R(e^{it})) / |R(e^{it})| dt`. -/
def beta (R : ℂ[X]) (j : ℕ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, exp (↑j * ↑t * I) * conj (ph (R.eval (exp (↑t * I))))

/-- `R` is a reference polynomial of degree at most `n` as in (1.4): `R = ∑_{j=0}^n b_j z^j` is
nonzero, with real coefficients `b_j = b_{n-j} ≥ 0`. -/
structure IsRefPoly (n : ℕ) (R : ℂ[X]) : Prop where
  ne_zero : R ≠ 0
  natDegree_le : R.natDegree ≤ n
  coeff_nonneg : ∀ j, 0 ≤ R.coeff j
  coeff_symm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j

/-- The conjugate reciprocal `p*(z) = ∑_{j=0}^n conj(a_{n-j}) z^j` of `p = ∑_{j=0}^n a_j z^j`
relative to the degree bound `n` (§1, "Main ideas of the proof"). -/
def conjRecip (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (conj (p.coeff (n - j))) * X ^ j

/-- The Dirichlet kernel `D_n(z) = ∑_{j=0}^n z^j`. -/
def dirichlet (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), X ^ j

/-- The Fourier coefficient `σ̂(k) = (2π)⁻¹ ∫₀^{2π} σ(t) e^{-ikt} dt` of a real function. -/
def fourierCoeffR (σ : ℝ → ℝ) (k : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (σ t : ℂ) * exp (-(↑k * ↑t * I))

/-- The real trigonometric polynomial `T(t) = ξ₀ + 2 Re ∑_{k=1}^d ξ_k e^{ikt}` of (2.12). -/
def realTrig (d : ℕ) (ξ₀ : ℝ) (ξ : ℕ → ℂ) (t : ℝ) : ℝ :=
  ξ₀ + 2 * (∑ k ∈ Finset.Icc 1 d, ξ k * exp (↑k * ↑t * I)).re

/-- The Schur class `𝒮` (Definition 2.1): analytic self-maps of the closed unit disc defined on
the open unit disc `𝔻 = ball 0 1`. -/
def SchurClass (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ 1

/-- The `k`-th Taylor coefficient of `F` at `0`, `F^{(k)}(0) / k!`. -/
def taylorCoeff (F : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k F 0 / k.factorial

/-- The lower triangular Toeplitz matrix `T_d(c)` with entries `c_{i-j}` for `i ≥ j` and `0`
for `i < j`, `0 ≤ i, j ≤ d` (§2.1.1). -/
def toeplitz (d : ℕ) (c : ℕ → ℂ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i j => if (j : ℕ) ≤ i then c (i - j) else 0

/-- The operator norm of a square matrix acting on `ℂⁿ` with the Euclidean norm. -/
def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖

/-- The vertical strip `A = {w : |Re w| < 1}` of (2.5), §2.1.2. -/
def strip : Set ℂ := {w | |w.re| < 1}

end WL1

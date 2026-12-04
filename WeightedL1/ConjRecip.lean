/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Weights
public import WeightedL1.Herglotz

/-!
# M09. Conjugate reciprocal polynomials

The sign functions `σ_*`, `σ_n`, centred trigonometric polynomials and Proposition 5.1
(blueprint M09).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-- `σ_*(t) = sgn(e^{-imt} R(e^{it}))` of (4.2) (for `n = 2m`). -/
def sigmaEven (m : ℕ) (R : ℂ[X]) (t : ℝ) : ℝ :=
  Real.sign (exp (-(↑m * ↑t * I)) * R.eval (exp (↑t * I))).re

/-- `σ_n(t) = sgn(e^{-int} R(e^{2it}))` of (5.4). -/
def sigmaOdd (n : ℕ) (R : ℂ[X]) (t : ℝ) : ℝ :=
  Real.sign (exp (-(↑n * ↑t * I)) * R.eval (exp (2 * ↑t * I))).re


end WL1

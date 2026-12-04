/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Jets

/-!
# M06. Taylor coefficients of the tangent

The derivative polynomials of `tan`, positivity of Taylor coefficients, jet majorization (core of
Lemma 4.6) and Lemma 7.4 (blueprint M06).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-- The derivative polynomials of the tangent: `tanPoly 0 = X` and
`tanPoly (r + 1) = (tanPoly r)' * (1 + X ^ 2)`, so that `tan^{(r)} = tanPoly r ∘ tan`. -/
def tanPoly : ℕ → ℕ[X]
  | 0 => X
  | r + 1 => derivative (tanPoly r) * (1 + X ^ 2)

/-- The `r`-th Taylor coefficient of `tan` at the real point `x`: `tan^{(r)}(x) / r!`. -/
def tanCoeff (x : ℝ) (r : ℕ) : ℝ :=
  aeval (Real.tan x) (tanPoly r) / r.factorial


end WL1

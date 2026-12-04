/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.ConjRecip

/-!
# M10. Arbitrary complex polynomials

The conjugate reciprocal family `Q_θ`, Lemma 6.1, Lemma B.4, Proposition 6.2 and Theorem 1.1
(blueprint M10).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-- `Q_θ = (e^{-iθ/2} p + e^{iθ/2} p*) / 2` of (6.1). -/
def Qθ (n : ℕ) (p : ℂ[X]) (θ : ℝ) : ℂ[X] :=
  C (exp (-(↑θ / 2 * I)) / 2) * p + C (exp (↑θ / 2 * I) / 2) * conjRecip n p


end WL1

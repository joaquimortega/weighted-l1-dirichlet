/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Defs

/-!
# M04. Jets of functions at the origin

The relation `HasJet F d c` (`F = ∑_{k ≤ d} c_k z^k + O(z^{d+1})`), its calculus, Taylor
coefficients of analytic functions, Lemma B.2 (blueprint M04).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-- `F` agrees to order `d` at `0` with the polynomial `∑_{k ≤ d} c_k z^k`:
`F z - ∑_{k ≤ d} c_k z^k = O(z^{d+1})` as `z → 0`. -/
def HasJet (F : ℂ → ℂ) (d : ℕ) (c : ℕ → ℂ) : Prop :=
  (fun z => F z - ∑ k ∈ Finset.range (d + 1), c k * z ^ k) =O[𝓝 0] fun z => z ^ (d + 1)


end WL1

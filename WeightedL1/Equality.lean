/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Dirichlet
public import WeightedL1.Rigidity
public import WeightedL1.Equality.Common
public import WeightedL1.Equality.Even
public import WeightedL1.Equality.Odd
public import WeightedL1.Equality.Corollary

/-!
# M13. The equality cases

Lemmas 7.5 and 7.7 and Corollary 1.2 (blueprint M13).  The module is split into
`Equality/Common.lean` (shared tools), `Equality/Even.lean` (Lemma 7.5), `Equality/Odd.lean`
(Lemma 7.7) and `Equality/Corollary.lean` (Corollary 1.2).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1


end WL1

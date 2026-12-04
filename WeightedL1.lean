/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Defs
public import WeightedL1.Fourier
public import WeightedL1.Weights
public import WeightedL1.Toeplitz
public import WeightedL1.Jets
public import WeightedL1.Strip
public import WeightedL1.TanSeries
public import WeightedL1.CaratheodoryFejer
public import WeightedL1.Herglotz
public import WeightedL1.ConjRecip
public import WeightedL1.Arbitrary
public import WeightedL1.Dirichlet
public import WeightedL1.Rigidity
public import WeightedL1.Equality

/-!
# A weighted `L¹` lower bound for polynomials

Root file of the formalization: imports every module of the library.  The main results are
Theorem 1.1 (`WL1.theorem1_1`, `WL1.theorem1_1_weighted`, `WL1.theorem1_1_eq`) and Corollary 1.2
(`WL1.corollary7_2`, `WL1.corollary1_2_eq_iff`, `WL1.corollary1_2_unique`); the statement-level
definitions are in `WeightedL1.Defs`.
-/

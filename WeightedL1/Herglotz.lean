/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedL1.Fourier
public import WeightedL1.Jets
public import WeightedL1.Strip
public import WeightedL1.TanSeries
public import WeightedL1.CaratheodoryFejer

/-!
# M08. Analytic functions with bounded real part

The Herglotz integral `H_*` of `σ`, Fourier coefficients of analytic functions on circles,
Lemmas 4.5, 4.6, Proposition 4.4 and Corollary 4.7 (blueprint M08).
-/

@[expose] public noncomputable section

open Complex Polynomial Metric Real Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace WL1

/-- The Herglotz integral `H_*(z) = (2π)⁻¹ ∫₀^{2π} σ(t) (e^{it} + z) / (e^{it} - z) dt`, equal
on `𝔻` to `σ̂(0) + 2 ∑_{k ≥ 1} σ̂(k) z^k` of (4.6). -/
def herglotz (σ : ℝ → ℝ) (z : ℂ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (σ t : ℂ) * ((exp (↑t * I) + z) / (exp (↑t * I) - z))


end WL1

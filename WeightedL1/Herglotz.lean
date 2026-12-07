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
public import WeightedL1.Herglotz.Basic
public import WeightedL1.Herglotz.TanJet
public import WeightedL1.Herglotz.Circle
public import WeightedL1.Herglotz.BoundedRe

/-!
# M08. Analytic functions with bounded real part

The Herglotz integral `H_*` of `σ`, Fourier coefficients of analytic functions on circles,
Lemmas 2.5, 2.6, Proposition 2.4 and Corollary 2.7 (blueprint M08).

The module is split into four parts:

* `WeightedL1.Herglotz.Basic`: the definition `herglotz`, its expansion, jet, analyticity, the
  bound `|Re H_*| < 1`, `tan(π/4 · H_*) ∈ 𝒮` and Lemma 2.5;
* `WeightedL1.Herglotz.TanJet`: jet majorization for `tan`, Lemma 2.6 and its positivity and
  truncation companions;
* `WeightedL1.Herglotz.Circle`: Fourier coefficients of analytic functions on circles, the
  computation (2.17) and the phase choice (2.13);
* `WeightedL1.Herglotz.BoundedRe`: Proposition 2.4 and Corollary 2.7.
-/

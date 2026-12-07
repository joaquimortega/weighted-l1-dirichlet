/-! ### §2.1. Construction of a bounded test function -/

/-- **Theorem 2.2** (Carathéodory–Fejér, p. 5): there is `F ∈ 𝒮` whose Taylor coefficients of
order `≤ d` at `0` are `c_0, …, c_d` if and only if `‖T_d(c)‖ ≤ 1`. -/
theorem theorem2_2 (d : ℕ) (c : ℕ → ℂ) :
    (∃ F : ℂ → ℂ, SchurClass F ∧ ∀ k ≤ d, taylorCoeff F k = c k) ↔
      opNorm (toeplitz d c) ≤ 1 := by sorry

/-- **Proposition 2.3** (p. 5): if `G ∈ 𝒮` and `|c_j| ≤ φ_j` for its Taylor coefficients `φ_j`,
`j ≤ d` (so that `φ_j ≥ 0`), then some `B ∈ 𝒮` has Taylor coefficients `c_0, …, c_d`. -/
theorem proposition2_3 {G : ℂ → ℂ} (hG : SchurClass G) {d : ℕ} {c : ℕ → ℂ}
    (hc : ∀ k ≤ d, (‖c k‖ : ℂ) ≤ taylorCoeff G k) :
    ∃ B : ℂ → ℂ, SchurClass B ∧ ∀ k ≤ d, taylorCoeff B k = c k := by sorry

/-- **Proposition 2.4** (p. 6): let `σ` be real, measurable, `|σ| ≤ 1`, with `σ̂(0) < 1`.  If
`μ ∈ ℝ` and `q_1, …, q_d ∈ ℂ` satisfy `|μ| ≤ σ̂(0)` and `|q_k| ≤ σ̂(k)` (so `0 ≤ σ̂(0)` and
`σ̂(k) ≥ 0`), there is `H` analytic on `𝔻` with `|Re H| < 1` and
`H(z) = μ + 2 ∑_{k=1}^d q_k z^k + O(z^{d+1})`. -/
theorem proposition2_4 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h1 : fourierCoeffR σ 0 < 1) {μ : ℝ} {q : ℕ → ℂ} (hμ : ((|μ| : ℝ) : ℂ) ≤ fourierCoeffR σ 0)
    (hq : ∀ k ∈ Finset.Icc 1 d, (‖q k‖ : ℂ) ≤ fourierCoeffR σ k) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, |(H z).re| < 1) ∧ taylorCoeff H 0 = μ ∧
      ∀ k ∈ Finset.Icc 1 d, taylorCoeff H k = 2 * q k := by sorry

/-- **Corollary 2.7** (p. 9): let `σ` be real, measurable, `|σ| ≤ 1`, with `σ̂(k) ≥ 0` for
`0 ≤ k ≤ d`.  Every real trigonometric polynomial `T(t) = ξ₀ + 2 Re ∑_{k=1}^d ξ_k e^{ikt}`
satisfies `‖T‖_{L¹} ≥ σ̂(0)|ξ₀| + 2 ∑_{k=1}^d σ̂(k)|ξ_k|`.  (The paper's hypothesis `σ̂(0) ≤ 1`
follows from `|σ| ≤ 1`.) -/
theorem corollary2_7 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ)
    (ξ : ℕ → ℂ) :
    (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖ ≤
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| := by sorry

/-! ### §2.2. Conjugate reciprocal polynomials -/

/-- **Proposition 2.8** (p. 10): if `β_j(R) ≥ 0` for `j ≤ n`, every conjugate reciprocal `p` of
degree at most `n` satisfies `‖p‖_{L¹} ≥ ∑_{j=0}^n β_j(R)|a_j|`. -/
theorem proposition2_8 {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) (hβ : ∀ j ≤ n, 0 ≤ beta R j)
    {p : ℂ[X]} (hp : p.natDegree ≤ n) (hpc : conjRecip n p = p) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := by sorry

/-! ### §2.3. Arbitrary complex polynomials -/

/-- **Lemma 2.9** (p. 11): with `Q_θ = (e^{-iθ/2} p + e^{iθ/2} p*) / 2`,
`(2π)⁻¹ ∫₀^{2π} ‖Q_θ‖_{L¹} dθ = (2/π) ‖p‖_{L¹}`. -/
theorem lemma2_9 {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        l1Norm (C (exp (-(↑θ / 2 * I)) / 2) * p + C (exp (↑θ / 2 * I) / 2) * conjRecip n p) =
      2 / π * l1Norm p := by sorry

/-! ### Theorem 1.3 -/

/-- **Theorem 1.3** (p. 2), the equivalence: `β_j(R) ≥ 0` for all `0 ≤ j ≤ n` if and only if
every polynomial `p = ∑_{j=0}^n a_j z^j` with `|a_j| ≥ b_j` satisfies `‖p‖_{L¹} ≥ ‖R‖_{L¹}`. -/
theorem theorem1_3 {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R) :
    (∀ j ≤ n, 0 ≤ beta R j) ↔
      ∀ p : ℂ[X], p.natDegree ≤ n → (∀ j ≤ n, ‖R.coeff j‖ ≤ ‖p.coeff j‖) →
        l1Norm R ≤ l1Norm p := by sorry

/-- **Theorem 1.3** (p. 2), the weighted inequality (1.6), which is also **Proposition 2.10**
(p. 12): if `β_j(R) ≥ 0` for `0 ≤ j ≤ n`, then `‖p‖_{L¹} ≥ ∑_{j=0}^n β_j(R)|a_j|` for every
polynomial `p` of degree at most `n`. -/
theorem theorem1_3_weighted {n : ℕ} {R : ℂ[X]} (hR : IsRefPoly n R)
    (hβ : ∀ j ≤ n, 0 ≤ beta R j) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖p.coeff j‖ ≤ l1Norm p := by sorry

/-- **Theorem 1.3** (p. 2): equality holds in (1.6) when `p = R`. -/
theorem theorem1_3_eq {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n) (hb : ∀ j, 0 ≤ R.coeff j) :
    l1Norm R = ∑ j ∈ Finset.range (n + 1), (beta R j).re * ‖R.coeff j‖ := by sorry

/-! ### §3. The Dirichlet kernel -/

/-- **Lemma 3.1** (p. 13): the weights of the Dirichlet kernel,
`β_j(D_n) = tan(π(j - n/2)/(n+1)) / (π(j - n/2))` for `j ≠ n/2` and `β_{n/2}(D_n) = 1/(n+1)`. -/
theorem lemma3_1 {n j : ℕ} (hj : j ≤ n) :
    beta (dirichlet n) j =
      ((if 2 * j = n then ((n : ℝ) + 1)⁻¹
        else Real.tan (π * ((j : ℝ) - n / 2) / (n + 1)) / (π * ((j : ℝ) - n / 2)) : ℝ) : ℂ) := by
  sorry

/-- **Lemma 3.1** (p. 13): `β_j(D_n) > 0` for `0 ≤ j ≤ n`. -/
theorem lemma3_1_pos {n j : ℕ} (hj : j ≤ n) : 0 < beta (dirichlet n) j := by sorry

/-- **Corollary 3.2** (p. 14), which is the inequality (1.3) of **Theorem 1.2**: if
`|a_j| ≥ 1` for `0 ≤ j ≤ n`, then `‖p‖_{L¹} ≥ ‖D_n‖_{L¹}`. -/
theorem corollary3_2 {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) :
    l1Norm (dirichlet n) ≤ l1Norm p := by sorry

/-- **Lemma 3.3** (p. 15): if `T = ξ₀ + 2 Re ∑_{k=1}^d ξ_k e^{ikt}` is nonzero and attains
equality in Corollary 2.7, then `‖T_d(η)‖ = 1`, where `η_k` are the Taylor coefficients of
`b(z) = tan((π/4)(μ + 2 ∑_{k=1}^d q_k z^k))`, `μ = σ̂(0) ph(ξ₀)`, `q_k = σ̂(k) ph(ξ_k)`. -/
theorem lemma3_3 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσ : ∀ t, |σ t| ≤ 1) {d : ℕ}
    (h0 : 0 ≤ fourierCoeffR σ 0) (h1 : fourierCoeffR σ 0 < 1)
    (hk : ∀ k ∈ Finset.Icc 1 d, 0 ≤ fourierCoeffR σ k) (ξ₀ : ℝ) (ξ : ℕ → ℂ)
    (hT : ∃ t, realTrig d ξ₀ ξ t ≠ 0)
    (heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, |realTrig d ξ₀ ξ t| =
      (fourierCoeffR σ 0).re * |ξ₀| + 2 * ∑ k ∈ Finset.Icc 1 d, (fourierCoeffR σ k).re * ‖ξ k‖) :
    opNorm (toeplitz d (taylorCoeff (fun z => Complex.tan (↑π / 4 *
      (fourierCoeffR σ 0 * ph ξ₀ +
        2 * ∑ k ∈ Finset.Icc 1 d, fourierCoeffR σ k * ph (ξ k) * z ^ k))))) = 1 := by sorry

/-- **Lemma 3.4** (phase rigidity, p. 16), with `0 ≤ x < π/2` (the paper assumes `x < π/4`):
if `|u_k| ≤ v_k`, `v_1 > 0`, `v_k = 0` for even `k` when `x = 0`, and the Taylor coefficients of
`tan(x + ∑ u_k z^k)` and `tan(x + ∑ v_k z^k)` satisfy `|η_k| = α_k` for `1 ≤ k ≤ N`, then
`u_k = v_k e^{ikθ}` for some `θ ∈ ℝ`. -/
theorem lemma3_4 {N : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x < π / 2) {u : ℕ → ℂ} {v : ℕ → ℝ}
    (huv : ∀ k ∈ Finset.Icc 1 N, ‖u k‖ ≤ v k) (hv1 : 0 < v 1)
    (hpar : x = 0 → ∀ k ∈ Finset.Icc 1 N, Even k → v k = 0)
    (heq : ∀ k ∈ Finset.Icc 1 N,
      (‖taylorCoeff (fun z => Complex.tan (x + ∑ i ∈ Finset.Icc 1 N, u i * z ^ i)) k‖ : ℂ) =
        taylorCoeff (fun z => Complex.tan (x + ∑ i ∈ Finset.Icc 1 N, (v i : ℂ) * z ^ i)) k) :
    ∃ θ : ℝ, ∀ k ∈ Finset.Icc 1 N, u k = v k * exp (↑k * ↑θ * I) := by sorry

/-- **Lemma 3.5** (p. 17): a nonzero conjugate reciprocal `p` of degree at most `2m`, `m ≥ 1`,
attaining equality in Proposition 2.8 for `R = D_{2m}` is `c D_{2m}(e^{iθ} z)`, `c ≠ 0`. -/
theorem lemma3_5 {m : ℕ} (hm : 1 ≤ m) {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m)
    (hpc : conjRecip (2 * m) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 1), (beta (dirichlet (2 * m)) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m)).eval (exp (↑θ * I) * z) := by sorry

/-- **Lemma 3.6** (p. 19): if `c_{2j} = 0` for `0 ≤ j ≤ m`, then
`‖T_{2m+1}(c)‖ = ‖T_m(c_1, c_3, …, c_{2m+1})‖`. -/
theorem lemma3_6 {m : ℕ} {c : ℕ → ℂ} (hc : ∀ j ≤ m, c (2 * j) = 0) :
    opNorm (toeplitz (2 * m + 1) c) = opNorm (toeplitz m fun k => c (2 * k + 1)) := by sorry

/-- **Lemma 3.7** (p. 20): a nonzero conjugate reciprocal `p` of odd degree bound `n = 2m + 1`
attaining equality in Proposition 2.8 for `R = D_n` is `c D_n(e^{iθ} z)`, `c ≠ 0`. -/
theorem lemma3_7 {m : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hp : p.natDegree ≤ 2 * m + 1)
    (hpc : conjRecip (2 * m + 1) p = p)
    (heq : l1Norm p =
      ∑ j ∈ Finset.range (2 * m + 2), (beta (dirichlet (2 * m + 1)) j).re * ‖p.coeff j‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ θ : ℝ,
      ∀ z, p.eval z = c * (dirichlet (2 * m + 1)).eval (exp (↑θ * I) * z) := by sorry

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2** (p. 1), equality case: if `|a_j| ≥ 1` for `0 ≤ j ≤ n`, then
`‖p‖_{L¹} = ‖D_n‖_{L¹}` if and only if `p(z) = e^{iγ} D_n(e^{iτ} z)` for some `γ, τ ∈ ℝ`. -/
theorem theorem1_2_eq_iff {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) :
    l1Norm p = l1Norm (dirichlet n) ↔
      ∃ γ τ : ℝ, ∀ z, p.eval z = exp (↑γ * I) * (dirichlet n).eval (exp (↑τ * I) * z) := by
  sorry

/-- **Theorem 1.2** (p. 1), uniqueness: for `n ≥ 1`, if `|a_j| ≥ 1` and `a_0 = a_1 = 1`, the
Dirichlet kernel is the only minimizer. -/
theorem theorem1_2_unique {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (ha : ∀ j ≤ n, 1 ≤ ‖p.coeff j‖) (h0 : p.coeff 0 = 1) (h1 : p.coeff 1 = 1) :
    l1Norm p = l1Norm (dirichlet n) ↔ p = dirichlet n := by sorry

/-! ### Appendix A. The weights `β_j(R)` -/

/-- **Lemma A.1 (1)** (p. 24): the weights of a polynomial with real coefficients are real. -/
theorem lemmaA_1_im {R : ℂ[X]} (hR : ∀ j, (R.coeff j).im = 0) (j : ℕ) :
    (beta R j).im = 0 := by sorry

/-- **Lemma A.1 (2)** (p. 24): symmetry `β_{n-j}(R) = β_j(R)` for a palindromic polynomial of
degree at most `n` with real coefficients. -/
theorem lemmaA_1_symm {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n)
    (hR : ∀ j, (R.coeff j).im = 0) (hsymm : ∀ j ≤ n, R.coeff (n - j) = R.coeff j) {j : ℕ}
    (hj : j ≤ n) :
    beta R (n - j) = beta R j := by sorry

/-- **Lemma A.1 (3)** (p. 24): `|β_j(R)| ≤ 1`, so that `β_j(R) ∈ [-1, 1]` by Lemma A.1 (1). -/
theorem lemmaA_1_norm_le (R : ℂ[X]) (j : ℕ) : ‖beta R j‖ ≤ 1 := by sorry

/-- **Lemma A.2** (p. 24): `‖R‖_{L¹} = ∑_{j=0}^n b_j β_j(R)`. -/
theorem lemmaA_2 {n : ℕ} {R : ℂ[X]} (hdeg : R.natDegree ≤ n) :
    (l1Norm R : ℂ) = ∑ j ∈ Finset.range (n + 1), R.coeff j * beta R j := by sorry

/-- **Lemma A.3** (p. 24): `β_j(R)` is the first variation of the `L¹` norm in the direction
`z^j`: `d/dε ‖R + ε z^j‖_{L¹} = β_j(R)` at `ε = 0` (the real part, `β_j(R)` being real when `R`
has real coefficients). -/
theorem lemmaA_3 {R : ℂ[X]} (hR : R ≠ 0) (j : ℕ) :
    HasDerivAt (fun ε : ℝ => l1Norm (R + C (ε : ℂ) * X ^ j)) (beta R j).re 0 := by sorry

/-! ### Appendix B. Auxiliary lemmas, and the conformal map of §2.1.2 -/

/-- **The conformal map of §2.1.2** ((2.5), p. 6; used in the paper without proof):
`Φ(w) = tan(πw/4)` is analytic on the strip `A = {|Re w| < 1}` and maps it bijectively onto `𝔻`,
with inverse `Φ⁻¹(z) = (4/π) arctan z` (principal branch), analytic on `𝔻`. -/
theorem strip_conformal :
    DifferentiableOn ℂ (fun w => Complex.tan (↑π * w / 4)) strip ∧
      Set.BijOn (fun w => Complex.tan (↑π * w / 4)) strip (Metric.ball 0 1) ∧
      DifferentiableOn ℂ (fun z => 4 / ↑π * Complex.arctan z) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, 4 / ↑π * Complex.arctan z ∈ strip ∧
        Complex.tan (↑π * (4 / ↑π * Complex.arctan z) / 4) = z := by sorry

/-- **Lemma B.1** (p. 25): if `F₁, F₂` are analytic at `0` with the same Taylor coefficients up
to degree `d` and `ψ` is analytic at `F₁(0)`, then `ψ ∘ F₁` and `ψ ∘ F₂` have the same Taylor
coefficients up to degree `d`. -/
theorem lemmaB_1 {F₁ F₂ ψ : ℂ → ℂ} {d : ℕ} (h₁ : AnalyticAt ℂ F₁ 0) (h₂ : AnalyticAt ℂ F₂ 0)
    (h : ∀ k ≤ d, taylorCoeff F₁ k = taylorCoeff F₂ k) (hψ : AnalyticAt ℂ ψ (F₁ 0)) :
    ∀ k ≤ d, taylorCoeff (ψ ∘ F₁) k = taylorCoeff (ψ ∘ F₂) k := by sorry

/-- **Lemma B.2** (p. 26): if `A, B` are lower triangular, `A_{ij} > 0` and `|B_{ij}| ≤ A_{ij}`
for `j ≤ i`, and `‖A‖ = ‖B‖`, then `|B_{ij}| = A_{ij}` for `j ≤ i`. -/
theorem lemmaB_2 {d : ℕ} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hA : ∀ i j, j ≤ i → 0 < A i j) (hAu : ∀ i j, i < j → A i j = 0)
    (hBu : ∀ i j, i < j → B i j = 0) (hBA : ∀ i j, j ≤ i → (‖B i j‖ : ℂ) ≤ A i j)
    (hnorm : opNorm A = opNorm B) :
    ∀ i j, j ≤ i → (‖B i j‖ : ℂ) = A i j := by sorry

/-- **Lemma B.3** (p. 27): `(2π)⁻¹ ∫₀^{2π} |a + e^{iθ} conj b| dθ ≥ (2/π)(|a| + |b|)`, with
equality if and only if `|a| = |b|`. -/
theorem lemmaB_3 (a b : ℂ) :
    2 / π * (‖a‖ + ‖b‖) ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * conj b‖ ∧
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖a + exp (↑θ * I) * conj b‖ =
          2 / π * (‖a‖ + ‖b‖) ↔ ‖a‖ = ‖b‖) := by sorry

/-- **Lemma B.4** (p. 27): let `T` be continuous, `g` measurable, both real and `2π`-periodic,
`|g| ≤ 1`, with `(2π)⁻¹ ∫₀^{2π} T g = ‖T‖_{L¹}`.  Then `T g = |T|` a.e., and `T(t₀) = 0` at
every point `t₀` where `g` jumps from `1` to `-1` or from `-1` to `1`. -/
theorem lemmaB_4 {T g : ℝ → ℝ} (hT : Continuous T) (hTp : Function.Periodic T (2 * π))
    (hg : Measurable g) (hgp : Function.Periodic g (2 * π)) (hg1 : ∀ t, |g t| ≤ 1)
    (hTg : ∫ t in (0 : ℝ)..2 * π, T t * g t = ∫ t in (0 : ℝ)..2 * π, |T t|) :
    (∀ᵐ t, T t * g t = |T t|) ∧
      ∀ t₀ δ : ℝ, 0 < δ →
        ((∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = 1) ∧
            (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = -1) ∨
          (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (t₀ - δ) t₀)), g t = -1) ∧
            (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo t₀ (t₀ + δ))), g t = 1)) →
        T t₀ = 0 := by sorry

/-- **Lemma B.5** (p. 27): for `u + εv ≠ 0`,
`d/dε |u + εv| = (Re(v conj u) + ε|v|²) / |u + εv|`. -/
theorem lemmaB_5 {u v : ℂ} {ε : ℝ} (h : u + ε * v ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖u + s * v‖) (((v * conj u).re + ε * ‖v‖ ^ 2) / ‖u + ε * v‖) ε := by
  sorry

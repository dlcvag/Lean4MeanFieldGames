# FGU-CG-MAIN proposal

The results below use the existing congestion space, operator, and representatives.
No definition or challenge changes are proposed. The limit uses solutions in the
closed convex set `K` and tests in `Kc`; it does not require hemicontinuity.

The first three signatures are in namespace
`Papers.FerreiraGomesUcer2025.Congestion`, with `Filter`,
`StationaryMFGChallenge`, `StationaryMFGChallenge.Periodic`,
`StationaryMFGChallenge.Hamiltonian`, and
`StationaryMFGChallenge.Solutions.Strong` open, and topology notation enabled.

## 1. A weakly convergent subsequence and its limiting inequality

`exists_subseq_unregularized_weak_vi`: If a bounded sequence in `K` satisfies
the regularized weak inequalities against every test in `Kc`, and the
regularization parameters tend to zero, a strictly increasing subsequence
converges weakly to a point of `K` satisfying the unregularized weak inequality
against every test in `Kc`. Positivity of the parameters is unnecessary for
this limit step; it is used upstream to construct the reciprocal sequence.

```lean
theorem exists_subseq_unregularized_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {w : ℕ → X hcong}
    (hbdd : Bornology.IsBounded (Set.range w))
    (hw : ∀ n, w n ∈ K hcong ∧ ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV (ε n) v (v - w n)) :
    ∃ (w₀ : X hcong) (φ : ℕ → ℕ), w₀ ∈ K hcong ∧ StrictMono φ ∧
      (∀ f : StrongDual ℝ (X hcong),
        Tendsto (fun n => f (w (φ n))) atTop (𝓝 (f w₀))) ∧
      ∀ v ∈ Kc hcong, 0 ≤ Ac hmon hcong hV v (v - w₀)
```

## 2. Existence of an unregularized weak variational solution

`exists_unregularized_weak_vi`: Under monotonicity, congestion growth, and
the specified integrability of the potential, there exists `w ∈ K` satisfying
`0 ≤ Ac v (v - w)` for every `v ∈ Kc`. Apply result 1 to the existing bounded
reciprocal-parameter sequence.

```lean
theorem exists_unregularized_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    ∃ w ∈ K hcong, ∀ v ∈ Kc hcong, 0 ≤ Ac hmon hcong hV v (v - w)
```

## 3. Strong existence through the torus representatives

`exists_strongSolution_representatives`: An admissible torus pair exists whose
fixed density, value, and weak-gradient representatives satisfy the challenge's
strong Hamilton–Jacobi and transport predicates and its full solution
regularity. Use the existing zero-regularization assembly in `Transport.lean`.

```lean
theorem exists_strongSolution_representatives {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    ∃ w ∈ K hcong,
      IsStrongSolution V H J (gradientRep hcong w)
        (densityRep hcong w) (valueRep hcong w) ∧
      SolutionRegularity hcong.α hcong.β (densityRep hcong w) (valueRep hcong w)
        (gradientRep hcong w)
```

## 4. The challenge theorem

`StationaryMFGChallenge.Theorems.Congestion.thm_main_congestion_growth_paper`:
The paper's congestion-growth existence statement, with exactly the challenge's
signature. This signature is in `StationaryMFGChallenge`, with `variable {d : ℕ}`
and the same opened definition namespaces as above. The proof can choose the
three representatives from result 3. The dimension and periodicity assumptions
are retained without being needed by that construction.

```lean
theorem Theorems.Congestion.thm_main_congestion_growth_paper [Fact (0 < d)]
    (V : Field d) (H : Point d → Point d → ℝ → ℝ)
    (DpH J : Point d → Point d → ℝ → Point d)
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) (hVPer : IsPeriodic V) :
    ∃ (m u : Field d) (Du : Gradient d),
      IsStrongSolution V H J Du m u ∧
      SolutionRegularity hcong.α hcong.β m u Du
```

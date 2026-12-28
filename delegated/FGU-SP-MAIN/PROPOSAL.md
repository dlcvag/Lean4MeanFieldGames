# FGU-SP-MAIN proposal

The three statements below assemble the existing simple-power proof packets without
changing their definitions or adding assumptions. The first two declarations are in
`Papers.FerreiraGomesUcer2025.SimplePower`; the last is in
`StationaryMFGChallenge`, with `variable {d : ℕ}` as in the challenge.
The signatures use the existing namespace opens for the challenge's periodic,
Hamiltonian, and strong-solution definitions.

## 1. `exists_unregularized_vi`

Under monotonicity, simple power growth, and the prescribed integrability of the
potential, there is an admissible torus pair solving the strong variational
inequality for the unregularized operator. Apply the library's vanishing
regularization theorem to the bounded reciprocal-parameter solution sequence.

```lean
theorem exists_unregularized_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ w ∈ K hpow, ∀ v ∈ K hpow, 0 ≤ A hmon hpow hV w (v - w)
```

## 2. `exists_strongSolution_representatives`

For the same data there is an admissible torus pair whose fixed cube
representatives satisfy the challenge's strong-solution and regularity predicates.
Use `strongSolution_of_vi` for the preceding variational solution.

```lean
theorem exists_strongSolution_representatives {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ w ∈ K hpow,
      IsStrongSolution V H (JsimpleExt DpH) (gradientRep hpow w)
        (densityRep hpow w) (valueRep hpow w) ∧
      SolutionRegularity hpow.α hpow.β (densityRep hpow w) (valueRep hpow w)
        (gradientRep hpow w)
```

## 3. `Theorems.SimplePower.thm_main_simplePowerGrowth_paper`

The challenge's strong existence theorem under simple power growth, with its
signature copied verbatim. Return the three cube representatives from result 2.
The dimension and periodicity assumptions remain in the signature, although the
preceding results do not require them.

```lean
theorem Theorems.SimplePower.thm_main_simplePowerGrowth_paper [Fact (0 < d)]
    (V : Field d) (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d)
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) (hVPer : IsPeriodic V) :
    ∃ (m u : Field d) (Du : Gradient d),
      IsStrongSolution V H (JsimpleExt DpH) Du m u ∧
      SolutionRegularity hpow.α hpow.β m u Du
```

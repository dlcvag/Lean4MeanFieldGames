# Simple power growth: proposed statements

All declarations are in `Papers.FerreiraGomesUcer2025.SimplePower`, with
`StationaryMFGChallenge`, `Hamiltonian`, `Periodic`, and `MeasureTheory` open.
The signatures below are the contracts for this packet. Proofs use the solution-side
Spec only; neither the challenge nor Spec changes.

## Correction to the requested arithmetic

The task's identity `(α - 1) * γ̄' = γ̄` is false when `γ̄'` means the
Hölder conjugate of `γ̄`. For `α = 2`, `β = 1`, one has `γ̄ = 4`
and `γ̄' = 4/3`. The correct identity is `(γ̄ - 1) * γ̄' = γ̄`.
The derivative lies in `L^(γ̄/(α - 1))`; multiplication by the density
puts the flux in `L^γ̄'`. We use `Real.conjExponent` for conjugates.

## Exponents

These establish positivity, density and gradient conjugacy, and the mixed
Hölder relation needed by the flux. The real identities and their ENNReal
counterparts use the existing exponent definitions.

```lean
/-- The density exponent exceeds one. -/
theorem betaBar_gt_one {β : ℝ} (hβ : 0 < β) :
    1 < betaBar β

/-- The dual density exponent exceeds one. -/
theorem betaBar'_gt_one {β : ℝ} (hβ : 0 < β) :
    1 < betaBar' β

/-- The gradient exponent is the momentum power times the dual density exponent. -/
theorem gammaBar_eq {α β : ℝ} :
    gammaBar α β = α * betaBar' β

/-- The gradient exponent exceeds one. -/
theorem gammaBar_gt_one {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    1 < gammaBar α β

/-- The density and dual density exponents are Hölder conjugate. -/
theorem betaBar_holderConjugate {β : ℝ} (hβ : 0 < β) :
    Real.HolderConjugate (betaBar β) (betaBar' β)

/-- Raising the density growth to its target exponent gives the density exponent. -/
theorem beta_mul_betaBar' {β : ℝ} (hβ : 0 < β) :
    β * betaBar' β = betaBar β

/-- The density power in the drift matches the library's mixed growth exponent. -/
theorem drift_density_exponent {α β : ℝ} (hα : 1 < α) :
    β - β / α = (α - 1) / α * β

/-- The gradient exponent and its dual are Hölder conjugate. -/
theorem gammaBar_holderConjugate {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    Real.HolderConjugate (gammaBar α β) (Real.conjExponent (gammaBar α β))

/-- The correct conjugate identity uses `gammaBar α β - 1`, not `α - 1`. -/
theorem gammaBar_sub_one_mul_conjExponent {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    (gammaBar α β - 1) * Real.conjExponent (gammaBar α β) = gammaBar α β

/-- The momentum power cancels against the drift's own integrability exponent. -/
theorem sub_one_mul_drift_exponent {α β : ℝ} (hα : 1 < α) :
    (α - 1) * (gammaBar α β / (α - 1)) = gammaBar α β

/-- Hölder multiplication of density and drift gives the dual gradient exponent. -/
theorem drift_holderTriple {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    Real.HolderTriple (betaBar β) (gammaBar α β / (α - 1))
      (Real.conjExponent (gammaBar α β))

/-- The density Hölder pair in the exponent type used by `MemLp`. -/
theorem ofReal_betaBar_holderConjugate {β : ℝ} (hβ : 0 < β) :
    ENNReal.HolderConjugate (ENNReal.ofReal (betaBar β)) (ENNReal.ofReal (betaBar' β))

/-- The gradient Hölder pair in the exponent type used by `MemLp`. -/
theorem ofReal_gammaBar_holderConjugate {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    ENNReal.HolderConjugate (ENNReal.ofReal (gammaBar α β))
      (ENNReal.ofReal (Real.conjExponent (gammaBar α β)))

/-- The density-times-drift Hölder triple in the exponent type used by `MemLp`. -/
theorem ofReal_drift_holderTriple {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    ENNReal.HolderTriple (ENNReal.ofReal (betaBar β))
      (ENNReal.ofReal (gammaBar α β / (α - 1)))
      (ENNReal.ofReal (Real.conjExponent (gammaBar α β)))

/-- The gradient power identity in the exponent type used by `MemLp`. -/
theorem ofReal_gammaBar_eq {α β : ℝ} (hα : 1 < α) :
    ENNReal.ofReal (gammaBar α β) = ENNReal.ofReal α * ENNReal.ofReal (betaBar' β)

/-- The density power identity in the exponent type used by `MemLp`. -/
theorem ofReal_beta_mul_betaBar' {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal β * ENNReal.ofReal (betaBar' β) = ENNReal.ofReal (betaBar β)

```

## Pointwise growth and coercivity

The dot product estimate accounts for the sup norm. The upper and absolute
Hamiltonian estimates use the explicit positive constant `(3*d + 1)*C`.
The remaining estimates preserve the original constant `C`.

```lean
/-- The dot product is controlled by the supremum norms and the dimension. -/
theorem abs_dotProduct_le {d : ℕ} (q p : Point d) :
    |dotProduct q p| ≤ (d : ℝ) * ‖q‖ * ‖p‖

/-- The simple-power assumptions give an explicit upper Hamiltonian bound. -/
theorem hamiltonian_upper {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      H x p m ≤ ((3 * (d : ℝ) + 1) * hpow.C) *
        (‖p‖ ^ hpow.α + m ^ hpow.β + 1)

/-- The lower and upper Hamiltonian estimates give absolute polynomial growth. -/
theorem hamiltonian_abs {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      |H x p m| ≤ ((3 * (d : ℝ) + 1) * hpow.C) *
        (‖p‖ ^ hpow.α + m ^ hpow.β + 1)

/-- Multiplying the drift estimate by a positive density gives flux growth. -/
theorem flux_growth {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      ‖m • DpH x p m‖ ≤ hpow.C *
        (m * ‖p‖ ^ (hpow.α - 1) + m ^ (hpow.β - hpow.β / hpow.α + 1) + m)

/-- The zero-momentum bound controls the density coercivity integrand. -/
theorem zero_momentum_coercivity {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m →
      m ^ (hpow.β + 1) / hpow.C - hpow.C * m ≤ -H x 0 m * m

/-- A convenient rearrangement of the momentum coercivity assumption. -/
theorem momentum_coercivity {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      ‖p‖ ^ hpow.α / hpow.C ≤ H x p m + hpow.C * (m ^ hpow.β + 1)

```

## Measurability

Joint measurability of H gives its composition on almost everywhere positive
densities. The derivative composition is a limit of directional difference
quotients; no additional measurability hypothesis is proposed.

```lean
/-- Joint measurability on positive densities gives measurability along measurable fields. -/
theorem aestronglyMeasurable_hamiltonian {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) {m : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) :
    AEStronglyMeasurable (fun x => H x (Du x) (m x)) (cubeMeasure d)

/-- The momentum derivative along measurable fields is the almost everywhere limit
of measurable finite difference quotients of the Hamiltonian. -/
theorem aestronglyMeasurable_momentum_derivative {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) {m : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) :
    AEStronglyMeasurable (fun x => DpH x (Du x) (m x)) (cubeMeasure d)

```

## Integrability

The cube has mass one. Componentwise gradient hypotheses assemble to vector
`MemLp` using Mathlib. The Hamiltonian has the dual density exponent and the
whole flux has the dual gradient exponent, hence each component does as well.
Hölder then gives both test-pair integrands.

```lean
/-- The coordinate unit cube has Lebesgue measure one, including in dimension zero. -/
theorem cubeMeasure_univ (d : ℕ) : cubeMeasure d Set.univ = 1

/-- Simple power growth puts the Hamiltonian in the dual density space. -/
theorem memLp_hamiltonian {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) :
    MemLp (fun x => H x (Du x) (m x))
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d)

/-- Simple power growth puts the whole flux in the dual gradient space. -/
theorem memLp_flux {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) :
    MemLp (fun x => m x • DpH x (Du x) (m x))
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d)

/-- Every coordinate of the flux has the dual gradient exponent. -/
theorem memLp_flux_component {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) (i : Fin d) :
    MemLp (fun x => (m x • DpH x (Du x) (m x)) i)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d)

/-- Pairing the Hamiltonian with an admissible density is integrable. -/
theorem integrable_hamiltonian_mul {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x)
    {ν : Field d}
    (hν : MemLp ν (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d)) :
    Integrable (fun x => H x (Du x) (m x) * ν x) (cubeMeasure d)

/-- Pairing the flux with an admissible gradient is integrable. -/
theorem integrable_flux_dotProduct {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x)
    {Dw : Gradient d}
    (hDw : ∀ i, MemLp (fun x => Dw x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d)) :
    Integrable (fun x => dotProduct (m x • DpH x (Du x) (m x)) (Dw x))
      (cubeMeasure d)
```

## Private implementation lemmas

Young's inequality absorbs the density-momentum cross term. Splitting at one
absorbs the remaining linear momentum term. These helpers are private to Growth.

```lean
private lemma cross_power_le {α β a m : ℝ} (hα : 1 < α) (ha : 0 ≤ a)
    (hm : 0 < m) : m ^ (β - β / α) * a ≤ a ^ α + m ^ β

private lemma self_le_power_add_one {α a : ℝ} (hα : 1 < α) (ha : 0 ≤ a) :
    a ≤ a ^ α + 1
```

Integrability uses a private instance inferred from `cubeMeasure_univ`:

```lean
private instance cubeMeasure_finite (d : ℕ) : IsFiniteMeasure (cubeMeasure d)
```

Only `RegularityH` and `HypothesisPowerGrowth` are needed. Any
`HypothesisMonotone H DpH` supplies the former via `.toRegularityH`.
The component flux measurability in item 8 is also a direct consequence of
`memLp_flux_component ... |>.aestronglyMeasurable`; a separate duplicate
measurability theorem is unnecessary.

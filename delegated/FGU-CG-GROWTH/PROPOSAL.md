# FGU-CG-GROWTH proposal

All declarations below are in `Papers.FerreiraGomesUcer2025.Congestion`, with
`MeasureTheory`, `Filter`, `Topology`, `StationaryMFGChallenge`,
`StationaryMFGChallenge.Periodic`, and `StationaryMFGChallenge.Hamiltonian` open.
Signatures are recorded before implementation; proof status is in REPORT.md.
The original challenge and its definitions remain unchanged.

The Hamiltonian upper estimate can also be obtained from the already proved
supporting-hyperplane inequality under the standing monotonicity assumption.
At zero density only the flux has a prescribed limiting meaning; an occurrence
of `m * H x p m` at `m = 0` is simply zero.

## `momentumExponent_gt_one`

The congestion momentum exponent is greater than one.

```lean
theorem momentumExponent_gt_one {α β τ : ℝ} (hα : 1 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) :
    1 < α * (1 + τ / β)
```

## `congestion_young_exponent`

The density powers in the weighted Young estimate add to β.

```lean
theorem congestion_young_exponent {α β τ : ℝ} (hα : 1 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) :
    τ / (α * (1 + τ / β) - 1) +
      (β - β / α) * (α * (1 + τ / β) / (α * (1 + τ / β) - 1)) = β
```

## `lagrangian_lower`

The unweighted Legendre expression controls density growth.

```lean
theorem lagrangian_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      m ^ hcong.β / hcong.C - hcong.C ≤
        dotProduct (DpH x p m) p - H x p m
```

## `base_point_bounds`

Both base-point coefficients are bounded by twice the growth constant.

```lean
theorem base_point_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d,
      |H x 0 1| ≤ 2 * hcong.C ∧ ‖DpH x 0 1‖ ≤ 2 * hcong.C
```

## `hamiltonian_upper_unabsorbed`

The upper estimate before absorbing mixed powers; the dimension factor accounts for the sup norm.

```lean
theorem hamiltonian_upper_unabsorbed {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      H x p m ≤ -(m ^ hcong.β) / hcong.C + hcong.C +
        ((d : ℝ) * hcong.C) * (1 / m + 1 / m ^ hcong.τ) *
          ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) +
        ((d : ℝ) * hcong.C) *
          (m ^ (hcong.β - hcong.β / hcong.α) + 1 / m) * ‖p‖
```

## `flux_growth`

The flux growth estimate includes zero density. When τ = 1 the factor 1 + m^(1−τ) is 2, including at m = 0.

```lean
theorem flux_growth {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      ‖J x p m‖ ≤ hcong.C *
        ((1 + m ^ (1 - hcong.τ)) *
          ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1) +
          m ^ (hcong.β + 1 - hcong.β / hcong.α) + 1)
```

## `flux_zero_dot_nonneg`

The limiting flux has nonnegative pairing with its momentum.

```lean
theorem flux_zero_dot_nonneg {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p, 0 ≤ dotProduct (J x p 0) p
```

## `flux_lagrangian_lower`

The density-weighted Legendre bound extends to zero density without asserting any limit for H there.

```lean
theorem flux_lagrangian_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      m ^ (hcong.β + 1) / hcong.C - hcong.C * m ≤
        dotProduct (J x p m) p - m * H x p m
```

## `aestronglyMeasurable_flux`

The extended flux is measurable along measurable nonnegative densities and momenta.

```lean
theorem aestronglyMeasurable_flux {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hext : ContinuousFluxExtension DpH J)
    {m : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) :
    AEStronglyMeasurable (fun x => J x (Du x) (m x)) (cubeMeasure d)
```

## `flux_mixed_exponent`

The mixed flux powers match the dual gradient exponent.

```lean
theorem flux_mixed_exponent {α β τ : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    1 / Real.conjExponent (gammaBar α β) =
      (1 - τ) / betaBar β + (α * (1 + τ / β) - 1) / gammaBar α β
```

## `flux_density_exponent`

The density power alone also matches the dual gradient exponent.

```lean
theorem flux_density_exponent {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    1 / Real.conjExponent (gammaBar α β) =
      (β + 1 - β / α) / betaBar β
```

## `memLp_flux`

The whole flux belongs to the dual gradient space.

```lean
theorem memLp_flux {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) :
    MemLp (fun x => J x (Du x) (m x))
      (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β))) (cubeMeasure d)
```

## `memLp_flux_component`

Each flux coordinate belongs to the dual gradient space.

```lean
theorem memLp_flux_component {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) (i : Fin d) :
    MemLp (fun x => J x (Du x) (m x) i)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β))) (cubeMeasure d)
```

## `integrable_flux_dotProduct`

Pairing the flux with an admissible gradient is integrable.

```lean
theorem integrable_flux_dotProduct {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    {Dw : Gradient d}
    (hDw : ∀ i, MemLp (fun x => Dw x i)
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d)) :
    Integrable (fun x => dotProduct (J x (Du x) (m x)) (Dw x)) (cubeMeasure d)
```

## `reciprocal_weight_bound`

A positive lower bound on density uniformly bounds the congestion weight.

```lean
theorem reciprocal_weight_bound {τ c m : ℝ} (hτ : 0 ≤ τ ∧ τ ≤ 1) (hc : 0 < c) (hm : c ≤ m) :
    (1 / m + 1 / m ^ τ) * (m ^ τ + 1) ≤ 3 / c + 3
```

## `memLp_hamiltonian`

A positive density lower bound and integrable weighted momentum energy give the dual density integrability of H.

```lean
theorem memLp_hamiltonian {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    {c : ℝ} (hc : 0 < c) (hmge : ∀ᵐ x ∂cubeMeasure d, c ≤ m x)
    (henergy : MemLp
      (fun x => ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
        (m x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)) :
    MemLp (fun x => H x (Du x) (m x))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)
```

## `reciprocal_young`

The reciprocal/density estimate holds for every positive Young parameter.

```lean
theorem reciprocal_young {β θ m : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hm : 0 < m) :
    1 ≤ 1 / (θ ^ (1 / β) * m) + θ * m ^ β
```

## `congestion_hierarchy_inequality`

The scalar weighted arithmetic-geometric mean estimate gives the hierarchy constant.

```lean
theorem congestion_hierarchy_inequality {α β τ a m : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hm : 0 < m) :
    (2 : ℝ) ^ (-β / (β + τ)) * a ^ α ≤
      a ^ (α * (1 + τ / β)) / (m ^ τ + 1) + (m ^ β + 1)
```

## `hamiltonian_hierarchy`

Congestion growth implies the simple-power lower bound. The explicit constant
uses only C, β, and τ.

```lean
theorem hamiltonian_hierarchy {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hcong : HypothesisCongestionGrowth H DpH J) :
    let C₁ : ℝ := max
      (hcong.C / (2 : ℝ) ^ (-hcong.β / (hcong.β + hcong.τ)))
      (hcong.C + 1 / hcong.C)
    0 < C₁ ∧ ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      ‖p‖ ^ hcong.α / C₁ - C₁ * (m ^ hcong.β + 1) ≤ H x p m
```

## `congestion_cross_young`

The unscaled mixed term is controlled by weighted momentum and density powers.

```lean
theorem congestion_cross_young {α β τ a m : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hm : 0 < m) :
    a * (m ^ (β - β / α) + 1) ≤
      4 * (a ^ (α * (1 + τ / β)) / (m ^ τ + 1) + (m ^ β + 1))
```

## `congestion_cross_young_parameter`

Scaling the momentum in the previous bound supplies an arbitrary positive parameter.

```lean
theorem congestion_cross_young_parameter {α β τ a m θ : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (ha : 0 ≤ a) (hm : 0 < m) (hθ : 0 < θ) :
    a * (m ^ (β - β / α) + 1) ≤
      4 * (a ^ (α * (1 + τ / β)) /
        (θ ^ (α * (1 + τ / β) - 1) * (m ^ τ + 1)) + θ * (m ^ β + 1))
```

## `hamiltonian_upper`

Absorption gives the requested upper bound with a positive constant independent
of the spatial point, momentum, and density.

```lean
theorem hamiltonian_upper {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      H x p m ≤ C₂ * (1 / m + 1 / m ^ hcong.τ) *
        (‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) + 1) - m ^ hcong.β / C₂
```


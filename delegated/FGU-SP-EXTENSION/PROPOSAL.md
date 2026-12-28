# FGU-SP-EXTENSION proposal

All declarations below are in `Papers.FerreiraGomesUcer2025.SimplePower`, with the namespace opens from the source modules. The exact signatures are recorded here, including supporting public lemmas. Every listed theorem is proved. These results support the unchanged challenge; no new hypothesis is imposed on its theorem.

## Finite extension

`Hfin` equals `H` at positive density and the real supremum of its positive-density values otherwise. Real `sSup` has a total default for unbounded sets. Under the hypotheses, `hamiltonian_bddAbove` proves boundedness and `tendsto_hamiltonian_zero` proves that the supremum is the finite right limit on one full-measure set, for every momentum. No conclusion relies on an uncontrolled default on that set.

```lean
noncomputable def Hfin {d : ℕ} (H : Point d → Point d → ℝ → ℝ)
    (x p : Point d) (m : ℝ) : ℝ :=
  if 0 < m then H x p m else sSup (H x p '' Ioi 0)
```

The growth constant is `C₁ = (3 * d + 1) * hpow.C`, as in `Growth.lean`. Setting `m = 0` in the absolute and lower bounds, and using `Real.zero_rpow hpow.hβ.ne'`, gives exactly `|Hfin H x p 0| ≤ C₁ * (‖p‖ ^ hpow.α + 1)` and `‖p‖ ^ hpow.α / hpow.C - hpow.C ≤ Hfin H x p 0`.

Measurability of `Hfin` needs no sign assumption, since it is constant on nonpositive densities. The flux integrability results likewise hold without a sign assumption, since `JsimpleExt` vanishes there. Hamiltonian integrability is stated for almost everywhere nonnegative densities as requested.

## Results in `Convexity.lean`

### `hamiltonian_antitone`

The Hamiltonian is antitone in the positive density, uniformly in momentum.

```lean
theorem hamiltonian_antitone {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p, AntitoneOn (H x p) (Ioi 0)
```

### `momentum_derivative_monotone`

At a fixed positive density the actual momentum derivative is monotone.

```lean
theorem momentum_derivative_monotone {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p q m, 0 < m →
      0 ≤ dotProduct (DpH x p m - DpH x q m) (p - q)
```

### `hamiltonian_convex`

At every positive density the Hamiltonian is convex in momentum.

```lean
theorem hamiltonian_convex {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m →
      ConvexOn ℝ univ (fun p => H x p m)
```

### `hamiltonian_supporting`

The actual momentum derivative defines a supporting hyperplane.

```lean
theorem hamiltonian_supporting {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p q m, 0 < m →
      H x p m + dotProduct (DpH x p m) (q - p) ≤ H x q m
```

## Results in `Boundary.lean`

### `Hfin_of_pos`

At positive density the finite extension retains the original Hamiltonian.

```lean
theorem Hfin_of_pos {d : ℕ} (H : Point d → Point d → ℝ → ℝ)
    (x p : Point d) {m : ℝ} (hm : 0 < m) : Hfin H x p m = H x p m
```

### `Hfin_of_nonpos`

The finite extension is constant on nonpositive densities.

```lean
theorem Hfin_of_nonpos {d : ℕ} (H : Point d → Point d → ℝ → ℝ)
    (x p : Point d) {m : ℝ} (hm : m ≤ 0) : Hfin H x p m = Hfin H x p 0
```

### `hamiltonian_bddAbove`

Positive-density values have a finite upper bound, uniformly in density.

```lean
theorem hamiltonian_bddAbove {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p, BddAbove (H x p '' Ioi 0)
```

### `tendsto_hamiltonian_zero`

The positive-density Hamiltonian has the finite right limit specified by `Hfin`.

```lean
theorem tendsto_hamiltonian_zero {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p,
      Tendsto (H x p) (𝓝[>] (0 : ℝ)) (𝓝 (Hfin H x p 0))
```

### `hamiltonian_fin_antitone`

Antitonicity in density extends to the closed half-line.

```lean
theorem hamiltonian_fin_antitone {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p, AntitoneOn (Hfin H x p) (Ici 0)
```

### `hext_eq_coe_Hfin`

The challenge's extended-real Hamiltonian is everywhere finite on the same full-measure set.

```lean
theorem hext_eq_coe_Hfin {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, Hext H x p m = (Hfin H x p m : WithTop ℝ)
```

### `hamiltonian_fin_abs`

Absolute polynomial growth remains valid at zero density.

```lean
theorem hamiltonian_fin_abs {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      |Hfin H x p m| ≤ ((3 * (d : ℝ) + 1) * hpow.C) *
        (‖p‖ ^ hpow.α + m ^ hpow.β + 1)
```

### `hamiltonian_fin_lower`

The coercive lower Hamiltonian bound remains valid at zero density.

```lean
theorem hamiltonian_fin_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      ‖p‖ ^ hpow.α / hpow.C - hpow.C * (m ^ hpow.β + 1) ≤ Hfin H x p m
```

### `aestronglyMeasurable_Hfin`

The finite Hamiltonian along measurable fields is measurable, including at zero density.

```lean
theorem aestronglyMeasurable_Hfin {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d)) :
    AEStronglyMeasurable (fun x => Hfin H x (Du x) (m x)) (cubeMeasure d)
```

### `memLp_Hfin`

The finite Hamiltonian of nonnegative densities belongs to the dual density space.

```lean
theorem memLp_Hfin {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) :
    MemLp (fun x => Hfin H x (Du x) (m x))
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d)
```

### `integrable_Hfin_mul`

The finite Hamiltonian paired with an admissible density is integrable.

```lean
theorem integrable_Hfin_mul {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    {ν : Field d}
    (hν : MemLp ν (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d)) :
    Integrable (fun x => Hfin H x (Du x) (m x) * ν x) (cubeMeasure d)
```

### `memLp_JsimpleExt`

The canonical extended flux belongs to the dual gradient space.

```lean
theorem memLp_JsimpleExt {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d)) :
    MemLp (fun x => JsimpleExt DpH x (Du x) (m x))
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d)
```

### `memLp_JsimpleExt_component`

Each coordinate of the canonical extended flux has the dual gradient exponent.

```lean
theorem memLp_JsimpleExt_component {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d)) (i : Fin d) :
    MemLp (fun x => JsimpleExt DpH x (Du x) (m x) i)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d)
```

### `integrable_JsimpleExt_dotProduct`

The canonical extended flux paired with an admissible gradient is integrable.

```lean
theorem integrable_JsimpleExt_dotProduct {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    {Dw : Gradient d}
    (hDw : ∀ i, MemLp (fun x => Dw x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d)) :
    Integrable (fun x => dotProduct (JsimpleExt DpH x (Du x) (m x)) (Dw x))
      (cubeMeasure d)
```

### `tendsto_flux_zero`

The simple-power flux tends to zero at zero density, for every fixed momentum on one full-measure set.

```lean
theorem tendsto_flux_zero {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p : Point d,
      Tendsto (fun m : ℝ => m • DpH x p m) (𝓝[>] (0 : ℝ)) (𝓝 0)
```

### `monotone_boundary`

Lasry–Lions monotonicity extends to the closed density half-space.

```lean
theorem monotone_boundary {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p₁ m₁ p₂ m₂, 0 ≤ m₁ → 0 ≤ m₂ →
      0 ≤ (-Hfin H x p₁ m₁ + Hfin H x p₂ m₂) * (m₁ - m₂) +
        dotProduct (JsimpleExt DpH x p₁ m₁ - JsimpleExt DpH x p₂ m₂) (p₁ - p₂)
```

## Results in `BoundaryContinuity.lean`

### `continuousOn_JsimpleExt`

The zero-extended flux is jointly continuous on nonnegative densities.

```lean
theorem continuousOn_JsimpleExt {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d,
      ContinuousOn (fun pm : Point d × ℝ => JsimpleExt DpH x pm.1 pm.2)
        {pm | 0 ≤ pm.2}
```

### `hamiltonian_fin_convex`

Every density slice of the finite Hamiltonian is convex in momentum.

```lean
theorem hamiltonian_fin_convex {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m : ℝ,
      ConvexOn ℝ univ (fun p => Hfin H x p m)
```

### `continuous_Hfin_momentum`

Finiteness and convexity give continuity in momentum, including at zero density.

```lean
theorem continuous_Hfin_momentum {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m : ℝ, Continuous (fun p => Hfin H x p m)
```

### `continuousOn_Hfin`

The finite Hamiltonian is jointly continuous on the closed density half-space.

```lean
theorem continuousOn_Hfin {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d,
      ContinuousOn (fun pm : Point d × ℝ => Hfin H x pm.1 pm.2)
        {pm | 0 ≤ pm.2}
```


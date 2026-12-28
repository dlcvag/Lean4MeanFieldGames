# FGU-SP-APRIORI proposal

All declarations below belong to `Papers.FerreiraGomesUcer2025.SimplePower`.
The existing challenge and specifications remain unchanged. The estimates allow
`ε = 0` as well as positive regularization. Integrability is obtained from the
existing representative and energy APIs.

The planned proof uses the paper's order: the Lagrangian energy bound, the two
mean estimates, density and mean absorption, Poincaré, the gradient estimate,
and the uniform bound and bounded sequence. Taking the `β̄'` norm of the
pointwise gradient estimate is equivalent to raising to `β̄'` and integrating;
Minkowski avoids expanding powers of sums. The final scalar absorption can
therefore use exponents `α > 1`, equivalently `γ̄ > β̄'`.

The final uniform theorem will quantify its constant after `d, C, α, β, R`
and before all Hamiltonians and potentials with these parameters and potential
norm at most `R`. Practical corollaries will fix the Hamiltonian and potential.

## Initial scalar result

`exists_bound_of_rpow_le`: a higher positive power bounded by a lower power plus
a constant bounds the argument uniformly.

```lean
theorem exists_bound_of_rpow_le {a b c : ℝ} (hb : 0 < b) (hab : b < a)
    (hc : 0 ≤ c) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t → t ^ a ≤ c * (t ^ b + 1) → t ≤ M
```

## Density and mean closure

`exists_density_mean_bound`: the two scalar mean bounds control the density norm
and the absolute mean. The constant is chosen before both unknown scalars.

```lean
theorem exists_density_mean_bound {β C R : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ t U : ℝ, 0 ≤ t →
      t ^ (β + 1) / C - (C + R) * t ≤ U →
      U ≤ R + C * (t ^ β + 1) → t ≤ D ∧ |U| ≤ D
```

For the following signatures, the section parameters are:

```lean
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
```

`mean_lower_of_vi`: the energy identity and Lagrangian lower bound, followed by
Hölder, give a lower bound for the mean. Lower-order absorption is deferred to
`exists_density_mean_bound`.

```lean
theorem mean_lower_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} (hε : 0 ≤ ε) {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ‖w.1‖ ^ betaBar hpow.β / hpow.C -
      (hpow.C + lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d)) * ‖w.1‖ ≤
        ∫ x, valueRep hpow w x ∂cubeMeasure d
```

`mean_upper_of_vi`: the HJB inequality bounds the mean by the potential norm
and the lower density power.

```lean
theorem mean_upper_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    (∫ x, valueRep hpow w x ∂cubeMeasure d) ≤
      lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) +
        hpow.C * (‖w.1‖ ^ hpow.β + 1)
```

`gradient_pointwise_of_vi`: the HJB inequality and coercive Hamiltonian bound
control the sup norm of the representative gradient, including at zero density.

```lean
theorem gradient_pointwise_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, ‖gradientRep hpow w x‖ ^ hpow.α ≤
      (hpow.C * (hpow.C + 1)) *
        (‖densityRep hpow w x‖ ^ hpow.β + |valueRep hpow w x| + |V x| + 1)
```

`value_norm_le_gradient_mean` and `sobolev_norm_le_gradient_mean`: Poincaré
bounds the value and graph norms using the maximum of the coordinate gradient
norms and the actual cube mean, in every dimension.

```lean
theorem value_norm_le_gradient_mean (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    ‖Torus.value w.2‖ ≤
      (d : ℝ) ^ 2 * ‖fun i => Torus.gradient i w.2‖ +
        |∫ x, valueRep hpow w x ∂cubeMeasure d|

theorem sobolev_norm_le_gradient_mean (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    ‖w.2‖ ≤
      ((d : ℝ) ^ 2 + 1) * ‖fun i => Torus.gradient i w.2‖ +
        |∫ x, valueRep hpow w x ∂cubeMeasure d|
```

`gradient_norm_rpow_le_of_vi`: taking the dual density norm of the pointwise
bound controls each coordinate gradient norm. The potential norm occurs explicitly.

```lean
theorem gradient_norm_rpow_le_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w))
    (i : Fin d) :
    ‖Torus.gradient i w.2‖ ^ hpow.α ≤ (hpow.C * (hpow.C + 1)) *
      (‖w.1‖ ^ hpow.β + ‖Torus.value w.2‖ +
        lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) + 1)
```

`uniform_estimates`: one constant controls both the energy sum and the product
norm for every nonnegative regularization and every variational solution. The
constant depends only on the five numerical parameters preceding its quantifier.
This signature is outside the section with implicit `H`, `DpH`, and `V`.

```lean
theorem uniform_estimates (d : ℕ) {C α β R : ℝ}
    (hC : 0 < C) (hα : 1 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
        (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH),
        hpow.C = C → hpow.α = α → hpow.β = β →
        ∀ (V : Field d) (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V),
          lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) ≤ R →
          ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
            (∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) →
            ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧
              ‖w‖ ≤ C₀
```

Practical fixed-data corollaries (with the earlier implicit section parameters):

```lean
theorem exists_uniform_vi_bound (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
      (∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) →
      ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧ ‖w‖ ≤ C₀

theorem isBounded_regularized_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : ℕ → X hpow}
    (hw : ∀ n, w n ∈ K hpow ∧ ∀ v ∈ K hpow,
      0 ≤ regularizedOperator hmon hpow hV (1 / ((n : ℝ) + 1)) (w n) (v - w n)) :
    Bornology.IsBounded (Set.range w)

theorem exists_bounded_regularized_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ w : ℕ → X hpow, Bornology.IsBounded (Set.range w) ∧
      ∀ n, w n ∈ K hpow ∧ ∀ v ∈ K hpow,
        0 ≤ regularizedOperator hmon hpow hV (1 / ((n : ℝ) + 1)) (w n) (v - w n)
```

## Private supporting results

These specialize existing Mathlib norm inequalities to the probability cube;
they introduce no new mathematical hypotheses for the variational solutions.

`cubeMeasure_probability_apriori`: the fundamental cube is a probability space.

```lean
private instance cubeMeasure_probability_apriori (d : ℕ) :
    IsProbabilityMeasure (cubeMeasure d)
```

`lpNorm_mono_exponent_cube`: exponent inclusion has constant one.

```lean
private lemma lpNorm_mono_exponent_cube {d : ℕ} {f : Field d} {p q : ℝ≥0∞}
    (hf : MemLp f q (cubeMeasure d)) (hpq : p ≤ q) :
    lpNorm f p (cubeMeasure d) ≤ lpNorm f q (cubeMeasure d)
```

`integral_abs_le_lpNorm`: the absolute integral is at most any finite Lp norm
with exponent at least one (the signature also permits infinity).

```lean
private lemma integral_abs_le_lpNorm {d : ℕ} {f : Field d} {p : ℝ≥0∞}
    (hf : MemLp f p (cubeMeasure d)) (hp : 1 ≤ p) :
    (∫ x, |f x| ∂cubeMeasure d) ≤ lpNorm f p (cubeMeasure d)
```

`integral_mul_bound`: Hölder bounds the absolute integral of a product.

```lean
private lemma integral_mul_bound {d : ℕ} {f g : Field d} {p q : ℝ}
    (hpq : Real.HolderConjugate p q)
    (hf : MemLp f (ENNReal.ofReal p) (cubeMeasure d))
    (hg : MemLp g (ENNReal.ofReal q) (cubeMeasure d)) :
    |∫ x, f x * g x ∂cubeMeasure d| ≤
      lpNorm f (ENNReal.ofReal p) (cubeMeasure d) *
        lpNorm g (ENNReal.ofReal q) (cubeMeasure d)
```

`lpNorm_norm_rpow_cube`: taking a positive power transfers the Lp exponent.
This is a totalized norm identity; all its uses here have finite norms.

```lean
private lemma lpNorm_norm_rpow_cube {d : ℕ} {f : Field d} {a : ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d)) (ha : 0 < a) (p : ℝ≥0∞) :
    lpNorm (fun x => ‖f x‖ ^ a) p (cubeMeasure d) =
      lpNorm f (p * ENNReal.ofReal a) (cubeMeasure d) ^ a
```

With the earlier implicit section parameters, the lower density power has the
dual density exponent and its norm is the corresponding power of the density norm:

```lean
private lemma density_power_norm (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    lpNorm (fun x => ‖densityRep hpow w x‖ ^ hpow.β)
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) = ‖w.1‖ ^ hpow.β

private lemma density_power_memLp (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLp (fun x => ‖densityRep hpow w x‖ ^ hpow.β)
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d)
```

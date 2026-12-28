# FGU-CG-OPERATOR proposal

All declarations below are in `Papers.FerreiraGomesUcer2025.Congestion`.
Each readable statement is followed by its exact Lean signature. Definitions with
short bodies are included in full to specify their meaning. The shared context is:

```lean
open MeasureTheory Filter Set
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian AnalysisBase.Domains AnalysisBase.Monotone
open scoped BigOperators ENNReal
noncomputable section
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
```

The existing `SimplePower` space API takes a power-growth bundle even when only its
exponents are used. `spaceData` supplies those exponents using the auxiliary model
`‖p‖ ^ α - m ^ β` with zero auxiliary drift. The adapter asserts no regularity or
monotonicity for this model and no power-growth property for the actual Hamiltonian.
`X`, `K`, the representatives, and the value regularizer reuse the existing objects.

The congestion operator uses `H` itself at positive densities and is zero outside
`Kc`. All three integral terms are integrable. The weak variational inequality
evaluates the operator at the test pair `v`; its solution belongs to `K`, and is
obtained in `closure Kc`. Hemicontinuity and membership of the solution in `Kc` are
not part of the claims. No mathematical target was weakened or needed correction.


## Domain


### `spaceData`

Auxiliary data indexing the existing product space by the congestion exponents.
The auxiliary Hamiltonian and zero drift are unrelated to the actual `H` and `DpH`.

```lean
abbrev spaceData (hcong : HypothesisCongestionGrowth H DpH J) :
    HypothesisPowerGrowth (fun _ p m => ‖p‖ ^ hcong.α - m ^ hcong.β)
      (fun _ _ _ => (0 : Point d))
```


### `densityExponentFact`

The congestion density exponent defines a normed `Lp` space.

```lean
instance densityExponentFact (hcong : HypothesisCongestionGrowth H DpH J) :
    Fact (1 ≤ ENNReal.ofReal (betaBar hcong.β)) :=
  SimplePower.densityExponentFact (spaceData hcong)
```


### `gradientExponentFact`

The congestion Sobolev exponent defines a normed `Lp` space.

```lean
instance gradientExponentFact (hcong : HypothesisCongestionGrowth H DpH J) :
    Fact (1 ≤ ENNReal.ofReal (gammaBar hcong.α hcong.β)) :=
  SimplePower.gradientExponentFact (spaceData hcong)
```


### `X`

The same density and Sobolev product space, with the congestion exponents.

```lean
abbrev X (hcong : HypothesisCongestionGrowth H DpH J) := SimplePower.X (spaceData hcong)
```


### `K`

The closed nonnegative-density constraint from the simple-power construction.

```lean
abbrev K (hcong : HypothesisCongestionGrowth H DpH J) : Set (X hcong) :=
  SimplePower.K (spaceData hcong)
```


### `densityRep`

The existing fixed density representative.

```lean
abbrev densityRep (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) :=
  SimplePower.densityRep (spaceData hcong) w
```


### `valueRep`

The existing fixed value representative.

```lean
abbrev valueRep (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) :=
  SimplePower.valueRep (spaceData hcong) w
```


### `gradientRep`

The existing fixed weak-gradient representative.

```lean
abbrev gradientRep (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) :=
  SimplePower.gradientRep (spaceData hcong) w
```


### `Kc`

Positive densities with weighted momentum energy in the dual density space.

```lean
def Kc (hcong : HypothesisCongestionGrowth H DpH J) : Set (X hcong) :=
  {w | (∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂cubeMeasure d, c ≤ densityRep hcong w x) ∧
    MemLp (fun x => ‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong w x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)}
```


### `densityRep_pos`

Every density in the congestion domain is strictly positive almost everywhere.

```lean
theorem densityRep_pos (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ Kc hcong) :
    ∀ᵐ x ∂cubeMeasure d, 0 < densityRep hcong w x
```


### `Kc_subset_K`

The congestion domain is contained in the closed nonnegative-density constraint.

```lean
theorem Kc_subset_K (hcong : HypothesisCongestionGrowth H DpH J) :
    Kc hcong ⊆ K hcong
```


### `basePoint_mem_Kc`

The constant density one and zero value belong to the congestion domain.

```lean
theorem basePoint_mem_Kc (hcong : HypothesisCongestionGrowth H DpH J) :
    (Lp.const (ENNReal.ofReal (betaBar hcong.β)) (torusMeasure d) 1, 0) ∈ Kc hcong
```


### `closure_Kc_subset_K`

The closure of the congestion domain satisfies the closed density constraint.

```lean
theorem closure_Kc_subset_K (hcong : HypothesisCongestionGrowth H DpH J) :
    closure (Kc hcong) ⊆ K hcong
```


### `mem_Kc_of_density_domination`

Increasing density by a positive multiplicative factor preserves admissibility
when the weak gradient is unchanged.

```lean
theorem mem_Kc_of_density_domination (hcong : HypothesisCongestionGrowth H DpH J)
    {w z : X hcong} (hw : w ∈ Kc hcong) {a : ℝ} (ha : 0 < a)
    (hm : ∀ᵐ x ∂cubeMeasure d,
      a * densityRep hcong w x ≤ densityRep hcong z x)
    (hgrad : gradientRep hcong z =ᵐ[cubeMeasure d] gradientRep hcong w) :
    z ∈ Kc hcong
```


### `convex_Kc`

The positive-density weighted-energy domain is convex.

```lean
theorem convex_Kc (hcong : HypothesisCongestionGrowth H DpH J) :
    Convex ℝ (Kc hcong)
```


### `memLp_truncated_density`

Truncating a density from below preserves its density exponent.

```lean
theorem memLp_truncated_density (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) :
    MemLp (fun x => max (densityRep hcong w x) δ)
      (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d)
```


### `truncation`

The explicit bridge element with density `max m δ` and unchanged value function.

```lean
def truncation (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) (δ : ℝ) :
    X hcong :=
  (((cubeToTorus_memLp_iff (fun x => max (densityRep hcong w x) δ)
    (ENNReal.ofReal (betaBar hcong.β))).mpr
      (memLp_truncated_density hcong w δ)).toLp
        (cubeToTorus (fun x => max (densityRep hcong w x) δ)), w.2)
```


### `densityRep_truncation`

The bridge truncation has the prescribed density almost everywhere.

```lean
theorem densityRep_truncation (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) :
    densityRep hcong (truncation hcong w δ) =ᵐ[cubeMeasure d]
      fun x => max (densityRep hcong w x) δ
```


### `valueRep_truncation`

Density truncation leaves the fixed value representative unchanged.

```lean
theorem valueRep_truncation (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) :
    valueRep hcong (truncation hcong w δ) = valueRep hcong w
```


### `gradientRep_truncation`

Density truncation leaves the fixed gradient representative unchanged.

```lean
theorem gradientRep_truncation (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) :
    gradientRep hcong (truncation hcong w δ) = gradientRep hcong w
```


### `truncation_mem_Kc`

A positive density truncation is admissible whenever the original weighted
momentum energy belongs to the dual density space.

```lean
theorem truncation_mem_Kc (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ K hcong) {δ : ℝ} (hδ : 0 < δ)
    (henergy : MemLp (fun x => ‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong w x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)) :
    truncation hcong w δ ∈ Kc hcong
```


### `smoothValue`

The torus Sobolev element obtained by the smooth periodic cube bridge.

```lean
def smoothValue (hcong : HypothesisCongestionGrowth H DpH J)
    (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal (gammaBar hcong.α hcong.β)) :=
  AnalysisBase.Sobolev.Torus.ofSmooth (ENNReal.ofReal (gammaBar hcong.α hcong.β))
    (Classical.choose (exists_smoothPeriodic_of_cube (φ : Field d) φ.smooth φ.periodic))
```


### `smoothValue_representatives`

The smooth bridge preserves the value and gradient and gives a bounded gradient.

```lean
theorem smoothValue_representatives (hcong : HypothesisCongestionGrowth H DpH J)
    (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    (valueRep hcong (0, smoothValue hcong φ) =ᵐ[cubeMeasure d] (φ : Field d)) ∧
    (gradientRep hcong (0, smoothValue hcong φ) =ᵐ[cubeMeasure d] φ.gradient) ∧
    MemLp φ.gradient ⊤ (cubeMeasure d)
```


### `truncationAddSmooth`

The explicit test pair with density truncated below and a smooth value perturbation.

```lean
def truncationAddSmooth (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    X hcong :=
  ((truncation hcong w δ).1, w.2 + smoothValue hcong φ)
```


### `densityRep_truncationAddSmooth`

The smooth perturbation does not change the truncated density.

```lean
theorem densityRep_truncationAddSmooth (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    densityRep hcong (truncationAddSmooth hcong w δ φ) =ᵐ[cubeMeasure d]
      fun x => max (densityRep hcong w x) δ
```


### `valueRep_truncationAddSmooth`

The smooth perturbation adds the prescribed test to the value representative.

```lean
theorem valueRep_truncationAddSmooth (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    valueRep hcong (truncationAddSmooth hcong w δ φ) =ᵐ[cubeMeasure d]
      fun x => valueRep hcong w x + φ x
```


### `gradientRep_truncationAddSmooth`

The smooth perturbation adds its classical gradient to the weak gradient.

```lean
theorem gradientRep_truncationAddSmooth (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    gradientRep hcong (truncationAddSmooth hcong w δ φ) =ᵐ[cubeMeasure d]
      fun x => gradientRep hcong w x + φ.gradient x
```


### `truncationAddSmooth_mem_Kc`

Positive density truncations remain admissible after adding any smooth periodic test.

```lean
theorem truncationAddSmooth_mem_Kc (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ K hcong) {δ : ℝ} (hδ : 0 < δ)
    (henergy : MemLp (fun x => ‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong w x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    truncationAddSmooth hcong w δ φ ∈ Kc hcong
```


## Operator


### `memLp_densityCoefficient`

The density coefficient belongs to the dual density space.

```lean
theorem memLp_densityCoefficient {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) :
    MemLpPer (ENNReal.ofReal (betaBar' hcong.β))
      (fun x => -valueRep hcong w x -
        H x (gradientRep hcong w x) (densityRep hcong w x) + V x)
```


### `integrable_operator_terms`

Each of the three terms defining the operator is integrable.

```lean
theorem integrable_operator_terms {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) (z : X hcong) :
    Integrable (fun x => (-valueRep hcong w x -
      H x (gradientRep hcong w x) (densityRep hcong w x) + V x) *
        densityRep hcong z x) (cubeMeasure d) ∧
    Integrable (fun x => dotProduct
      (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong z x)) (cubeMeasure d) ∧
    Integrable (fun x => (densityRep hcong w x - 1) * valueRep hcong z x)
      (cubeMeasure d)
```


### `integrable_operator_integrand`

The full formula is integrable, so none of its integrals is a totalized junk value.

```lean
theorem integrable_operator_integrand {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) (z : X hcong) :
    Integrable (fun x => (-valueRep hcong w x -
      H x (gradientRep hcong w x) (densityRep hcong w x) + V x) *
        densityRep hcong z x +
      dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong z x) +
      (densityRep hcong w x - 1) * valueRep hcong z x) (cubeMeasure d)
```


### `exists_operator_functional`

The integral formula defines a bounded linear functional in the test pair.

```lean
theorem exists_operator_functional {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) :
    ∃ L : StrongDual ℝ (X hcong), ∀ z : X hcong,
      L z = ∫ x, (-valueRep hcong w x -
        H x (gradientRep hcong w x) (densityRep hcong w x) + V x) *
          densityRep hcong z x +
        dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
          (gradientRep hcong z x) +
        (densityRep hcong w x - 1) * valueRep hcong z x ∂cubeMeasure d
```


### `Ac`

The mean-field game operator on the congestion domain, extended by zero elsewhere.

```lean
def Ac {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    (w : X hcong) : StrongDual ℝ (X hcong)
```


### `Ac_apply`

On the admissible set the operator is the prescribed single cube integral.

```lean
theorem Ac_apply {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) (z : X hcong) :
    Ac hmon hcong hV w z = ∫ x, (-valueRep hcong w x -
      H x (gradientRep hcong w x) (densityRep hcong w x) + V x) *
        densityRep hcong z x +
      dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong z x) +
      (densityRep hcong w x - 1) * valueRep hcong z x ∂cubeMeasure d
```


### `Ac_of_not_mem`

Off the congestion domain the total operator is zero.

```lean
theorem Ac_of_not_mem {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∉ Kc hcong) : Ac hmon hcong hV w = 0
```


### `Ac_sub_base`

At density one and zero value function, the difference pairing cancels `u` and `V`.
The resulting coercivity integrand is integrable.

```lean
theorem Ac_sub_base {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) :
    let w₀ : X hcong := (Lp.const (ENNReal.ofReal (betaBar hcong.β)) (torusMeasure d) 1, 0)
    let f : Field d := fun x =>
      (dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
          (gradientRep hcong w x) -
        densityRep hcong w x * H x (gradientRep hcong w x) (densityRep hcong w x)) +
        H x (gradientRep hcong w x) (densityRep hcong w x) +
        densityRep hcong w x * H x 0 1 - H x 0 1 -
        dotProduct (DpH x 0 1) (gradientRep hcong w x)
    Integrable f (cubeMeasure d) ∧
      (Ac hmon hcong hV w - Ac hmon hcong hV w₀) (w - w₀) =
        ∫ x, f x ∂cubeMeasure d
```


### `operator_integrand_difference_nonneg`

Positive-density Lasry–Lions monotonicity gives nonnegative difference integrands.

```lean
theorem operator_integrand_difference_nonneg {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ (m₁ m₂ u₁ u₂ V : ℝ) (p₁ p₂ : Point d),
      0 < m₁ → 0 < m₂ →
      0 ≤ ((-u₁ - H x p₁ m₁ + V) * (m₁ - m₂) +
        dotProduct (J x p₁ m₁) (p₁ - p₂) + (m₁ - 1) * (u₁ - u₂)) -
        ((-u₂ - H x p₂ m₂ + V) * (m₁ - m₂) +
        dotProduct (J x p₂ m₂) (p₁ - p₂) + (m₂ - 1) * (u₁ - u₂))
```


### `isMonotoneOperator_Ac`

The congestion operator is monotone on its positive-density domain.

```lean
theorem isMonotoneOperator_Ac {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    AnalysisBase.Monotone.IsMonotoneOperator (Kc hcong) (Ac hmon hcong hV)
```


## Regularized


### `coercivity_integrand_lower`

Absorbing the base-point terms leaves a positive density power on positive densities.

```lean
theorem coercivity_integrand_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      m ^ (hcong.β + 1) / C₁ - C₁ ≤
        (dotProduct (J x p m) p - m * H x p m) +
          H x p m + m * H x 0 1 - H x 0 1 - dotProduct (DpH x 0 1) p
```


### `valueRegularizer`

The same value-only Sobolev regularizer, indexed by the congestion exponents.

```lean
noncomputable abbrev valueRegularizer (hcong : HypothesisCongestionGrowth H DpH J) :
    X hcong → StrongDual ℝ (X hcong) :=
  SimplePower.valueRegularizer (spaceData hcong)
```


### `Ac_sub_base_lower`

The unregularized difference at `(1, 0)` controls the density norm.

```lean
theorem Ac_sub_base_lower (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    let w₀ : X hcong :=
      (Lp.const (ENNReal.ofReal (betaBar hcong.β)) (torusMeasure d) 1, 0)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ w ∈ Kc hcong,
      ‖w.1‖ ^ betaBar hcong.β / C₁ - C₁ ≤
        (Ac hmon hcong hV w - Ac hmon hcong hV w₀) (w - w₀)
```


### `regularizedOperator`

The congestion operator regularized only in its value-function component.

```lean
noncomputable def regularizedOperator (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) (ε : ℝ) :
    X hcong → StrongDual ℝ (X hcong) :=
  Ac hmon hcong hV + ε • valueRegularizer hcong
```


### `isMonotoneOperator_regularized`

Nonnegative value regularization preserves monotonicity on the congestion domain.

```lean
theorem isMonotoneOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) {ε : ℝ} (hε : 0 ≤ ε) :
    IsMonotoneOperator (Kc hcong) (regularizedOperator hmon hcong hV ε)
```


### `regularizedOperator_lower`

The regularized difference controls both component energies with one fixed constant.

```lean
theorem regularizedOperator_lower (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    let w₀ : X hcong :=
      (Lp.const (ENNReal.ofReal (betaBar hcong.β)) (torusMeasure d) 1, 0)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ Kc hcong,
      ‖w.1‖ ^ betaBar hcong.β / C₁ + ε * ‖w.2‖ ^ gammaBar hcong.α hcong.β - C₁ ≤
        (regularizedOperator hmon hcong hV ε w -
          regularizedOperator hmon hcong hV ε w₀) (w - w₀)
```


### `isCoerciveOperator_regularized`

Every positive value regularization is coercive on the congestion domain.

```lean
theorem isCoerciveOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) {ε : ℝ} (hε : 0 < ε) :
    IsCoerciveOperator (Kc hcong) (regularizedOperator hmon hcong hV ε)
```


### `exists_regularized_weak_vi`

A positive regularization admits a weak variational solution in the closed constraint.

```lean
theorem exists_regularized_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ K hcong, ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV ε v (v - w)
```


### `exists_regularized_weak_vi_sequence`

Reciprocal positive parameters give a sequence of weak variational solutions.

```lean
theorem exists_regularized_weak_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    ∃ w : ℕ → X hcong, ∀ n, w n ∈ K hcong ∧ ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV (1 / ((n : ℝ) + 1)) v (v - w n)
```


## Proof ingredients and reuse

Domain convexity first transfers weighted energy to a density that dominates a
positive multiple of the old density, then applies convexity of the κ power to the
gradient. The truncation tests are explicit torus elements, with almost-everywhere
identities for all three cube representatives. Smooth perturbations use the
existing `ofSmooth` bridge, bounded smooth gradients, and the power-sum estimate.

The operator uses `SimplePower.cube_pairing_eq_integral` and the existing continuous
Lp pairings. Congestion integrability supplies the Hamiltonian and flux dual
exponents; the linear value-density terms use the existing exponent embeddings.

Coercivity uses `flux_lagrangian_lower`, `hamiltonian_hierarchy`, and
`base_point_bounds`. Lower powers 1 and β are absorbed into β+1, and the linear
momentum term into α. The existing density-energy norm identity and value
regularizer produce the product bound; the proof then reuses
`SimplePower.isCoerciveOperator_of_product_power_lower_bound` and
`AnalysisBase.Monotone.exists_weak_vi`.

# FGU-SP-OPERATOR proposal and final signatures

All proposed results below are proved with these signatures in the five allowed Lean
modules. No task statement was found false or weakened, and no extra hypothesis on
`H`, `DpH`, or `V` was introduced. This document records the final forms of the proposed statements and their
supporting lemmas.

The two abbreviations `X` and `K` use native torus spaces. Exactly three new
representative definitions occur in `Space.lean`: `densityRep`, `valueRep`, and
`gradientRep`. They pull the fixed native `Lp` representatives back through the
torus quotient. `Operator.lean` contains the single definition `A`; its other
constructions are local to proofs. `Regularized.lean` defines the value-only
pullback `valueRegularizer` and its perturbation `regularizedOperator`.

The small variant `isCoerciveOperator_of_product_power_lower_bound` handles two
different component powers at one base point. This is the form needed here;
the library's radial criterion instead asks for bounds at every base point.
The base point is `(Lp.const … 1, 0)`, the precise native-`Lp` version of `(1,0)`.

All declarations below live in `Papers.FerreiraGomesUcer2025.SimplePower`.
The displayed signatures use this context (unused variables are not included
in a declaration by Lean):

```lean
open MeasureTheory Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian AnalysisBase.Domains AnalysisBase.Monotone
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
```

Definitions and abbreviations are displayed with their bodies so that they are
fully reviewable. Theorem proof bodies are omitted.

## Space.lean

### `densityExponentFact`

The density exponent defines a normed `Lp` space.

```lean
instance densityExponentFact (hpow : HypothesisPowerGrowth H DpH) :
    Fact (1 ≤ ENNReal.ofReal (betaBar hpow.β)) :=
  ⟨ENNReal.one_le_ofReal.mpr (betaBar_gt_one hpow.hβ).le⟩
```

### `gradientExponentFact`

The Sobolev exponent defines a normed `Lp` space.

```lean
instance gradientExponentFact (hpow : HypothesisPowerGrowth H DpH) :
    Fact (1 ≤ ENNReal.ofReal (gammaBar hpow.α hpow.β)) :=
  ⟨ENNReal.one_le_ofReal.mpr (gammaBar_gt_one hpow.hα hpow.hβ).le⟩
```

### `X`

The product of density and value-function spaces used by the variational inequality.

```lean
abbrev X (hpow : HypothesisPowerGrowth H DpH) :=
  Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) ×
    AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal (gammaBar hpow.α hpow.β))
```

### `K`

The constraint is nonnegativity of the density class.

```lean
abbrev K (hpow : HypothesisPowerGrowth H DpH) : Set (X hpow) :=
  {w | 0 ≤ᵐ[torusMeasure d] (w.1 : UnitAddTorus (Fin d) → ℝ)}
```

### `reflexive_X`

The product space is reflexive in the form needed by `exists_strong_vi`.

```lean
theorem reflexive_X (hpow : HypothesisPowerGrowth H DpH) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X hpow))
```

### `convex_K`

The nonnegative density constraint is convex.

```lean
theorem convex_K (hpow : HypothesisPowerGrowth H DpH) : Convex ℝ (K hpow)
```

### `isClosed_K`

The nonnegative density constraint is norm closed.

```lean
theorem isClosed_K (hpow : HypothesisPowerGrowth H DpH) : IsClosed (K hpow)
```

### `basePoint_mem_K`

The constant density one and value function zero satisfy the constraint.

```lean
theorem basePoint_mem_K (hpow : HypothesisPowerGrowth H DpH) :
    (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0) ∈ K hpow
```

### `nonempty_K`

The admissible set is nonempty.

```lean
theorem nonempty_K (hpow : HypothesisPowerGrowth H DpH) : (K hpow).Nonempty
```

### `densityRep`

The fixed density representative in the paper's coordinate space.

```lean
def densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) : Field d :=
  fun x => w.1 (torusQuotient d (WithLp.toLp 2 x))
```

### `valueRep`

The fixed value-function representative in the paper's coordinate space.

```lean
def valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) : Field d :=
  fun x => AnalysisBase.Sobolev.Torus.value w.2 (torusQuotient d (WithLp.toLp 2 x))
```

### `gradientRep`

The fixed weak-gradient representative in the paper's coordinate space.

```lean
def gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) : Gradient d :=
  fun x i => AnalysisBase.Sobolev.Torus.gradient i w.2 (torusQuotient d (WithLp.toLp 2 x))
```

### `cubeToTorus_densityRep`

Transferring the density representative back to the torus recovers its chosen function.

```lean
@[simp] theorem cubeToTorus_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    cubeToTorus (densityRep hpow w) = (w.1 : UnitAddTorus (Fin d) → ℝ)
```

### `cubeToTorus_valueRep`

Transferring the value representative back to the torus recovers its chosen function.

```lean
@[simp] theorem cubeToTorus_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    cubeToTorus (valueRep hpow w) =
      (AnalysisBase.Sobolev.Torus.value w.2 : UnitAddTorus (Fin d) → ℝ)
```

### `cubeToTorus_gradientRep`

Transferring a gradient component back to the torus recovers its chosen function.

```lean
@[simp] theorem cubeToTorus_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (i : Fin d) :
    cubeToTorus (fun x => gradientRep hpow w x i) =
      (AnalysisBase.Sobolev.Torus.gradient i w.2 : UnitAddTorus (Fin d) → ℝ)
```

### `measurable_densityRep`

The fixed density representative is globally measurable.

```lean
theorem measurable_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    Measurable (densityRep hpow w)
```

### `measurable_valueRep`

The fixed value representative is globally measurable.

```lean
theorem measurable_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    Measurable (valueRep hpow w)
```

### `measurable_gradientRep`

The fixed weak gradient is globally measurable.

```lean
theorem measurable_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    Measurable (gradientRep hpow w)
```

### `memLp_densityRep`

The fixed density representative has the density exponent on the cube.

```lean
theorem memLp_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (betaBar hpow.β)) (densityRep hpow w)
```

### `memLp_valueRep`

The fixed value representative has the Sobolev exponent on the cube.

```lean
theorem memLp_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (valueRep hpow w)
```

### `memLp_gradientRep`

Every fixed gradient component has the Sobolev exponent on the cube.

```lean
theorem memLp_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) (i : Fin d) :
    MemLpPer (ENNReal.ofReal (gammaBar hpow.α hpow.β))
      (fun x => gradientRep hpow w x i)
```

### `densityRep_nonneg`

Admissible density representatives are nonnegative almost everywhere on the cube.

```lean
theorem densityRep_nonneg (hpow : HypothesisPowerGrowth H DpH) {w : X hpow}
    (hw : w ∈ K hpow) : ∀ᵐ x ∂cubeMeasure d, 0 ≤ densityRep hpow w x
```

### `hasWeakDerivPer_valueRep`

The chosen gradient satisfies the paper's periodic integration-by-parts equation.

```lean
theorem hasWeakDerivPer_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (i : Fin d) :
    HasWeakDerivPer i (valueRep hpow w) (fun x => gradientRep hpow w x i)
```

### `hasSobolevGradient_valueRep`

The chosen representatives form a Sobolev function in the challenge's sense.

```lean
theorem hasSobolevGradient_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    HasSobolevGradient (ENNReal.ofReal (gammaBar hpow.α hpow.β))
      (valueRep hpow w) (gradientRep hpow w)
```

### `solutionRegularity_representatives`

Every admissible pair yields all regularity required in the final paper statement.

```lean
theorem solutionRegularity_representatives (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w ∈ K hpow) :
    SolutionRegularity hpow.α hpow.β (densityRep hpow w) (valueRep hpow w)
      (gradientRep hpow w)
```

### `betaBar'_le_gammaBar`

The Sobolev exponent dominates the dual density exponent.

```lean
theorem betaBar'_le_gammaBar (hpow : HypothesisPowerGrowth H DpH) :
    betaBar' hpow.β ≤ gammaBar hpow.α hpow.β
```

### `gammaBar_conjExponent_le_betaBar`

The density exponent dominates the dual Sobolev exponent.

```lean
theorem gammaBar_conjExponent_le_betaBar (hpow : HypothesisPowerGrowth H DpH) :
    Real.conjExponent (gammaBar hpow.α hpow.β) ≤ betaBar hpow.β
```

### `memLp_densityDual_of_memLp_gradient`

On the unit cube, the Sobolev exponent embeds into the dual density exponent.

```lean
theorem memLp_densityDual_of_memLp_gradient (hpow : HypothesisPowerGrowth H DpH)
    {f : Field d} (hf : MemLpPer (ENNReal.ofReal (gammaBar hpow.α hpow.β)) f) :
    MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) f
```

### `memLp_gradientDual_of_memLp_density`

On the unit cube, the density exponent embeds into the dual Sobolev exponent.

```lean
theorem memLp_gradientDual_of_memLp_density (hpow : HypothesisPowerGrowth H DpH)
    {f : Field d} (hf : MemLpPer (ENNReal.ofReal (betaBar hpow.β)) f) :
    MemLpPer (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) f
```

### `memLp_valueRep_densityDual`

The value representative can be paired with every density class.

```lean
theorem memLp_valueRep_densityDual (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) (valueRep hpow w)
```

### `memLp_densityRep_gradientDual`

The density representative can be paired with every value-function class.

```lean
theorem memLp_densityRep_gradientDual (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β)))
      (densityRep hpow w)
```

### `periodic_densityRep`

The densityRep is integer-periodic because it factors through the quotient.

```lean
theorem periodic_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    IsPeriodic (densityRep hpow w)
```

### `eLpNorm_densityRep`

The cube and torus extended norms of the densityRep agree at every exponent.

```lean
theorem eLpNorm_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (p : ℝ≥0∞) :
    eLpNorm (densityRep hpow w) p (cubeMeasure d) =
      eLpNorm (w.1 : UnitAddTorus (Fin d) → ℝ) p (torusMeasure d)
```

### `periodic_valueRep`

The valueRep is integer-periodic because it factors through the quotient.

```lean
theorem periodic_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    IsPeriodic (valueRep hpow w)
```

### `eLpNorm_valueRep`

The cube and torus extended norms of the valueRep agree at every exponent.

```lean
theorem eLpNorm_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (p : ℝ≥0∞) :
    eLpNorm (valueRep hpow w) p (cubeMeasure d) =
      eLpNorm (AnalysisBase.Sobolev.Torus.value w.2 : UnitAddTorus (Fin d) → ℝ)
        p (torusMeasure d)
```

### `periodic_gradientRep`

The gradient representative is integer-periodic because it factors through the quotient.

```lean
theorem periodic_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    IsPeriodic (gradientRep hpow w)
```

### `eLpNorm_gradientRep`

The cube and torus extended norms of every gradient component agree.

```lean
theorem eLpNorm_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (i : Fin d) (p : ℝ≥0∞) :
    eLpNorm (fun x => gradientRep hpow w x i) p (cubeMeasure d) =
      eLpNorm (AnalysisBase.Sobolev.Torus.gradient i w.2 : UnitAddTorus (Fin d) → ℝ)
        p (torusMeasure d)
```

### `densityRep_add`

Fixed densityRep representatives commute with add almost everywhere.

```lean
theorem densityRep_add (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    densityRep hpow (w + z) =ᵐ[cubeMeasure d]
      fun x => densityRep hpow w x + densityRep hpow z x
```

### `densityRep_sub`

Fixed densityRep representatives commute with sub almost everywhere.

```lean
theorem densityRep_sub (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    densityRep hpow (w - z) =ᵐ[cubeMeasure d]
      fun x => densityRep hpow w x - densityRep hpow z x
```

### `densityRep_smul`

Fixed densityRep representatives commute with smul almost everywhere.

```lean
theorem densityRep_smul (hpow : HypothesisPowerGrowth H DpH) (c : ℝ) (w : X hpow) :
    densityRep hpow (c • w) =ᵐ[cubeMeasure d] fun x => c • densityRep hpow w x
```

### `valueRep_add`

Fixed valueRep representatives commute with add almost everywhere.

```lean
theorem valueRep_add (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    valueRep hpow (w + z) =ᵐ[cubeMeasure d] fun x => valueRep hpow w x + valueRep hpow z x
```

### `valueRep_sub`

Fixed valueRep representatives commute with sub almost everywhere.

```lean
theorem valueRep_sub (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    valueRep hpow (w - z) =ᵐ[cubeMeasure d] fun x => valueRep hpow w x - valueRep hpow z x
```

### `valueRep_smul`

Fixed valueRep representatives commute with smul almost everywhere.

```lean
theorem valueRep_smul (hpow : HypothesisPowerGrowth H DpH) (c : ℝ) (w : X hpow) :
    valueRep hpow (c • w) =ᵐ[cubeMeasure d] fun x => c • valueRep hpow w x
```

### `gradientRep_add`

Fixed gradient representatives commute with add almost everywhere.

```lean
theorem gradientRep_add (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    gradientRep hpow (w + z) =ᵐ[cubeMeasure d]
      fun x => gradientRep hpow w x + gradientRep hpow z x
```

### `gradientRep_sub`

Fixed gradient representatives commute with sub almost everywhere.

```lean
theorem gradientRep_sub (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    gradientRep hpow (w - z) =ᵐ[cubeMeasure d]
      fun x => gradientRep hpow w x - gradientRep hpow z x
```

### `gradientRep_smul`

Fixed gradient representatives commute with smul almost everywhere.

```lean
theorem gradientRep_smul (hpow : HypothesisPowerGrowth H DpH) (c : ℝ) (w : X hpow) :
    gradientRep hpow (c • w) =ᵐ[cubeMeasure d] fun x => c • gradientRep hpow w x
```

### `densityRep_segment`

Fixed densityRep representatives commute with affine segments almost everywhere.

```lean
theorem densityRep_segment (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) (t : ℝ) :
    densityRep hpow ((1 - t) • w + t • z) =ᵐ[cubeMeasure d]
      fun x => (1 - t) • densityRep hpow w x + t • densityRep hpow z x
```

### `valueRep_segment`

Fixed valueRep representatives commute with affine segments almost everywhere.

```lean
theorem valueRep_segment (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) (t : ℝ) :
    valueRep hpow ((1 - t) • w + t • z) =ᵐ[cubeMeasure d]
      fun x => (1 - t) • valueRep hpow w x + t • valueRep hpow z x
```

### `gradientRep_segment`

Fixed gradientRep representatives commute with affine segments almost everywhere.

```lean
theorem gradientRep_segment (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) (t : ℝ) :
    gradientRep hpow ((1 - t) • w + t • z) =ᵐ[cubeMeasure d]
      fun x => (1 - t) • gradientRep hpow w x + t • gradientRep hpow z x
```

### `densityRep_basePoint`

The reference pair has density one almost everywhere.

```lean
theorem densityRep_basePoint (hpow : HypothesisPowerGrowth H DpH) :
    densityRep hpow (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
      =ᵐ[cubeMeasure d] fun _ => 1
```

### `valueRep_basePoint`

The reference pair has value function zero almost everywhere.

```lean
theorem valueRep_basePoint (hpow : HypothesisPowerGrowth H DpH) :
    valueRep hpow (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
      =ᵐ[cubeMeasure d] fun _ => 0
```

### `gradientRep_basePoint`

The reference pair has gradient zero almost everywhere.

```lean
theorem gradientRep_basePoint (hpow : HypothesisPowerGrowth H DpH) :
    gradientRep hpow (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
      =ᵐ[cubeMeasure d] fun _ => 0
```

### `integrable_densityRep_rpow`

The density energy of an admissible pair is integrable.

```lean
theorem integrable_densityRep_rpow (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w ∈ K hpow) :
    Integrable (fun x => densityRep hpow w x ^ betaBar hpow.β) (cubeMeasure d)
```

### `integral_densityRep_rpow`

The density energy is exactly the corresponding power of the density norm.

```lean
theorem integral_densityRep_rpow (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w ∈ K hpow) :
    (∫ x, densityRep hpow w x ^ betaBar hpow.β ∂cubeMeasure d) =
      ‖w.1‖ ^ betaBar hpow.β
```

## Operator.lean

### `cube_pairing_eq_integral`

A native continuous `Lp` pairing agrees with its cube integral.

```lean
theorem cube_pairing_eq_integral {d : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {f g : Field d} (hf : MemLpPer p f) (v : Lp ℝ q (torusMeasure d))
    (hg : cubeToTorus g = (v : UnitAddTorus (Fin d) → ℝ)) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d) p q
      (((cubeToTorus_memLp_iff f p).mpr hf).toLp (cubeToTorus f)) v =
        ∫ x, f x * g x ∂cubeMeasure d
```

### `memLp_densityCoefficient`

The density coefficient belongs to the dual density space.

```lean
theorem memLp_densityCoefficient {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    MemLpPer (ENNReal.ofReal (betaBar' hpow.β))
      (fun x => -valueRep hpow w x -
        Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x)
```

### `integrable_operator_terms`

Each of the three terms defining the operator is integrable.

```lean
theorem integrable_operator_terms {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) (z : X hpow) :
    Integrable (fun x => (-valueRep hpow w x -
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
        densityRep hpow z x) (cubeMeasure d) ∧
    Integrable (fun x => dotProduct
      (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow z x)) (cubeMeasure d) ∧
    Integrable (fun x => (densityRep hpow w x - 1) * valueRep hpow z x)
      (cubeMeasure d)
```

### `integrable_operator_integrand`

The full formula is integrable, so none of its integrals is a totalized junk value.

```lean
theorem integrable_operator_integrand {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) (z : X hpow) :
    Integrable (fun x => (-valueRep hpow w x -
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
        densityRep hpow z x +
      dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow z x) +
      (densityRep hpow w x - 1) * valueRep hpow z x) (cubeMeasure d)
```

### `exists_operator_functional`

The integral formula defines a bounded linear functional in the test pair.

```lean
theorem exists_operator_functional {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    ∃ L : StrongDual ℝ (X hpow), ∀ z : X hpow,
      L z = ∫ x, (-valueRep hpow w x -
        Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
          densityRep hpow z x +
        dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
          (gradientRep hpow z x) +
        (densityRep hpow w x - 1) * valueRep hpow z x ∂cubeMeasure d
```

### `A`

The mean-field game operator on nonnegative densities, extended by zero elsewhere.

```lean
def A {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    (w : X hpow) : StrongDual ℝ (X hpow) := by
  classical
  exact if hw : w ∈ K hpow then (exists_operator_functional hmon hpow hV hw).choose else 0
```

### `A_apply`

On the admissible set the operator is the prescribed single cube integral.

```lean
theorem A_apply {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) (z : X hpow) :
    A hmon hpow hV w z = ∫ x, (-valueRep hpow w x -
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
        densityRep hpow z x +
      dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow z x) +
      (densityRep hpow w x - 1) * valueRep hpow z x ∂cubeMeasure d
```

### `A_of_not_mem`

Off the nonnegative cone the total operator is zero.

```lean
theorem A_of_not_mem {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∉ K hpow) : A hmon hpow hV w = 0
```

### `A_sub_base`

At density one and zero value function, the difference pairing cancels `u` and `V`. The resulting coercivity integrand is integrable.

```lean
theorem A_sub_base {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    let w₀ : X hpow := (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
    let f : Field d := fun x =>
      (dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
          (gradientRep hpow w x) -
        densityRep hpow w x * Hfin H x (gradientRep hpow w x) (densityRep hpow w x)) +
        Hfin H x (gradientRep hpow w x) (densityRep hpow w x) +
        densityRep hpow w x * H x 0 1 - H x 0 1 -
        dotProduct (DpH x 0 1) (gradientRep hpow w x)
    Integrable f (cubeMeasure d) ∧
      (A hmon hpow hV w - A hmon hpow hV w₀) (w - w₀) =
        ∫ x, f x ∂cubeMeasure d
```

## OperatorMonotone.lean

### `operator_integrand_difference_nonneg`

The operator's difference pairing is nonnegative at almost every spatial point.

```lean
theorem operator_integrand_difference_nonneg {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ (m₁ m₂ u₁ u₂ V : ℝ) (p₁ p₂ : Point d),
      0 ≤ m₁ → 0 ≤ m₂ →
      0 ≤ ((-u₁ - Hfin H x p₁ m₁ + V) * (m₁ - m₂) +
        dotProduct (JsimpleExt DpH x p₁ m₁) (p₁ - p₂) + (m₁ - 1) * (u₁ - u₂)) -
        ((-u₂ - Hfin H x p₂ m₂ + V) * (m₁ - m₂) +
        dotProduct (JsimpleExt DpH x p₂ m₂) (p₁ - p₂) + (m₂ - 1) * (u₁ - u₂))
```

### `isMonotoneOperator_A`

The mean-field game operator is monotone on nonnegative densities.

```lean
theorem isMonotoneOperator_A {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    AnalysisBase.Monotone.IsMonotoneOperator (K hpow) (A hmon hpow hV)
```

## OperatorHemicontinuous.lean

### `operator_integrand_segment_continuous`

Every operator integrand is continuous along segments with nonnegative densities.

```lean
theorem operator_integrand_segment_continuous {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ (m₀ m₁ u₀ u₁ V η ν : ℝ) (p₀ p₁ q : Point d),
      0 ≤ m₀ → 0 ≤ m₁ →
      ContinuousOn (fun t : ℝ =>
        (-((1 - t) * u₀ + t * u₁) -
          Hfin H x ((1 - t) • p₀ + t • p₁) ((1 - t) * m₀ + t * m₁) + V) * η +
        dotProduct (JsimpleExt DpH x ((1 - t) • p₀ + t • p₁)
          ((1 - t) * m₀ + t * m₁)) q +
        (((1 - t) * m₀ + t * m₁) - 1) * ν) (Icc 0 1)
```

### `continuousOn_integral_operator_segment`

Dominated convergence gives continuity of the integrated operator pairing along segments.

```lean
theorem continuousOn_integral_operator_segment {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m₀ m₁ u₀ u₁ V η ν : Field d} {p₀ p₁ q : Gradient d}
    (hm₀ : MemLp m₀ (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hm₁ : MemLp m₁ (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hu₀ : MemLp u₀ (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hu₁ : MemLp u₁ (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hη : MemLp η (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hν : MemLp ν (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hp₀ : MemLp p₀ (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hp₁ : MemLp p₁ (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hq : MemLp q (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hn₀ : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m₀ x)
    (hn₁ : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m₁ x) :
    ContinuousOn (fun t : ℝ => ∫ x,
      (-((1 - t) * u₀ x + t * u₁ x) -
        Hfin H x ((1 - t) • p₀ x + t • p₁ x) ((1 - t) * m₀ x + t * m₁ x) + V x) *
        η x +
      dotProduct (JsimpleExt DpH x ((1 - t) • p₀ x + t • p₁ x)
        ((1 - t) * m₀ x + t * m₁ x)) (q x) +
      (((1 - t) * m₀ x + t * m₁ x) - 1) * ν x ∂cubeMeasure d) (Icc 0 1)
```

### `isHemicontinuousOperator_A`

The mean-field game operator is hemicontinuous on nonnegative densities.

```lean
theorem isHemicontinuousOperator_A {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    AnalysisBase.Monotone.IsHemicontinuousOperator (K hpow) (A hmon hpow hV)
```

## Regularized.lean

### `lagrangian_lower`

The density-weighted Legendre expression controls the density power, including at zero.

```lean
theorem lagrangian_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      m ^ (hpow.β + 1) / hpow.C - hpow.C * m ≤
        dotProduct (JsimpleExt DpH x p m) p - m * Hfin H x p m
```

### `coercivity_integrand_lower`

Uniform absorption of the base-point terms leaves a positive density power.

```lean
theorem coercivity_integrand_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      m ^ (hpow.β + 1) / C₁ - C₁ ≤
        (dotProduct (JsimpleExt DpH x p m) p - m * Hfin H x p m) +
          Hfin H x p m + m * H x 0 1 - H x 0 1 - dotProduct (DpH x 0 1) p
```

### `isCoerciveOperator_of_product_power_lower_bound`

Distinct superlinear powers of the two component norms give product coercivity. Only one base point is needed, as in the definition of coercivity.

```lean
theorem isCoerciveOperator_of_product_power_lower_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set (X × Y)} {A : X × Y → StrongDual ℝ (X × Y)}
    {w₀ : X × Y} (hw₀ : w₀ ∈ K) {p q a b C : ℝ}
    (hp : 1 < p) (hq : 1 < q) (ha : 0 < a) (hb : 0 < b)
    (hbound : ∀ w ∈ K, a * ‖w.1‖ ^ p + b * ‖w.2‖ ^ q - C ≤
      (A w - A w₀) (w - w₀)) :
    IsCoerciveOperator K A
```

### `valueRegularizer`

The torus regularizer pulled back by the value-function projection, with no density term.

```lean
noncomputable def valueRegularizer (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) : StrongDual ℝ (X hpow) :=
  (AnalysisBase.Sobolev.Torus.regularizer (gammaBar_gt_one hpow.hα hpow.hβ) w.2).comp
    (ContinuousLinearMap.snd ℝ _ _)
```

### `valueRegularizer_apply`

Only the value components enter the regularizer pairing.

```lean
theorem valueRegularizer_apply (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    valueRegularizer hpow w z =
      AnalysisBase.Sobolev.Torus.regularizer (gammaBar_gt_one hpow.hα hpow.hβ) w.2 z.2
```

### `isMonotoneOperator_valueRegularizer`

The value-function regularizer is monotone on the admissible product set.

```lean
theorem isMonotoneOperator_valueRegularizer (hpow : HypothesisPowerGrowth H DpH) :
    IsMonotoneOperator (K hpow) (valueRegularizer hpow)
```

### `isHemicontinuousOperator_valueRegularizer`

The value-function regularizer is hemicontinuous on the admissible product set.

```lean
theorem isHemicontinuousOperator_valueRegularizer (hpow : HypothesisPowerGrowth H DpH) :
    IsHemicontinuousOperator (K hpow) (valueRegularizer hpow)
```

### `norm_snd_rpow_le_valueRegularizer_self`

The regularizer energy controls the full value-function Sobolev norm.

```lean
theorem norm_snd_rpow_le_valueRegularizer_self (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) :
    ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ valueRegularizer hpow w w
```

### `valueRegularizer_eq_zero_of_snd_eq_zero`

A zero value function gives the zero regularizer, regardless of its density.

```lean
theorem valueRegularizer_eq_zero_of_snd_eq_zero (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w.2 = 0) : valueRegularizer hpow w = 0
```

### `valueRegularizer_sub_base`

Subtraction of a base point with zero value function leaves the full regularizer energy.

```lean
theorem valueRegularizer_sub_base (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) {w₀ : X hpow} (hw₀ : w₀.2 = 0) :
    (valueRegularizer hpow w - valueRegularizer hpow w₀) (w - w₀) =
      valueRegularizer hpow w w
```

### `A_sub_base_lower`

The unregularized difference pairing controls the density norm at the reference pair.

```lean
theorem A_sub_base_lower (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    let w₀ : X hpow :=
      (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d) 1, 0)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ w ∈ K hpow,
      ‖w.1‖ ^ betaBar hpow.β / C₁ - C₁ ≤
        (A hmon hpow hV w - A hmon hpow hV w₀) (w - w₀)
```

### `regularizedOperator`

The paper's regularized operator adds a Sobolev term only in the value function.

```lean
noncomputable def regularizedOperator (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) (ε : ℝ) :
    X hpow → StrongDual ℝ (X hpow) :=
  A hmon hpow hV + ε • valueRegularizer hpow
```

### `isMonotoneOperator_regularized`

Nonnegative value-function regularization preserves monotonicity.

```lean
theorem isMonotoneOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {ε : ℝ} (hε : 0 ≤ ε) :
    IsMonotoneOperator (K hpow) (regularizedOperator hmon hpow hV ε)
```

### `isHemicontinuousOperator_regularized`

Value-function regularization preserves hemicontinuity for every real parameter.

```lean
theorem isHemicontinuousOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) (ε : ℝ) :
    IsHemicontinuousOperator (K hpow) (regularizedOperator hmon hpow hV ε)
```

### `regularizedOperator_lower`

The regularized difference pairing controls both component energies. The constant is independent of the nonnegative regularization parameter.

```lean
theorem regularizedOperator_lower (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    let w₀ : X hpow :=
      (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d) 1, 0)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
      ‖w.1‖ ^ betaBar hpow.β / C₁ + ε * ‖w.2‖ ^ gammaBar hpow.α hpow.β - C₁ ≤
        (regularizedOperator hmon hpow hV ε w -
          regularizedOperator hmon hpow hV ε w₀) (w - w₀)
```

### `isCoerciveOperator_regularized`

Every positive value-function regularization is coercive on the admissible set.

```lean
theorem isCoerciveOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {ε : ℝ} (hε : 0 < ε) :
    IsCoerciveOperator (K hpow) (regularizedOperator hmon hpow hV ε)
```

### `exists_regularized_vi`

The paper's value-only regularized variational inequality has a solution for every positive parameter.

```lean
theorem exists_regularized_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ K hpow, ∀ v ∈ K hpow,
      0 ≤ regularizedOperator hmon hpow hV ε w (v - w)
```

### `exists_regularized_vi_sequence`

Choosing a solution at each reciprocal positive integer gives the sequence used in the vanishing-regularization argument.

```lean
theorem exists_regularized_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ w : ℕ → X hpow, ∀ n, w n ∈ K hpow ∧ ∀ v ∈ K hpow,
      0 ≤ regularizedOperator hmon hpow hV (1 / ((n : ℝ) + 1)) (w n) (v - w n)
```

## Private supporting lemmas

These implementation lemmas are also proved; their exact source signatures are
listed for completeness.

### `measurable_quotient`

The coordinate-to-torus quotient map is measurable.

```lean
private theorem measurable_quotient (d : ℕ) :
    Measurable (fun x : Point d => torusQuotient d (WithLp.toLp 2 x))
```

### `ae_quotient`

Almost-everywhere equality of torus functions transfers to their cube pullbacks.

```lean
private theorem ae_quotient {f g : UnitAddTorus (Fin d) → ℝ}
    (h : f =ᵐ[torusMeasure d] g) :
    (fun x => f (torusQuotient d (WithLp.toLp 2 x))) =ᵐ[cubeMeasure d]
      (fun x => g (torusQuotient d (WithLp.toLp 2 x)))
```

### `norm_segment_le`

The norm along a convex segment is bounded by the sum of the endpoint norms.

```lean
private lemma norm_segment_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (a b : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(1 - t) • a + t • b‖ ≤ ‖a‖ + ‖b‖
```

### `absorb_lower_power`

Any nonnegative lower power is bounded by a prescribed positive multiple of a larger power plus a finite constant.

```lean
private lemma absorb_lower_power {p q a C : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (ha : 0 < a) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 0 ≤ x → C * x ^ p ≤ a * x ^ q + D
```

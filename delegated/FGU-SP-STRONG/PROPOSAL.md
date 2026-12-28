# FGU-SP-STRONG proposal

All declarations are in `Papers.FerreiraGomesUcer2025.SimplePower`. The signatures
below use this common context (the proof module uses the same section variables):

```lean
open MeasureTheory Filter Set
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian StationaryMFGChallenge.Solutions.Strong
open AnalysisBase.Domains

variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
```

Here `hpow` contains the paper's exponents and growth constants, and `hV` is the
potential assumption already used by `A` and `regularizedOperator`. No new
hypothesis is imposed on the main challenge. The conclusions below hold for
every real regularization parameter when the variational inequality holds;
in particular they hold for every nonnegative parameter requested in the task.

## 1. Hamilton–Jacobi inequality

`hjb_inequality_of_vi`: the finite Hamilton–Jacobi residual is nonpositive almost
everywhere. The proof tests nonnegative measurable indicators lifted into the
density space.

```lean
theorem hjb_inequality_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x ≤ 0
```

## 2. Complementarity and equality on positive density

`hjb_complementarity_of_vi`: the density times the HJB residual is integrable,
zero almost everywhere, and has integral zero. Testing the admissible zero-density
pair suffices after result 1; localized multiplicative perturbations are unnecessary.

```lean
theorem hjb_complementarity_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    let f : Field d := fun x => densityRep hpow w x * (valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x)
    Integrable f (cubeMeasure d) ∧ (∀ᵐ x ∂cubeMeasure d, f x = 0) ∧
      (∫ x, f x ∂cubeMeasure d) = 0
```

`hjb_eq_of_density_pos_of_vi`: the HJB residual vanishes wherever the density is
positive, outside a null set.

```lean
theorem hjb_eq_of_density_pos_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, 0 < densityRep hpow w x → valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x = 0
```

## 3. Transport equation for every Sobolev test

`transport_of_vi`: the transport integrand is integrable and its integral plus
the value regularizer pairing is zero. The representative of the test is written
as the representative of `(0, ν)` in the existing product space.

```lean
theorem transport_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hpow.α hpow.β))) :
    let f : Field d := fun x =>
      (densityRep hpow w x - 1) * valueRep hpow (0, ν) x +
        dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
          (gradientRep hpow (0, ν) x)
    Integrable f (cubeMeasure d) ∧
      (∫ x, f x ∂cubeMeasure d) + ε *
        AnalysisBase.Sobolev.Torus.regularizer
          (gammaBar_gt_one hpow.hα hpow.hβ) w.2 ν = 0
```

## 4. Challenge solution predicates at ε = 0

`strongSolution_of_vi`: an unregularized variational solution has the required
regularity and satisfies both exact challenge predicates. Regularity is reused
from `solutionRegularity_representatives` in `Space.lean`, valid for every `w ∈ K`.
The transport assertion includes flux integrability, and smooth periodic tests
are embedded into `W1p` using the existing smooth-function bridge.

```lean
theorem strongSolution_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ A hmon hpow hV w (v - w)) :
    SolutionRegularity hpow.α hpow.β (densityRep hpow w) (valueRep hpow w)
      (gradientRep hpow w) ∧
    IsStrongSolution_HJB V H (gradientRep hpow w) (densityRep hpow w) (valueRep hpow w) ∧
    IsStrongSolution_Transport (JsimpleExt DpH) (gradientRep hpow w) (densityRep hpow w)
```

## 5. Energy integrability and identity

`integrable_energy_terms`: each term of the energy is integrable for any admissible
pair, independently of the variational inequality.

```lean
theorem integrable_energy_terms (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    Integrable (valueRep hpow w) (cubeMeasure d) ∧
    Integrable (fun x => densityRep hpow w x *
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x)) (cubeMeasure d) ∧
    Integrable (fun x => dotProduct
      (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow w x)) (cubeMeasure d) ∧
    Integrable (fun x => V x * densityRep hpow w x) (cubeMeasure d)
```

`energy_identity_of_vi`: the full energy integrand is integrable, and its integral
plus the regularizer energy is zero. Testing the variational inequality with zero
and twice the solution gives the same identity directly by cancellation.

```lean
theorem energy_identity_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    let f : Field d := fun x => -valueRep hpow w x - densityRep hpow w x *
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) +
      dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow w x) + V x * densityRep hpow w x
    Integrable f (cubeMeasure d) ∧
      0 = (∫ x, f x ∂cubeMeasure d) + ε *
        AnalysisBase.Sobolev.Torus.regularizer
          (gammaBar_gt_one hpow.hα hpow.hβ) w.2 w.2
```

No statement in the task has been found false. The shorter tests and the direct
smooth embedding change the proof route only, not any requested conclusion.

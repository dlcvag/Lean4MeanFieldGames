# Congestion transport: result signatures

All results below are proved in `Congestion/Transport.lean`. They use the
unchanged challenge definitions. The product space, nonnegative cone, and
representatives are reused from `SimplePower` through `spaceData`.

The argument first truncates the density, then scales the value perturbation.
The Hamiltonian contribution is bounded below by `-δ * b`, with `b` independent
of `0 < δ ≤ 1`. Thus its error tends to zero by scalar continuity; no limit of
the perturbed Hamiltonian at vacuum is assumed. Both flux limits use dominated
convergence and retain the possibly nonzero flux at zero density. Positive
scalings of both `ν` and `-ν` give the two signs. Smooth density extends the
identity to all Sobolev tests.

The conclusions hold for any real regularization parameter once the displayed
weak inequality is supplied. No sign assumption is needed for these deductions.
This strengthens the requested `ε ≥ 0` form without adding any hypothesis.
The energy identity uses the raw real Hamiltonian multiplied by the density;
this is independent of its assigned value at vacuum.

The exact signatures use this common Lean context:

```lean
import Mathlib
import Papers.FerreiraGomesUcer2025.Congestion.HJEquality
import AnalysisBase.Sobolev.TorusDensity
open MeasureTheory Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian StationaryMFGChallenge.Solutions.Strong
open AnalysisBase.Domains
namespace Papers.FerreiraGomesUcer2025.Congestion
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
```

All public target signatures were proposed before their proofs. The following
inventory includes the final internal helper signatures as well.

## Public results

### `truncationAddSmooth_mem_Kc_of_weak_vi`

Every smooth periodic value perturbation is admissible after positive density truncation, using the previously proved solution weighted regularity.

```lean
theorem truncationAddSmooth_mem_Kc_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    {δ : ℝ} (hδ : 0 < δ) (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    truncationAddSmooth hcong w δ φ ∈ Kc hcong
```

### `integrable_transport`

The transport integrand is integrable for every Sobolev test and every nonnegative density pair. No variational inequality is needed for this fact.

```lean
theorem integrable_transport
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ K hcong)
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))) :
    Integrable (fun x => (densityRep hcong w x - 1) * valueRep hcong (0, ν) x +
      dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong (0, ν) x)) (cubeMeasure d)
```

### `truncated_transport_lower_bound`

Testing the weak inequality with the truncated pair gives a lower bound `-δ * b` for the nonlinear transport pairing. The constant is independent of `0 < δ ≤ 1`, so the error vanishes without taking a Hamiltonian limit at vacuum.

```lean
theorem truncated_transport_lower_bound
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)))
    (hν : MemLp (gradientRep hcong (0, ν)) ⊤ (cubeMeasure d)) :
    ∃ b : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      -δ * b ≤ (∫ x, (max (densityRep hcong w x) δ - 1) *
        valueRep hcong (0, ν) x + dotProduct
        (J x (gradientRep hcong w x + gradientRep hcong (0, ν) x)
          (max (densityRep hcong w x) δ)) (gradientRep hcong (0, ν) x)
        ∂cubeMeasure d) + ε * AnalysisBase.Sobolev.Torus.regularizer
          (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) (w.2 + ν) ν
```

### `transport_perturbation_nonneg`

After the density truncation tends to zero, the nonlinear transport pairing with momentum `Du + Dν` is nonnegative for every Sobolev perturbation with essentially bounded gradient.

```lean
theorem transport_perturbation_nonneg
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)))
    (hν : MemLp (gradientRep hcong (0, ν)) ⊤ (cubeMeasure d)) :
    0 ≤ (∫ x, (densityRep hcong w x - 1) * valueRep hcong (0, ν) x +
      dotProduct (J x (gradientRep hcong w x + gradientRep hcong (0, ν) x)
        (densityRep hcong w x)) (gradientRep hcong (0, ν) x) ∂cubeMeasure d) +
      ε * AnalysisBase.Sobolev.Torus.regularizer
        (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) (w.2 + ν) ν
```

### `exists_transport_functional`

The unshifted transport integral is a continuous linear functional of the Sobolev test. The flux has the dual gradient exponent and the density pairs continuously with the value.

```lean
theorem exists_transport_functional
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ K hcong) :
    ∃ L : StrongDual ℝ (AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))),
      ∀ ν, L ν = ∫ x,
        (densityRep hcong w x - 1) * valueRep hcong (0, ν) x +
        dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
          (gradientRep hcong (0, ν) x) ∂cubeMeasure d
```

### `transport_of_weak_vi`

Every Sobolev test satisfies the regularized transport identity, with integrability stated explicitly. This is the main result of the packet.

```lean
theorem transport_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))) :
    let f : Field d := fun x =>
      (densityRep hcong w x - 1) * valueRep hcong (0, ν) x +
        dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
          (gradientRep hcong (0, ν) x)
    Integrable f (cubeMeasure d) ∧
      (∫ x, f x ∂cubeMeasure d) + ε *
        AnalysisBase.Sobolev.Torus.regularizer
          (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) w.2 ν = 0
```

### `strongSolution_transport_of_weak_vi`

At zero regularization the representatives satisfy exactly the challenge transport predicate, including integrability of the entire flux.

```lean
theorem strongSolution_transport_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ Ac hmon hcong hV v (v - w)) :
    IsStrongSolution_Transport J (gradientRep hcong w) (densityRep hcong w)
```

### `strongSolution_of_weak_vi`

Combine transport with the preceding packet’s Hamilton–Jacobi predicate and the existing representative regularity to obtain the full challenge strong-solution predicate.

```lean
theorem strongSolution_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ Ac hmon hcong hV v (v - w)) :
    SolutionRegularity hcong.α hcong.β (densityRep hcong w)
      (valueRep hcong w) (gradientRep hcong w) ∧
    IsStrongSolution V H J (gradientRep hcong w)
      (densityRep hcong w) (valueRep hcong w)
```

### `integrable_energy_terms_of_weak_vi`

All four energy terms are integrable. The real product `m * H` equals `(V-u) * m` almost everywhere, and vanishes at vacuum regardless of the assigned value of `H x p 0`.

```lean
theorem integrable_energy_terms_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    Integrable (valueRep hcong w) (cubeMeasure d) ∧
    Integrable (fun x => densityRep hcong w x *
      H x (gradientRep hcong w x) (densityRep hcong w x)) (cubeMeasure d) ∧
    Integrable (fun x => dotProduct
      (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong w x)) (cubeMeasure d) ∧
    Integrable (fun x => V x * densityRep hcong w x) (cubeMeasure d)
```

### `energy_identity_of_weak_vi`

Testing transport by `u` and using Hamilton–Jacobi complementarity gives the regularized energy identity.

```lean
theorem energy_identity_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    let f : Field d := fun x =>
      -valueRep hcong w x - densityRep hcong w x *
        H x (gradientRep hcong w x) (densityRep hcong w x) +
      dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong w x) + V x * densityRep hcong w x
    Integrable f (cubeMeasure d) ∧
      0 = (∫ x, f x ∂cubeMeasure d) + ε *
        AnalysisBase.Sobolev.Torus.regularizer
          (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) w.2 w.2
```

## Internal supporting results

### `memLp_mul_norm_rpow`

Hölder multiplication for two nonnegative real powers, allowing a zero power through an infinite intermediate exponent. This handles the congestion endpoint `τ = 1`.

```lean
private theorem memLp_mul_norm_rpow {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Point d → E} {g : Point d → F} {p q r a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a / p + b / q = 1 / r)
    (hf : MemLp f (ENNReal.ofReal p) (cubeMeasure d))
    (hg : MemLp g (ENNReal.ofReal q) (cubeMeasure d)) :
    MemLp (fun x => ‖f x‖ ^ a * ‖g x‖ ^ b)
      (ENNReal.ofReal r) (cubeMeasure d)
```

### `exists_flux_majorant`

One integrable function dominates every flux pairing with `0 ≤ a ≤ ‖m‖+1` and `‖r‖ ≤ ‖p‖+‖q‖`. The same bound is used in both limiting arguments.

```lean
private theorem exists_flux_majorant (hcong : HypothesisCongestionGrowth H DpH J)
    {m : Field d} {p q : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hp : MemLp p (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hq : MemLp q (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d)) :
    ∃ B : Field d, Integrable B (cubeMeasure d) ∧
      ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, ∀ r : Point d,
        0 ≤ a → a ≤ ‖m x‖ + 1 → ‖r‖ ≤ ‖p x‖ + ‖q x‖ →
        ‖dotProduct (J x r a) (q x)‖ ≤ B x
```

### `truncation_add_mem_Kc`

Positive truncation is admissible after any bounded-gradient Sobolev perturbation. These perturbations include smooth tests and are stable under scalar multiplication.

```lean
private theorem truncation_add_mem_Kc
    (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ K hcong) {δ : ℝ} (hδ : 0 < δ)
    (henergy : MemLp (fun x => ‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong w x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)))
    (hν : MemLp (gradientRep hcong (0, ν)) ⊤ (cubeMeasure d)) :
    ((truncation hcong w δ).1, w.2 + ν) ∈ Kc hcong
```

### `tendsto_transport_pairing`

Dominated convergence for transport integrals along measurable density and momentum sequences within the uniform majorant. The continuous flux extension is used on the closed density half-space.

```lean
private theorem tendsto_transport_pairing
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    {m ν mlim : Field d} {p q plim : Gradient d}
    {a : ℕ → Field d} {r : ℕ → Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hp : MemLp p (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hq : MemLp q (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hν : MemLp ν (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hameas : ∀ n, AEStronglyMeasurable (a n) (cubeMeasure d))
    (hrmeas : ∀ n, AEStronglyMeasurable (r n) (cubeMeasure d))
    (hb : ∀ n, ∀ᵐ x ∂cubeMeasure d,
      0 ≤ a n x ∧ a n x ≤ ‖m x‖ + 1 ∧ ‖r n x‖ ≤ ‖p x‖ + ‖q x‖)
    (hlim : ∀ᵐ x ∂cubeMeasure d,
      Tendsto (fun n => a n x) atTop (𝓝 (mlim x)) ∧
      Tendsto (fun n => r n x) atTop (𝓝 (plim x)))
    (hmlim0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ mlim x) :
    Tendsto (fun n => ∫ x,
      (a n x - 1) * ν x + dotProduct (J x (r n x) (a n x)) (q x)
        ∂cubeMeasure d) atTop
      (𝓝 (∫ x, (mlim x - 1) * ν x +
        dotProduct (J x (plim x) (mlim x)) (q x) ∂cubeMeasure d))
```

### `functional_eq_zero_of_bounded_gradient_tests`

A continuous linear functional vanishing on all bounded-gradient tests vanishes on the entire Sobolev space, by density of smooth periodic functions.

```lean
private theorem functional_eq_zero_of_bounded_gradient_tests
    (hcong : HypothesisCongestionGrowth H DpH J)
    (L : StrongDual ℝ (AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))))
    (hz : ∀ ν, MemLp (gradientRep hcong (0, ν)) ⊤ (cubeMeasure d) → L ν = 0)
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))) :
    L ν = 0
```

### `continuous_regularizer_line`

The value regularizer pairing is continuous along an affine line, using continuity of the library’s Lp duality map.

```lean
private theorem continuous_regularizer_line {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u ν : AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal p)) :
    Continuous (fun t : ℝ =>
      AnalysisBase.Sobolev.Torus.regularizer hp (u + t • ν) ν)
```

### `transport_pairing_nonneg`

Positive scalar perturbations tend to zero and give a nonnegative unshifted transport pairing. Applying this to both a test and its negative yields equality.

```lean
private theorem transport_pairing_nonneg
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)))
    (hν : MemLp (gradientRep hcong (0, ν)) ⊤ (cubeMeasure d)) :
    0 ≤ (∫ x, (densityRep hcong w x - 1) * valueRep hcong (0, ν) x +
      dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong (0, ν) x) ∂cubeMeasure d) +
      ε * AnalysisBase.Sobolev.Torus.regularizer
        (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) w.2 ν
```

# FGU-CG-APRIORI proposal

The density and Sobolev spaces and representatives are the existing congestion
aliases of the general SimplePower construction. The operator remains evaluated
at the test point v: this is the weak variational inequality on Kc, with the
solution only assumed to lie in K.

The explicit hierarchy constant dominates the original growth constant. Its lower
bound is passed to the finite Hamiltonian along the solution by positive density
truncation. Thus zero density is included without assuming global finiteness of
the Hamiltonian or vanishing flux there. The energy identity uses the full flux J.

The final estimate also covers ε = 0 when a weak solution is given. Existence of
the reciprocal-parameter sequence uses only strictly positive parameters.
No statement correction or extra hypothesis is proposed.

Write L = hierarchyConstant hcong, R = ‖V‖ in the dual density space,
t = ‖m‖ in L^(β+1), U = ∫u, and q = (β+1)/β.
All integrals use the unit cube's probability measure. The Sobolev norm is the
existing torus W¹,γ̄ norm, and pointwise momentum norms are sup norms.

All signatures below are in Papers.FerreiraGomesUcer2025.Congestion, with the
following common context. The hierarchyConstant abbreviation is defined in item 1.

```lean
open MeasureTheory Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian AnalysisBase.Domains
open AnalysisBase.Sobolev
open scoped ENNReal

noncomputable section

variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
```

## 1. hierarchyConstant

The explicit constant in the simple-power lower bound implied by congestion growth.

```lean
abbrev hierarchyConstant (hcong : HypothesisCongestionGrowth H DpH J) : ℝ :=
  max (hcong.C / (2 : ℝ) ^ (-hcong.β / (hcong.β + hcong.τ)))
    (hcong.C + 1 / hcong.C)
```

## 2. hierarchyConstant_pos

The hierarchy constant is positive.

```lean
theorem hierarchyConstant_pos (hcong : HypothesisCongestionGrowth H DpH J) :
    0 < hierarchyConstant hcong
```

## 3. le_hierarchyConstant

The hierarchy constant dominates the original growth constant.

```lean
theorem le_hierarchyConstant (hcong : HypothesisCongestionGrowth H DpH J) :
    hcong.C ≤ hierarchyConstant hcong
```

## 4. hamiltonian_fin_bounds_of_weak_vi

The hierarchy lower bound and HJB upper bound hold for the finite Hamiltonian
along a weak solution, including where its density is zero.

```lean
theorem hamiltonian_fin_bounds_of_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d,
      ‖gradientRep hcong w x‖ ^ hcong.α / hierarchyConstant hcong -
          hierarchyConstant hcong * (densityRep hcong w x ^ hcong.β + 1) ≤
        SimplePower.Hfin H x (gradientRep hcong w x) (densityRep hcong w x) ∧
      SimplePower.Hfin H x (gradientRep hcong w x) (densityRep hcong w x) ≤
        V x - valueRep hcong w x
```

## 5. mean_lower_of_weak_vi

The energy identity gives t^(β+1)/C − (C + R)t ≤ U. This uses
nonnegative ε and the Lagrangian lower bound for the full extended flux.

```lean
theorem mean_lower_of_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} (hε : 0 ≤ ε) {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ‖w.1‖ ^ betaBar hcong.β / hcong.C -
      (hcong.C + lpNorm V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)) * ‖w.1‖ ≤
        ∫ x, valueRep hcong w x ∂cubeMeasure d
```

## 6. mean_upper_of_weak_vi

The Hamilton–Jacobi inequality gives U ≤ R + L(t^β + 1).

```lean
theorem mean_upper_of_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    (∫ x, valueRep hcong w x ∂cubeMeasure d) ≤
      lpNorm V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) +
        hierarchyConstant hcong * (‖w.1‖ ^ hcong.β + 1)
```

## 7. gradient_pointwise_of_weak_vi

Almost everywhere, ‖Du‖^α ≤ L(L+1)(m^β + |u| + |V| + 1),
including at zero density through the finite Hamiltonian limit.

```lean
theorem gradient_pointwise_of_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, ‖gradientRep hcong w x‖ ^ hcong.α ≤
      (hierarchyConstant hcong * (hierarchyConstant hcong + 1)) *
        (‖densityRep hcong w x‖ ^ hcong.β + |valueRep hcong w x| + |V x| + 1)
```

## 8. gradient_norm_rpow_le_of_weak_vi

Each coordinate satisfies ‖∂ᵢu‖^α in L^γ̄ ≤
L(L+1)(t^β + ‖u‖ in L^γ̄ + R + 1).

```lean
theorem gradient_norm_rpow_le_of_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    (i : Fin d) :
    ‖Torus.gradient i w.2‖ ^ hcong.α ≤ (hierarchyConstant hcong * (hierarchyConstant hcong + 1)) *
      (‖w.1‖ ^ hcong.β + ‖Torus.value w.2‖ +
        lpNorm V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) + 1)
```

## 9. exists_uniform_weak_vi_bound

Fixed congestion data give uniform energy and product-norm bounds for every
nonnegative regularization and every weak variational solution: one positive C₀
bounds t^β̄ + ‖u‖ in W¹,γ̄ raised to γ̄ and also the product norm ‖w‖.
C₀ is chosen before ε and w.

```lean
theorem exists_uniform_weak_vi_bound (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hcong,
      (∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) →
      ‖w.1‖ ^ betaBar hcong.β + ‖w.2‖ ^ gammaBar hcong.α hcong.β ≤ C₀ ∧ ‖w‖ ≤ C₀
```

## 10. uniform_regularized_weak_vi_sequence

Every reciprocal-parameter sequence has one common energy and norm bound.

```lean
theorem uniform_regularized_weak_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : ℕ → X hcong}
    (hw : ∀ n, w n ∈ K hcong ∧ ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV (1 / ((n : ℝ) + 1)) v (v - w n)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n,
      ‖(w n).1‖ ^ betaBar hcong.β + ‖(w n).2‖ ^ gammaBar hcong.α hcong.β ≤ C₀ ∧
        ‖w n‖ ≤ C₀
```

## 11. isBounded_regularized_weak_vi_sequence

Every sequence of reciprocal-parameter weak variational solutions is bounded in X.

```lean
theorem isBounded_regularized_weak_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : ℕ → X hcong}
    (hw : ∀ n, w n ∈ K hcong ∧ ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV (1 / ((n : ℝ) + 1)) v (v - w n)) :
    Bornology.IsBounded (Set.range w)
```

## 12. exists_bounded_regularized_weak_vi_sequence

Reciprocal-parameter weak solutions can be chosen as a bounded sequence in X.

```lean
theorem exists_bounded_regularized_weak_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    ∃ w : ℕ → X hcong, Bornology.IsBounded (Set.range w) ∧
      ∀ n, w n ∈ K hcong ∧ ∀ v ∈ Kc hcong,
        0 ≤ regularizedOperator hmon hcong hV (1 / ((n : ℝ) + 1)) v (v - w n)
```

## Internal analytic helpers

The implementation restates the model's private probability-space Hölder and
power-norm helpers locally using Mathlib. These are proof internals, with no new
mathematical assumptions. Scalar absorption and the Poincaré/Sobolev norm estimates
are invoked directly from SimplePower.Apriori.

### lpNorm_mono_exponent_cube

On the probability cube, a finite higher Lp norm controls every lower exponent.

```lean
private lemma lpNorm_mono_exponent_cube {d : ℕ} {f : Field d} {p q : ℝ≥0∞}
    (hf : MemLp f q (cubeMeasure d)) (hpq : p ≤ q) :
    lpNorm f p (cubeMeasure d) ≤ lpNorm f q (cubeMeasure d)
```

### integral_abs_le_lpNorm

For p ≥ 1, the integral of |f| is bounded by its Lp norm.

```lean
private lemma integral_abs_le_lpNorm {d : ℕ} {f : Field d} {p : ℝ≥0∞}
    (hf : MemLp f p (cubeMeasure d)) (hp : 1 ≤ p) :
    (∫ x, |f x| ∂cubeMeasure d) ≤ lpNorm f p (cubeMeasure d)
```

### integral_mul_bound

For conjugate real exponents, |∫fg| is at most the product of the Lp and Lq norms.

```lean
private lemma integral_mul_bound {d : ℕ} {f g : Field d} {p q : ℝ}
    (hpq : Real.HolderConjugate p q)
    (hf : MemLp f (ENNReal.ofReal p) (cubeMeasure d))
    (hg : MemLp g (ENNReal.ofReal q) (cubeMeasure d)) :
    |∫ x, f x * g x ∂cubeMeasure d| ≤
      lpNorm f (ENNReal.ofReal p) (cubeMeasure d) *
        lpNorm g (ENNReal.ofReal q) (cubeMeasure d)
```

### lpNorm_norm_rpow_cube

For a > 0, the Lp norm of ‖f‖^a is the L^(pa) norm of f raised to a.

```lean
private lemma lpNorm_norm_rpow_cube {d : ℕ} {f : Field d} {a : ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d)) (ha : 0 < a) (p : ℝ≥0∞) :
    lpNorm (fun x => ‖f x‖ ^ a) p (cubeMeasure d) =
      lpNorm f (p * ENNReal.ofReal a) (cubeMeasure d) ^ a
```

### density_power_norm

The dual-density norm of |m|^β equals the density norm raised to β.

```lean
private lemma density_power_norm (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) :
    lpNorm (fun x => ‖densityRep hcong w x‖ ^ hcong.β)
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) = ‖w.1‖ ^ hcong.β
```

### density_power_memLp

The density power |m|^β belongs to the dual density space.

```lean
private lemma density_power_memLp (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) :
    MemLp (fun x => ‖densityRep hcong w x‖ ^ hcong.β)
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)
```

### cubeMeasure_probability_apriori

The fundamental-cell measure has total mass one, so the probability-space
Lp comparisons apply.

```lean
private instance cubeMeasure_probability_apriori (d : ℕ) :
    IsProbabilityMeasure (cubeMeasure d)
```

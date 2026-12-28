/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Spec.Sobolev.LipschitzTrace
import AnalysisBase.Spec.Sobolev.BoundaryInequality
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: traces on bounded Lipschitz domains

`Ω` is a bounded open subset of `ℝ^(n+1)` with Lipschitz boundary
(`AnalysisBase.Domains.HasLipschitzBoundary`), `σ = boundaryMeasure Ω` its surface measure
`H^n ⌞ ∂Ω`, and `1 ≤ p < ∞`. A trace operator is a continuous linear
`T : W^{1,p}(Ω) → Lᵖ(∂Ω, σ)` with `T u = u` on `∂Ω` whenever `u` agrees almost everywhere in `Ω`
with a function continuous on `closure Ω` (`IsBoundaryTrace`).

* Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 1 (existence) and Theorem 2
  (`W^{1,p}_0(Ω) = ker T`); Evans and Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., §4.3, Theorem 4.6(i).
* The endpoint `p = ∞` is stated separately (`…_top`), since its proof differs.
* The trace commutes with Lipschitz functions and truncations, is bounded by the essential
  supremum, and identifies the Sobolev-sense inequality `BoundaryLEOn` on a portion of the
  boundary: boundary counterparts of Kinderlehrer and Stampacchia, *An Introduction to Variational
  Inequalities and Their Applications*, Chapter II, Appendix A, Theorem A.1 and Corollaries A.5
  and A.6.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- The surface measure of a bounded open set with Lipschitz boundary is finite:
`H^n(∂Ω) < ∞`. -/
theorem isFiniteMeasure_boundaryMeasure_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) :
    IsFiniteMeasure (boundaryMeasure (Ω : Set (Ambient (n + 1)))) := by
  sorry

/-- **Evans, §5.5, Theorem 1**: a trace operator `W^{1,p}(Ω) → Lᵖ(∂Ω)` exists, `1 ≤ p < ∞`. -/
theorem exists_isBoundaryTrace (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    ∃ T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1)))),
      IsBoundaryTrace Ω p T := by
  sorry

/-- The trace operator is unique. -/
theorem IsBoundaryTrace.unique (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤)
    {T₁ T₂ : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (h₁ : IsBoundaryTrace Ω p T₁) (h₂ : IsBoundaryTrace Ω p T₂) : T₁ = T₂ := by
  sorry

/-- **Evans, §5.5, Theorem 2**: `u ∈ W^{1,p}_0(Ω)` if and only if `T u = 0`. -/
theorem IsBoundaryTrace.mem_w1p0Submodule_iff
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤)
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T) (u : W1p volume Ω p) :
    u ∈ w1p0Submodule volume Ω p ↔ T u = 0 := by
  sorry

/-- The trace commutes with Lipschitz functions: if `v = θ ∘ u` almost everywhere in `Ω`, then
`T v = θ ∘ T u` on `∂Ω`. -/
theorem IsBoundaryTrace.comp_ae_eq (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤)
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T) {θ : ℝ → ℝ} {L : NNReal} (hθ : LipschitzWith L θ)
    (u v : W1p volume Ω p)
    (hv : (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] fun z => θ (TauCeti.W1p.value u z)) :
    (T v : Ambient (n + 1) → ℝ) =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))]
      fun z => θ (T u z) := by
  sorry

/-- The trace of a truncation: if `v = (u - k)⁺` almost everywhere in `Ω`, then
`T v = (T u - k)⁺` on `∂Ω`. -/
theorem IsBoundaryTrace.posPart_sub_ae_eq (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤)
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T) (k : ℝ) (u v : W1p volume Ω p)
    (hv : (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        fun z => max (TauCeti.W1p.value u z - k) 0) :
    (T v : Ambient (n + 1) → ℝ) =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))]
      fun z => max (T u z - k) 0 := by
  sorry

/-- The truncation `(u - k)⁺` of a function of `W^{1,p}(Ω)` lies in `W^{1,p}(Ω)`, `1 ≤ p ≤ ∞`,
so the previous statement and its endpoint `IsBoundaryTrace.posPart_sub_ae_eq_top` are not
vacuous. -/
theorem exists_value_eq_posPart_sub (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p volume Ω p) (k : ℝ) :
    ∃ v : W1p volume Ω p, (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        fun z => max (TauCeti.W1p.value u z - k) 0 := by
  sorry

/-- `ess sup_{∂Ω} T u ≤ ess sup_Ω u`: if `u ≤ m` almost everywhere in `Ω`, then `T u ≤ m`
almost everywhere on `∂Ω`. -/
theorem IsBoundaryTrace.ae_le_of_ae_le (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤)
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T) (u : W1p volume Ω p) {m : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u z ≤ m) :
    ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), T u z ≤ m := by
  sorry

/-- **Inequalities on a portion of the boundary and the trace**: `u ≤ k` on the
portion `∂Ω ∩ B` of the boundary in the sense of `W^{1,p}(Ω)` if and only if `T u ≤ k` almost
everywhere on `∂Ω ∩ B`. -/
theorem IsBoundaryTrace.boundaryLEOn_iff (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤)
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T) (u : W1p volume Ω p) (k : ℝ) (B : Opens (Ambient (n + 1))) :
    BoundaryLEOn u k B ↔
      ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), z ∈ (B : Set (Ambient (n + 1))) →
        T u z ≤ k := by
  sorry

/-! ### The endpoint `p = ∞` -/

/-- A trace operator `W^{1,∞}(Ω) → L^∞(∂Ω)` exists. -/
theorem exists_isBoundaryTrace_top (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) :
    ∃ T : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1)))),
      IsBoundaryTrace Ω ⊤ T := by
  sorry

/-- The trace operator at `p = ∞` is unique. -/
theorem IsBoundaryTrace.unique_top (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {T₁ T₂ : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (h₁ : IsBoundaryTrace Ω ⊤ T₁) (h₂ : IsBoundaryTrace Ω ⊤ T₂) : T₁ = T₂ := by
  sorry

/-- At `p = ∞` the trace commutes with Lipschitz functions. -/
theorem IsBoundaryTrace.comp_ae_eq_top (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {T : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω ⊤ T) {θ : ℝ → ℝ} {L : NNReal} (hθ : LipschitzWith L θ)
    (u v : W1p volume Ω ⊤)
    (hv : (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] fun z => θ (TauCeti.W1p.value u z)) :
    (T v : Ambient (n + 1) → ℝ) =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))]
      fun z => θ (T u z) := by
  sorry

/-- At `p = ∞` the trace of `(u - k)⁺` is `(T u - k)⁺`. -/
theorem IsBoundaryTrace.posPart_sub_ae_eq_top
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {T : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω ⊤ T) (k : ℝ) (u v : W1p volume Ω ⊤)
    (hv : (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        fun z => max (TauCeti.W1p.value u z - k) 0) :
    (T v : Ambient (n + 1) → ℝ) =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))]
      fun z => max (T u z - k) 0 := by
  sorry

/-- At `p = ∞`, if `u ≤ m` almost everywhere in `Ω`, then `T u ≤ m` almost everywhere on
`∂Ω`. -/
theorem IsBoundaryTrace.ae_le_of_ae_le_top
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {T : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω ⊤ T) (u : W1p volume Ω ⊤) {m : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u z ≤ m) :
    ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), T u z ≤ m := by
  sorry

end AnalysisBase.Sobolev

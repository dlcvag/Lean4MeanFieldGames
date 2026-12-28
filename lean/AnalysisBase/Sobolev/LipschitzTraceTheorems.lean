/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTraceBoundaryLE
import AnalysisBase.Sobolev.LipschitzTraceTop

/-!
# Traces on bounded Lipschitz domains: the main theorems

The statements of `Challenges.AnalysisBase.Sobolev.LipschitzTrace`, for any trace operator in the
sense of `IsBoundaryTrace`; each is reduced to `lipschitzTrace` by uniqueness
(`IsBoundaryTrace.eq_lipschitzTrace`).

* `isFiniteMeasure_boundaryMeasure_of_hasLipschitzBoundary`: `H^n(∂Ω) < ∞`.
* `exists_isBoundaryTrace`, `IsBoundaryTrace.unique`: Evans, *Partial Differential Equations*,
  2nd ed., §5.5, Theorem 1.
* `IsBoundaryTrace.mem_w1p0Submodule_iff`: Evans, §5.5, Theorem 2.
* `IsBoundaryTrace.comp_ae_eq`, `IsBoundaryTrace.posPart_sub_ae_eq`,
  `exists_value_eq_posPart_sub`, `IsBoundaryTrace.ae_le_of_ae_le`: the calculus of the trace.
* `IsBoundaryTrace.boundaryLEOn_iff`: inequalities on a portion of the boundary.
* `exists_isBoundaryTrace_top`, `IsBoundaryTrace.unique_top`, `IsBoundaryTrace.comp_ae_eq_top`,
  `IsBoundaryTrace.posPart_sub_ae_eq_top`, `IsBoundaryTrace.ae_le_of_ae_le_top`: the same at
  `p = ∞`, through the Lipschitz representative of `u` (`exists_continuous_ae_eq_value_top`).
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- The surface measure of a bounded open set with Lipschitz boundary is finite:
`H^n(∂Ω) < ∞`. -/
theorem isFiniteMeasure_boundaryMeasure_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) :
    IsFiniteMeasure (boundaryMeasure (Ω : Set (Ambient (n + 1)))) :=
  isFiniteMeasure_boundaryMeasure Ω.isOpen hb hΩ

/-- **Evans, §5.5, Theorem 1**: a trace operator `W^{1,p}(Ω) → Lᵖ(∂Ω)` exists, `1 ≤ p < ∞`. -/
theorem exists_isBoundaryTrace (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    ∃ T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1)))),
      IsBoundaryTrace Ω p T :=
  ⟨lipschitzTrace hb hΩ p, isBoundaryTrace_lipschitzTrace hb hΩ hp⟩

/-- The trace operator is unique. -/
theorem IsBoundaryTrace.unique (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤)
    {T₁ T₂ : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (h₁ : IsBoundaryTrace Ω p T₁) (h₂ : IsBoundaryTrace Ω p T₂) : T₁ = T₂ :=
  (h₁.eq_lipschitzTrace hb hΩ hp).trans (h₂.eq_lipschitzTrace hb hΩ hp).symm

/-- **Evans, §5.5, Theorem 2**: `u ∈ W^{1,p}_0(Ω)` if and only if `T u = 0`. -/
theorem IsBoundaryTrace.mem_w1p0Submodule_iff
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤)
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T) (u : W1p volume Ω p) :
    u ∈ w1p0Submodule volume Ω p ↔ T u = 0 := by
  rw [hT.eq_lipschitzTrace hb hΩ hp]
  exact mem_w1p0Submodule_iff_lipschitzTrace_eq_zero hb hΩ hp u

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
  rw [hT.eq_lipschitzTrace hb hΩ hp]
  exact lipschitzTrace_comp_ae_eq hb hΩ hp hθ u v hv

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
  have hθ : LipschitzWith 1 fun t : ℝ => max (t - k) 0 := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    exact (abs_max_sub_max_le_abs (a - k) (b - k) 0).trans_eq (congrArg abs (by ring))
  exact hT.comp_ae_eq hb hΩ hp hθ u v hv

/-- The truncation `(u - k)⁺` of a function of `W^{1,p}(Ω)` lies in `W^{1,p}(Ω)`,
`1 ≤ p ≤ ∞`. -/
theorem exists_value_eq_posPart_sub (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p volume Ω p) (k : ℝ) :
    ∃ v : W1p volume Ω p, (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        fun z => max (TauCeti.W1p.value u z - k) 0 :=
  exists_posPart_sub_of_le_top hb u k

/-- `ess sup_{∂Ω} T u ≤ ess sup_Ω u`: if `u ≤ m` almost everywhere in `Ω`, then `T u ≤ m`
almost everywhere on `∂Ω`. -/
theorem IsBoundaryTrace.ae_le_of_ae_le (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤)
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T) (u : W1p volume Ω p) {m : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u z ≤ m) :
    ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), T u z ≤ m := by
  rw [hT.eq_lipschitzTrace hb hΩ hp]
  exact lipschitzTrace_le_of_ae_le hb hΩ hp u hu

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
  rw [hT.eq_lipschitzTrace hb hΩ hp]
  exact boundaryLEOn_iff_lipschitzTrace hb hΩ hp u k B

/-! ### The endpoint `p = ∞` -/

/-- A trace operator `W^{1,∞}(Ω) → L^∞(∂Ω)` exists. -/
theorem exists_isBoundaryTrace_top (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) :
    ∃ T : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1)))),
      IsBoundaryTrace Ω ⊤ T :=
  exists_isBoundaryTrace_of_top hb hΩ

/-- The trace operator at `p = ∞` is unique. -/
theorem IsBoundaryTrace.unique_top (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {T₁ T₂ : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (h₁ : IsBoundaryTrace Ω ⊤ T₁) (h₂ : IsBoundaryTrace Ω ⊤ T₂) : T₁ = T₂ := by
  obtain ⟨C, hC⟩ := exists_continuous_ae_eq_value_top hb hΩ
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨f, hfc, hfae, -⟩ := hC u
  refine Lp.ext ?_
  filter_upwards [h₁ u f hfc.continuousOn hfae, h₂ u f hfc.continuousOn hfae] with z h1 h2
  rw [h1, h2]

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
  obtain ⟨C, hC⟩ := exists_continuous_ae_eq_value_top hb hΩ
  obtain ⟨f, hfc, hfae, -⟩ := hC u
  have hcomp : Continuous fun z => θ (f z) := hθ.continuous.comp hfc
  have hvf : (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] fun z => θ (f z) := by
    filter_upwards [hv, hfae] with z h1 h2
    rw [h1, h2]
  filter_upwards [hT v _ hcomp.continuousOn hvf, hT u f hfc.continuousOn hfae] with z h1 h2
  rw [h1, h2]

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
  have hθ : LipschitzWith 1 fun t : ℝ => max (t - k) 0 := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    exact (abs_max_sub_max_le_abs (a - k) (b - k) 0).trans_eq (congrArg abs (by ring))
  exact hT.comp_ae_eq_top hb hΩ hθ u v hv

/-- At `p = ∞`, if `u ≤ m` almost everywhere in `Ω`, then `T u ≤ m` almost everywhere on
`∂Ω`. -/
theorem IsBoundaryTrace.ae_le_of_ae_le_top
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {T : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω ⊤ T) (u : W1p volume Ω ⊤) {m : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u z ≤ m) :
    ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), T u z ≤ m := by
  obtain ⟨C, hC⟩ := exists_continuous_ae_eq_value_top hb hΩ
  obtain ⟨f, hfc, hfae, -⟩ := hC u
  have hle := forall_mem_closure_of_ae_mem (Ω := Ω) hfc.continuousOn isClosed_Iic
    (S := Set.Iic m) (by
      filter_upwards [hu, hfae] with z h1 h2
      rw [← h2]
      exact h1)
  filter_upwards [hT u f hfc.continuousOn hfae,
    ae_boundaryMeasure_of_forall_mem_closure hle] with z h1 h2
  rw [h1]
  exact h2

end AnalysisBase.Sobolev

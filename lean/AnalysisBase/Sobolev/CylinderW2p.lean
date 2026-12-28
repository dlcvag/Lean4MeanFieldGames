/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Sobolev.CylinderGreen
import AnalysisBase.Sobolev.CylinderTraceTheorem
import AnalysisBase.Sobolev.TorusW2p
import AnalysisBase.FunctionalAnalysis.WeakProduct
import AnalysisBase.Sobolev.CylinderWeakHessian
import AnalysisBase.Sobolev.CylinderSpaceW2p

/-!
# Second-order spatial and parabolic Sobolev spaces on the cylinder

This module (with `CylinderWeakHessian` for the weak spatial Hessian and its limit closure, and
`CylinderSpaceW2p` for `SpaceW2p`) defines the weak spatial Hessian and constructs, on the cylinder
`(0, T) × UnitAddTorus (Fin d)` with `cylinderMeasure d T` and for every `1 ≤ p ≤ ∞`:

* `HasWeakSpaceHessian f g h`: integrable weak spatial gradient `g i = ∂ᵢf` and weak spatial
  Hessian `h i j = ∂ᵢg j`, with a.e. congruence, uniqueness, Schwarz symmetry `h i j =ᵐ h j i`
  (proved directly against separated smooth periodic tests), and closure under weak and strong
  `CylinderLp` limits.
* `SpaceW2p d T p`: the second-order spatial Sobolev space `Lᵖ(0, T; W^{2,p}(𝕋^d))`, built as a
  closed consistency subspace of `CylinderLp` triples `(u, ∇u, D²u)` equipped with continuous
  linear maps `value`, `gradient`, `hessian`, and `laplacian`, exact max norm, completeness for all
  `1 ≤ p ≤ ∞`, and reflexivity, separable dual, and bounded weak sequential compactness for
  `1 < p < ∞`.
* `ParabolicW2p d T p`: the parabolic Sobolev space
  `W^{1,p}(0, T; Lᵖ(𝕋^d)) ∩ Lᵖ(0, T; W^{2,p}(𝕋^d))` (`W^{1,2}_p`), built as the closed
  value-matching subspace of `SobolevGraph d T p × SpaceW2p d T p` with continuous inclusions
  `toSobolevGraph` and `toSpaceW2p`, coordinate projections including `timeDerivative` and
  `sliceTrace`, exact max norm, limit closure, and `1 < p < ∞` reflexivity/weak compactness.
* Separated smooth periodic embeddings `SpaceW2p.ofSeparated` and `ParabolicW2p.ofSeparated`
  for `H(t) ψ(x)` with `H : ℝ → ℝ` (`ContDiff ℝ 1 H`) and `ψ : SmoothPeriodic d`.

Identifying these product-measure spaces with Bochner or slicewise formulations belongs to the
separate task `CYLINDER-SLICEWISE-SOBOLEV` and is omitted here.

Sources: `evansPartialDifferentialEquations2010`, Section 5.9.2 (pp. 301–304);
`GilTru`, Section 7.5 (pp. 153 ff.); `Kr2008` (spaces `W^{1,2}_p`).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderTrace

namespace AnalysisBase.Sobolev.CylinderW2p

noncomputable section
open AnalysisBase.Sobolev.CylinderW2p.Helpers

/-! ### The parabolic Sobolev space `W^{1,2}_p = W^{1,p}(0,T; Lᵖ) ∩ Lᵖ(0,T; W^{2,p})` -/

/-- Ambient product combining first-order time/space data (`SobolevGraph`) with second-order
spatial data (`SpaceW2p`). -/
abbrev ParabolicAmbient (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  SobolevGraph d T p × SpaceW2p d T p

private def parabolicConsistencyMap (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ParabolicAmbient d T p →L[ℝ] CylinderLp d T p :=
  (valueMap d T p).comp (ContinuousLinearMap.fst ℝ _ _) -
    SpaceW2p.value.comp (ContinuousLinearMap.snd ℝ _ _)

/-- Closed graph enforcing equality of the `SobolevGraph` and `SpaceW2p` value coordinates. -/
def parabolicGraph (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (ParabolicAmbient d T p) :=
  (parabolicConsistencyMap d T p).ker

/-- Parabolic Sobolev space `W^{1,p}(0, T; Lᵖ(𝕋ᵈ)) ∩ Lᵖ(0, T; W^{2,p}(𝕋ᵈ))` (`W^{1,2}_p`) on the
cylinder `(0, T) × 𝕋ᵈ`, for `1 ≤ p ≤ ∞`. -/
abbrev ParabolicW2p (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  ↥(parabolicGraph d T p)

/-- Membership in `parabolicGraph` is equivalent to agreement of the value projections. -/
theorem mem_parabolicGraph_iff {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ParabolicAmbient d T p) :
    u ∈ parabolicGraph d T p ↔ valueMap d T p u.1 = SpaceW2p.value u.2 := by
  simp only [parabolicGraph, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    parabolicConsistencyMap, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  exact sub_eq_zero

/-- Matching values in `parabolicGraph` forces matching weak spatial gradients by uniqueness. -/
theorem mem_parabolicGraph_gradient_eq {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ParabolicAmbient d T p} (hu : u ∈ parabolicGraph d T p) (i : Fin d) :
    spaceDerivativeMap d T p i u.1 = SpaceW2p.gradient i u.2 := by
  have hval := (mem_parabolicGraph_iff u).mp hu
  have h1 := CylinderTraceTheorem.SobolevGraph.hasWeakSpaceDeriv u.1 i
  have h2 := SpaceW2p.hasWeakSpaceDeriv_gradient u.2 i
  have hv1 : valueMap d T p u.1 = u.1.1 none := rfl
  rw [← hv1, hval] at h1
  exact Lp.ext (h1.unique h2)

/-- Full weak-derivative characterization of `parabolicGraph d T p`. -/
theorem mem_parabolicGraph_iff_hasWeak {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ParabolicAmbient d T p) :
    u ∈ parabolicGraph d T p ↔
      valueMap d T p u.1 = SpaceW2p.value u.2 ∧
        (∀ i, spaceDerivativeMap d T p i u.1 = SpaceW2p.gradient i u.2) ∧
        HasWeakTimeDeriv (T := T) (valueMap d T p u.1) (timeDerivativeMap d T p u.1) ∧
        HasWeakSpaceHessian (T := T) (SpaceW2p.value u.2)
          (fun i => SpaceW2p.gradient i u.2) (fun i j => SpaceW2p.hessian i j u.2) :=
  ⟨fun hu => ⟨(mem_parabolicGraph_iff u).mp hu, mem_parabolicGraph_gradient_eq hu,
      CylinderTraceTheorem.SobolevGraph.hasWeakTimeDeriv u.1, SpaceW2p.hasWeakSpaceHessian u.2⟩,
   fun h => (mem_parabolicGraph_iff u).mpr h.1⟩

/-- `parabolicGraph d T p` is norm closed in `ParabolicAmbient d T p`. -/
theorem parabolicGraph_isClosed (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (parabolicGraph d T p : Set (ParabolicAmbient d T p)) :=
  (parabolicConsistencyMap d T p).isClosed_ker

/-- `ParabolicW2p d T p` is a Banach space for every `1 ≤ p ≤ ∞`. -/
instance parabolicW2p_complete (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (ParabolicW2p d T p) :=
  (parabolicGraph_isClosed d T p).completeSpace_coe

namespace ParabolicW2p

/-- Continuous inclusion into the first-order cylinder Sobolev space `SobolevGraph d T p`. -/
def toSobolevGraph {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ParabolicW2p d T p →L[ℝ] SobolevGraph d T p :=
  (ContinuousLinearMap.fst ℝ _ _).comp (parabolicGraph d T p).subtypeL

/-- Continuous inclusion into the second-order spatial Sobolev space `SpaceW2p d T p`. -/
def toSpaceW2p {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ParabolicW2p d T p →L[ℝ] SpaceW2p d T p :=
  (ContinuousLinearMap.snd ℝ _ _).comp (parabolicGraph d T p).subtypeL

/-- Value coordinate `ParabolicW2p d T p →L[ℝ] CylinderLp d T p`. -/
def value {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ParabolicW2p d T p →L[ℝ] CylinderLp d T p :=
  (valueMap d T p).comp toSobolevGraph

/-- Weak time-derivative coordinate `ParabolicW2p d T p →L[ℝ] CylinderLp d T p`. -/
def timeDerivative {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ParabolicW2p d T p →L[ℝ] CylinderLp d T p :=
  (timeDerivativeMap d T p).comp toSobolevGraph

/-- First-order weak spatial derivative coordinate `ParabolicW2p d T p →L[ℝ] CylinderLp d T p`. -/
def gradient {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin d) :
    ParabolicW2p d T p →L[ℝ] CylinderLp d T p :=
  (SpaceW2p.gradient i).comp toSpaceW2p

/-- Second-order weak spatial derivative coordinate `∂ᵢ ∂ⱼ u` in `CylinderLp d T p`. -/
def hessian {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i j : Fin d) :
    ParabolicW2p d T p →L[ℝ] CylinderLp d T p :=
  (SpaceW2p.hessian i j).comp toSpaceW2p

/-- Weak spatial Laplacian `Δₓ u = ∑ᵢ ∂ᵢ∂ᵢ u` in `CylinderLp d T p`. -/
def laplacian {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ParabolicW2p d T p →L[ℝ] CylinderLp d T p :=
  SpaceW2p.laplacian.comp toSpaceW2p

/-- Bounded linear slice trace `ParabolicW2p d T p →L[ℝ] SpatialLp d p` at time `s ∈ [0, T]`,
obtained by composing `CylinderTraceTheorem.sliceTrace` with `toSobolevGraph`. -/
def sliceTrace {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) : ParabolicW2p d T p →L[ℝ] SpatialLp d p :=
  (CylinderTraceTheorem.sliceTrace hT p hs).comp toSobolevGraph

theorem value_eq_spaceW2p_value {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ParabolicW2p d T p) : value u = SpaceW2p.value (toSpaceW2p u) :=
  (mem_parabolicGraph_iff u.val).mp u.property

theorem gradient_eq_spaceDerivativeMap {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ParabolicW2p d T p) (i : Fin d) :
    gradient i u = spaceDerivativeMap d T p i (toSobolevGraph u) :=
  (mem_parabolicGraph_gradient_eq u.property i).symm

/-- Every `u : ParabolicW2p d T p` satisfies `HasWeakTimeDeriv` between `value u` and
`timeDerivative u`. -/
theorem hasWeakTimeDeriv {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : ParabolicW2p d T p) :
    HasWeakTimeDeriv (T := T) (value u) (timeDerivative u) :=
  CylinderTraceTheorem.SobolevGraph.hasWeakTimeDeriv (toSobolevGraph u)

/-- Every `u : ParabolicW2p d T p` satisfies `HasWeakSpaceHessian` in its value, gradient, and
Hessian coordinates. -/
theorem hasWeakSpaceHessian {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : ParabolicW2p d T p) :
    HasWeakSpaceHessian (T := T) (value u) (fun i => gradient i u)
      (fun i j => hessian i j u) := by
  have h := SpaceW2p.hasWeakSpaceHessian (toSpaceW2p u)
  rwa [← value_eq_spaceW2p_value u] at h

/-- Schwarz symmetry of weak spatial second derivatives in `ParabolicW2p d T p`. -/
theorem hessian_comm {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ParabolicW2p d T p) (i j : Fin d) : hessian i j u = hessian j i u :=
  SpaceW2p.hessian_comm (toSpaceW2p u) i j

/-- `‖toSobolevGraph u‖ ≤ ‖u‖` on `ParabolicW2p d T p`. -/
theorem norm_toSobolevGraph_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ParabolicW2p d T p) : ‖toSobolevGraph u‖ ≤ ‖u‖ :=
  ((Submodule.norm_coe u).symm.trans (Prod.norm_def u.val)) ▸ le_max_left _ _

/-- `‖toSpaceW2p u‖ ≤ ‖u‖` on `ParabolicW2p d T p`. -/
theorem norm_toSpaceW2p_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ParabolicW2p d T p) : ‖toSpaceW2p u‖ ≤ ‖u‖ :=
  ((Submodule.norm_coe u).symm.trans (Prod.norm_def u.val)) ▸ le_max_right _ _

/-- `‖value u‖ ≤ ‖u‖` on `ParabolicW2p d T p`. -/
theorem norm_value_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : ParabolicW2p d T p) :
    ‖value u‖ ≤ ‖u‖ :=
  (norm_le_pi_norm (toSobolevGraph u).1 none).trans (norm_toSobolevGraph_le u)

/-- `‖timeDerivative u‖ ≤ ‖u‖` on `ParabolicW2p d T p`. -/
theorem norm_timeDerivative_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ParabolicW2p d T p) : ‖timeDerivative u‖ ≤ ‖u‖ :=
  (norm_le_pi_norm (toSobolevGraph u).1 (some none)).trans (norm_toSobolevGraph_le u)

/-- `‖gradient i u‖ ≤ ‖u‖` on `ParabolicW2p d T p`. -/
theorem norm_gradient_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ParabolicW2p d T p) (i : Fin d) : ‖gradient i u‖ ≤ ‖u‖ :=
  (SpaceW2p.norm_gradient_le (toSpaceW2p u) i).trans (norm_toSpaceW2p_le u)

/-- `‖hessian i j u‖ ≤ ‖u‖` on `ParabolicW2p d T p`. -/
theorem norm_hessian_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ParabolicW2p d T p) (i j : Fin d) : ‖hessian i j u‖ ≤ ‖u‖ :=
  (SpaceW2p.norm_hessian_le (toSpaceW2p u) i j).trans (norm_toSpaceW2p_le u)

/-- `‖laplacian u‖ ≤ d * ‖u‖` on `ParabolicW2p d T p`. -/
theorem norm_laplacian_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : ParabolicW2p d T p) :
    ‖laplacian u‖ ≤ (d : ℝ) * ‖u‖ :=
  (SpaceW2p.norm_laplacian_le (toSpaceW2p u)).trans
    (mul_le_mul_of_nonneg_left (norm_toSpaceW2p_le u) (Nat.cast_nonneg d))

/-- Exact characterization of the inherited maximum graph norm on `ParabolicW2p d T p`. -/
theorem norm_eq {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : ParabolicW2p d T p) :
    ‖u‖ =
      max (max (max ‖value u‖ ‖timeDerivative u‖) ‖fun i => gradient i u‖)
        ‖fun i j => hessian i j u‖ := by
  have hu : ‖u‖ = max ‖toSobolevGraph u‖ ‖toSpaceW2p u‖ :=
    (Submodule.norm_coe u).symm.trans (Prod.norm_def u.val)
  let M : ℝ :=
    max (max (max ‖value u‖ ‖timeDerivative u‖) ‖fun i => gradient i u‖)
      ‖fun i j => hessian i j u‖
  have hM0 : 0 ≤ M :=
    le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (norm_nonneg _)))
  refine le_antisymm ?_ ?_
  · rw [hu]
    refine max_le ?_ ?_
    · have hsob : ‖toSobolevGraph u‖ =
          ‖((toSobolevGraph u).1 : Option (Option (Fin d)) → CylinderLp d T p)‖ := rfl
      rw [hsob]
      refine (pi_norm_le_iff_of_nonneg hM0).mpr fun k => ?_
      rcases k with _ | (_ | i)
      · exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
      · exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
      · change ‖spaceDerivativeMap d T p i (toSobolevGraph u)‖ ≤ M
        rw [← gradient_eq_spaceDerivativeMap u i]
        exact (norm_le_pi_norm (fun j => gradient j u) i).trans
          (le_max_of_le_left (le_max_right _ _))
    · have hsp_eq := SpaceW2p.norm_eq (toSpaceW2p u)
      have hv_eq : SpaceW2p.value (toSpaceW2p u) = value u := (value_eq_spaceW2p_value u).symm
      rw [hsp_eq, hv_eq]
      refine max_le (max_le ?_ ?_) (le_max_right _ _)
      · exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
      · exact le_max_of_le_left (le_max_right _ _)
  · refine max_le (max_le (max_le (norm_value_le u) (norm_timeDerivative_le u)) ?_) ?_
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr (norm_gradient_le u)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j => norm_hessian_le u i j

/-- The value projection `ParabolicW2p.value` is injective. -/
theorem value_injective {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (value : ParabolicW2p d T p → CylinderLp d T p) := by
  intro u v huv
  have hsob : toSobolevGraph u = toSobolevGraph v :=
    Cylinder.valueMap_injective d T p huv
  have hsp : toSpaceW2p u = toSpaceW2p v :=
    SpaceW2p.value_injective (by simpa [value_eq_spaceW2p_value] using huv)
  exact Subtype.ext (Prod.ext hsob hsp)

/-- Assemble an element of `ParabolicW2p d T p` from `MemLp` representatives satisfying
`HasWeakTimeDeriv` and `HasWeakSpaceHessian`. -/
def ofWeakParabolic {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f ft : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hft : MemLp ft p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hh : ∀ i j, MemLp (h i j) p (cylinderMeasure d T))
    (hwt : HasWeakTimeDeriv (T := T) f ft)
    (hwh : HasWeakSpaceHessian (T := T) f g h) : ParabolicW2p d T p :=
  let jet : Jet d T p := fun k => match k with
    | none => hf.toLp f
    | some none => hft.toLp ft
    | some (some i) => (hg i).toLp (g i)
  have hjet : jet ∈ weakGraph d T p := (mem_weakGraph_iff jet).mpr
    ⟨(hasWeakTimeDeriv_congr (MemLp.coeFn_toLp hf).symm (MemLp.coeFn_toLp hft).symm).mp hwt,
     fun i => (hasWeakSpaceDeriv_congr (MemLp.coeFn_toLp hf).symm
       (MemLp.coeFn_toLp (hg i)).symm).mp (hwh.1 i)⟩
  let u₁ : SobolevGraph d T p := ⟨jet, hjet⟩
  let u₂ : SpaceW2p d T p := SpaceW2p.ofWeakSpaceHessian f g h hf hg hh hwh
  ⟨(u₁, u₂), (mem_parabolicGraph_iff (u₁, u₂)).mpr (Lp.ext
    ((MemLp.coeFn_toLp hf).trans (SpaceW2p.value_ofWeakSpaceHessian f g h hf hg hh hwh).symm))⟩

theorem value_ofWeakParabolic {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f ft : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hft : MemLp ft p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hh : ∀ i j, MemLp (h i j) p (cylinderMeasure d T))
    (hwt : HasWeakTimeDeriv (T := T) f ft)
    (hwh : HasWeakSpaceHessian (T := T) f g h) :
    (value (ofWeakParabolic f ft g h hf hft hg hh hwt hwh) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[
      cylinderMeasure d T] f := by
  dsimp [value, toSobolevGraph, valueMap, ofWeakParabolic]
  exact MemLp.coeFn_toLp hf

theorem timeDerivative_ofWeakParabolic {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f ft : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hft : MemLp ft p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hh : ∀ i j, MemLp (h i j) p (cylinderMeasure d T))
    (hwt : HasWeakTimeDeriv (T := T) f ft)
    (hwh : HasWeakSpaceHessian (T := T) f g h) :
    (timeDerivative (ofWeakParabolic f ft g h hf hft hg hh hwt hwh) :
      ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T] ft := by
  dsimp [timeDerivative, toSobolevGraph, timeDerivativeMap, ofWeakParabolic]
  exact MemLp.coeFn_toLp hft

theorem gradient_ofWeakParabolic {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f ft : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hft : MemLp ft p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hh : ∀ i j, MemLp (h i j) p (cylinderMeasure d T))
    (hwt : HasWeakTimeDeriv (T := T) f ft)
    (hwh : HasWeakSpaceHessian (T := T) f g h) (i : Fin d) :
    (gradient i (ofWeakParabolic f ft g h hf hft hg hh hwt hwh) :
      ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T] g i :=
  SpaceW2p.gradient_ofWeakSpaceHessian f g h hf hg hh hwh i

theorem hessian_ofWeakParabolic {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f ft : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hft : MemLp ft p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hh : ∀ i j, MemLp (h i j) p (cylinderMeasure d T))
    (hwt : HasWeakTimeDeriv (T := T) f ft)
    (hwh : HasWeakSpaceHessian (T := T) f g h) (i j : Fin d) :
    (hessian i j (ofWeakParabolic f ft g h hf hft hg hh hwt hwh) :
      ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T] h i j :=
  SpaceW2p.hessian_ofWeakSpaceHessian f g h hf hg hh hwh i j

/-- Weak limits of `CylinderLp` classes preserve both `HasWeakTimeDeriv` and
`HasWeakSpaceHessian`, over any nontrivial filter and any `1 ≤ p ≤ ∞`. -/
theorem hasWeakParabolic_of_weak_limit {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l]
    {u ut : ι → CylinderLp d T p}
    {g : ι → Fin d → CylinderLp d T p}
    {h : ι → Fin d → Fin d → CylinderLp d T p}
    {v vt : CylinderLp d T p}
    {gv : Fin d → CylinderLp d T p}
    {hv : Fin d → Fin d → CylinderLp d T p}
    (hwt : ∀ n, HasWeakTimeDeriv (T := T) (u n) (ut n))
    (hwh : ∀ n, HasWeakSpaceHessian (T := T) (u n) (fun i => g n i) (fun i j => h n i j))
    (hu_lim : ∀ F : StrongDual ℝ (CylinderLp d T p), Tendsto (fun n => F (u n)) l (𝓝 (F v)))
    (hut_lim : ∀ F : StrongDual ℝ (CylinderLp d T p),
      Tendsto (fun n => F (ut n)) l (𝓝 (F vt)))
    (hg_lim : ∀ i (F : StrongDual ℝ (CylinderLp d T p)),
      Tendsto (fun n => F (g n i)) l (𝓝 (F (gv i))))
    (hh_lim : ∀ i j (F : StrongDual ℝ (CylinderLp d T p)),
      Tendsto (fun n => F (h n i j)) l (𝓝 (F (hv i j)))) :
    HasWeakTimeDeriv (T := T) v vt ∧
      HasWeakSpaceHessian (T := T) v (fun i => gv i) (fun i j => hv i j) :=
  ⟨hasWeakTimeDeriv_of_weak_limit hwt hu_lim hut_lim,
   hasWeakSpaceHessian_of_weak_limit hwh hu_lim hg_lim hh_lim⟩

/-- Strong limits of `CylinderLp` classes preserve both `HasWeakTimeDeriv` and
`HasWeakSpaceHessian`. -/
theorem hasWeakParabolic_of_strong_limit {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l]
    {u ut : ι → CylinderLp d T p}
    {g : ι → Fin d → CylinderLp d T p}
    {h : ι → Fin d → Fin d → CylinderLp d T p}
    {v vt : CylinderLp d T p}
    {gv : Fin d → CylinderLp d T p}
    {hv : Fin d → Fin d → CylinderLp d T p}
    (hwt : ∀ n, HasWeakTimeDeriv (T := T) (u n) (ut n))
    (hwh : ∀ n, HasWeakSpaceHessian (T := T) (u n) (fun i => g n i) (fun i j => h n i j))
    (hu_lim : Tendsto u l (𝓝 v))
    (hut_lim : Tendsto ut l (𝓝 vt))
    (hg_lim : ∀ i, Tendsto (fun n => g n i) l (𝓝 (gv i)))
    (hh_lim : ∀ i j, Tendsto (fun n => h n i j) l (𝓝 (hv i j))) :
    HasWeakTimeDeriv (T := T) v vt ∧
      HasWeakSpaceHessian (T := T) v (fun i => gv i) (fun i j => hv i j) :=
  hasWeakParabolic_of_weak_limit hwt hwh
    (fun F => (F.continuous.tendsto v).comp hu_lim)
    (fun F => (F.continuous.tendsto vt).comp hut_lim)
    (fun i F => (F.continuous.tendsto (gv i)).comp (hg_lim i))
    (fun i j F => (F.continuous.tendsto (hv i j)).comp (hh_lim i j))

/-- `ParabolicW2p d T p` is separable for every finite exponent `1 ≤ p < ∞`. -/
theorem separableSpace (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (ParabolicW2p d T p) := by
  have : Fact (p ≠ ⊤) := ⟨hp_top⟩
  have : SecondCountableTopology (CylinderLp d T p) := Lp.SecondCountableTopology
  infer_instance

/-- `ParabolicW2p d T p` is reflexive for `1 < p < ∞`. -/
theorem reflexive (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (ParabolicW2p d T p)) :=
  AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed
    (AnalysisBase.FunctionalAnalysis.reflexive_prod
      (sobolevGraph_reflexive d T p hp hp_top) (SpaceW2p.reflexive d T p hp hp_top))
    (parabolicGraph d T p) (parabolicGraph_isClosed d T p)

/-- The strong dual of `ParabolicW2p d T p` is separable for `1 < p < ∞`. -/
theorem separableSpace_dual (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (ParabolicW2p d T p)) := by
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (SobolevGraph d T p)) :=
    sobolevGraph_separableDual d T p hp hp_top
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (SpaceW2p d T p)) :=
    SpaceW2p.separableSpace_dual d T p hp hp_top
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (ParabolicAmbient d T p)) :=
    separable_dual_prod
  exact separable_dual_submodule (parabolicGraph d T p)

/-- Every bounded sequence in `ParabolicW2p d T p` (`1 < p < ∞`) has a weakly convergent
subsequence. -/
theorem exists_subseq_weakly_tendsto {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → ParabolicW2p d T p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (v : ParabolicW2p d T p) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ F : StrongDual ℝ (ParabolicW2p d T p),
        Tendsto (fun n => F (u (φ n))) atTop (𝓝 (F v)) := by
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (ParabolicW2p d T p)) :=
    separableSpace_dual d T p hp hp_top
  exact AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto
    (X := ParabolicW2p d T p) (reflexive d T p hp hp_top) hu

/-- If a bounded sequence in `ParabolicW2p d T p` (`1 < p < ∞`) converges weakly in
`CylinderLp`, its weak limit lies in `ParabolicW2p d T p`. -/
theorem exists_of_bounded_weak_limit {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → ParabolicW2p d T p}
    (hu : Bornology.IsBounded (Set.range u)) {v : CylinderLp d T p}
    (hv : ∀ F : StrongDual ℝ (CylinderLp d T p),
      Tendsto (fun n => F (value (u n))) atTop (𝓝 (F v))) :
    ∃ w : ParabolicW2p d T p, value w = v := by
  obtain ⟨w, φ, hφ, hw⟩ := exists_subseq_weakly_tendsto hp hp_top hu
  have hFeq : ∀ F : StrongDual ℝ (CylinderLp d T p), F (value w) = F v := fun F =>
    tendsto_nhds_unique (hw (F.comp value)) ((hv F).comp hφ.tendsto_atTop)
  obtain ⟨F, _, hF⟩ := exists_dual_vector'' (𝕜 := ℝ) (value w - v)
  rw [map_sub, hFeq F, sub_self] at hF
  exact ⟨w, sub_eq_zero.mp (norm_eq_zero.mp hF.symm)⟩

end ParabolicW2p

/-! ### Separated smooth periodic functions belong to both spaces -/

/-- A separated function `H(t) ψ(x)` (`H : ℝ → ℝ` of class `C¹`, `ψ : SmoothPeriodic d`) satisfies
`HasWeakSpaceHessian` with classical gradient `H(t) ∂ᵢψ(x)` and Hessian `H(t) ∂ᵢ∂ⱼψ(x)`. -/
theorem hasWeakSpaceHessian_separated {d : ℕ} (T : ℝ) {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (ψ : SmoothPeriodic d) :
    HasWeakSpaceHessian (T := T)
      (fun z => H z.1 * ψ.toTorus z.2)
      (fun i z => H z.1 * ψ.derivToTorus i z.2)
      (fun i j z => H z.1 * TorusW2p.smoothSecondDerivToTorus i j ψ z.2) := by
  let φ : C1PeriodicTest d := C1PeriodicTest.separated H hH ψ
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have h := CylinderGreen.hasWeakSpaceDeriv_c1 T φ i
    have hval : φ.toCylinder = fun z => H z.1 * ψ.toTorus z.2 :=
      funext fun z => C1PeriodicTest.separated_toCylinder H hH ψ z
    have hder : φ.spaceDeriv i = fun z => H z.1 * ψ.derivToTorus i z.2 :=
      funext fun z => C1PeriodicTest.separated_spaceDeriv H hH ψ i z
    rwa [hval, hder] at h
  · let φj : C1PeriodicTest d := C1PeriodicTest.separated H hH (TorusW2p.smoothPartialDeriv j ψ)
    have h := CylinderGreen.hasWeakSpaceDeriv_c1 T φj i
    have hval : φj.toCylinder = fun z => H z.1 * ψ.derivToTorus j z.2 :=
      funext fun z => C1PeriodicTest.separated_toCylinder H hH _ z
    have hder : φj.spaceDeriv i = fun z => H z.1 * TorusW2p.smoothSecondDerivToTorus i j ψ z.2 :=
      funext fun z => C1PeriodicTest.separated_spaceDeriv H hH _ i z
    rwa [hval, hder] at h

/-- A separated function `H(t) ψ(x)` (`H` of class `C¹`, `ψ : SmoothPeriodic d`) has weak time
derivative `H'(t) ψ(x)` on `(0, T) × 𝕋ᵈ` for every `T : ℝ`. -/
theorem hasWeakTimeDeriv_separated {d : ℕ} (T : ℝ) {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (ψ : SmoothPeriodic d) :
    HasWeakTimeDeriv (T := T)
      (fun z => H z.1 * ψ.toTorus z.2)
      (fun z => deriv H z.1 * ψ.toTorus z.2) := by
  let φ : C1PeriodicTest d := C1PeriodicTest.separated H hH ψ
  have hval : φ.toCylinder = fun z => H z.1 * ψ.toTorus z.2 :=
    funext fun z => C1PeriodicTest.separated_toCylinder H hH ψ z
  have hdt : φ.timeDeriv = fun z => deriv H z.1 * ψ.toTorus z.2 :=
    funext fun z => C1PeriodicTest.separated_timeDeriv H hH ψ z
  rw [← hval, ← hdt]
  by_cases hT : 0 ≤ T
  · exact CylinderGreen.hasWeakTimeDeriv_c1 hT φ
  · have hμ : cylinderMeasure d T = 0 := by
      simp [cylinderMeasure, Ioo_eq_empty_of_le (not_le.mp hT).le]
    refine ⟨?_, ?_, fun χ _ => ?_⟩ <;> simp [hμ]

namespace SpaceW2p

/-- Embed a separated `C¹`-in-time, `SmoothPeriodic`-in-space function `H(t) ψ(x)` into
`SpaceW2p d T p`. -/
def ofSeparated {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) : SpaceW2p d T p :=
  let φ : C1PeriodicTest d := C1PeriodicTest.separated H hH ψ
  let φj (j : Fin d) : C1PeriodicTest d :=
    C1PeriodicTest.separated H hH (TorusW2p.smoothPartialDeriv j ψ)
  ofWeakSpaceHessian
    (fun z => H z.1 * ψ.toTorus z.2)
    (fun i z => H z.1 * ψ.derivToTorus i z.2)
    (fun i j z => H z.1 * TorusW2p.smoothSecondDerivToTorus i j ψ z.2)
    ((φ.toCylinder_memLp_top T).mono_exponent le_top)
    (fun i => ((φ.spaceDeriv_memLp_top T i).mono_exponent le_top).ae_eq
      (Eventually.of_forall (C1PeriodicTest.separated_spaceDeriv H hH ψ i)))
    (fun i j => (((φj j).spaceDeriv_memLp_top T i).mono_exponent le_top).ae_eq
      (Eventually.of_forall fun z => C1PeriodicTest.separated_spaceDeriv H hH _ i z))
    (hasWeakSpaceHessian_separated T hH ψ)

theorem value_ofSeparated {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) :
    (value (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => H z.1 * ψ.toTorus z.2 := by
  dsimp only [ofSeparated]
  exact value_ofWeakSpaceHessian _ _ _ _ _ _ _

theorem gradient_ofSeparated {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) (i : Fin d) :
    (gradient i (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => H z.1 * ψ.derivToTorus i z.2 := by
  dsimp only [ofSeparated]
  exact gradient_ofWeakSpaceHessian _ _ _ _ _ _ _ i

theorem hessian_ofSeparated {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) (i j : Fin d) :
    (hessian i j (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => H z.1 * TorusW2p.smoothSecondDerivToTorus i j ψ z.2 := by
  dsimp only [ofSeparated]
  exact hessian_ofWeakSpaceHessian _ _ _ _ _ _ _ i j

theorem laplacian_ofSeparated {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) :
    (laplacian (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => H z.1 * TorusW2p.smoothLaplacianToTorus ψ z.2 := by
  have hsum : (laplacian (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[
      cylinderMeasure d T]
      ∑ i : Fin d, (hessian i i (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) := by
    rw [show laplacian (ofSeparated T p hH ψ) =
        ∑ i : Fin d, hessian i i (ofSeparated T p hH ψ) by simp only [laplacian, sum_apply]]
    exact Lp.coeFn_finsetSum Finset.univ (fun i => hessian i i (ofSeparated T p hH ψ))
  refine hsum.trans ?_
  have hp : ∀ᵐ z ∂cylinderMeasure d T, ∀ i : Fin d,
      hessian i i (ofSeparated T p hH ψ) z =
        H z.1 * TorusW2p.smoothSecondDerivToTorus i i ψ z.2 :=
    ae_all_iff.mpr fun i => hessian_ofSeparated T p hH ψ i i
  filter_upwards [hp] with z hz
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl fun i _ => hz i, ← Finset.mul_sum]
  rfl

end SpaceW2p

namespace ParabolicW2p

/-- Embed a separated `C¹`-in-time, `SmoothPeriodic`-in-space function `H(t) ψ(x)` into
`ParabolicW2p d T p`. -/
def ofSeparated {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) : ParabolicW2p d T p :=
  let φ : C1PeriodicTest d := C1PeriodicTest.separated H hH ψ
  let φj (j : Fin d) : C1PeriodicTest d :=
    C1PeriodicTest.separated H hH (TorusW2p.smoothPartialDeriv j ψ)
  ofWeakParabolic
    (fun z => H z.1 * ψ.toTorus z.2)
    (fun z => deriv H z.1 * ψ.toTorus z.2)
    (fun i z => H z.1 * ψ.derivToTorus i z.2)
    (fun i j z => H z.1 * TorusW2p.smoothSecondDerivToTorus i j ψ z.2)
    ((φ.toCylinder_memLp_top T).mono_exponent le_top)
    (((φ.timeDeriv_memLp_top T).mono_exponent le_top).ae_eq
      (Eventually.of_forall (C1PeriodicTest.separated_timeDeriv H hH ψ)))
    (fun i => ((φ.spaceDeriv_memLp_top T i).mono_exponent le_top).ae_eq
      (Eventually.of_forall (C1PeriodicTest.separated_spaceDeriv H hH ψ i)))
    (fun i j => (((φj j).spaceDeriv_memLp_top T i).mono_exponent le_top).ae_eq
      (Eventually.of_forall fun z => C1PeriodicTest.separated_spaceDeriv H hH _ i z))
    (hasWeakTimeDeriv_separated T hH ψ)
    (hasWeakSpaceHessian_separated T hH ψ)

theorem value_ofSeparated {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) :
    (value (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => H z.1 * ψ.toTorus z.2 := by
  dsimp only [ofSeparated]
  exact value_ofWeakParabolic _ _ _ _ _ _ _ _ _ _

theorem timeDerivative_ofSeparated {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) :
    (timeDerivative (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[
      cylinderMeasure d T] fun z => deriv H z.1 * ψ.toTorus z.2 := by
  dsimp only [ofSeparated]
  exact timeDerivative_ofWeakParabolic _ _ _ _ _ _ _ _ _ _

theorem gradient_ofSeparated {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) (i : Fin d) :
    (gradient i (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => H z.1 * ψ.derivToTorus i z.2 := by
  dsimp only [ofSeparated]
  exact gradient_ofWeakParabolic _ _ _ _ _ _ _ _ _ _ i

theorem hessian_ofSeparated {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) (i j : Fin d) :
    (hessian i j (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => H z.1 * TorusW2p.smoothSecondDerivToTorus i j ψ z.2 := by
  dsimp only [ofSeparated]
  exact hessian_ofWeakParabolic _ _ _ _ _ _ _ _ _ _ i j

theorem laplacian_ofSeparated {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) :
    (laplacian (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => H z.1 * TorusW2p.smoothLaplacianToTorus ψ z.2 := by
  have hsum : (laplacian (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[
      cylinderMeasure d T]
      ∑ i : Fin d, (hessian i i (ofSeparated T p hH ψ) : ℝ × UnitAddTorus (Fin d) → ℝ) := by
    rw [show laplacian (ofSeparated T p hH ψ) =
        ∑ i : Fin d, hessian i i (ofSeparated T p hH ψ) by
      simp only [laplacian, SpaceW2p.laplacian, hessian, ContinuousLinearMap.comp_apply, sum_apply]]
    exact Lp.coeFn_finsetSum Finset.univ (fun i => hessian i i (ofSeparated T p hH ψ))
  refine hsum.trans ?_
  have hp : ∀ᵐ z ∂cylinderMeasure d T, ∀ i : Fin d,
      hessian i i (ofSeparated T p hH ψ) z =
        H z.1 * TorusW2p.smoothSecondDerivToTorus i i ψ z.2 :=
    ae_all_iff.mpr fun i => hessian_ofSeparated T p hH ψ i i
  filter_upwards [hp] with z hz
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl fun i _ => hz i, ← Finset.mul_sum]
  rfl

/-- Slice trace of an embedded separated function `H(t) ψ(x)` at `s ∈ [0, T]` (`0 < T`). -/
theorem sliceTrace_ofSeparated {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (ψ : SmoothPeriodic d) :
    sliceTrace hT p hs (ofSeparated T p hH ψ) =
      (((C1PeriodicTest.separated H hH ψ).slice_memLp_top s).mono_exponent (p := p) le_top).toLp
        (fun x => H s * ψ.toTorus x) := by
  let φ : C1PeriodicTest d := C1PeriodicTest.separated H hH ψ
  have hsob : toSobolevGraph (ofSeparated T p hH ψ) =
      CylinderGreen.c1SobolevGraph hT.le p φ := by
    apply Cylinder.valueMap_injective d T p
    apply Lp.ext
    exact (value_ofSeparated T p hH ψ).trans
      (MemLp.coeFn_toLp ((φ.toCylinder_memLp_top T).mono_exponent le_top)).symm
  change CylinderTraceTheorem.sliceTrace hT p hs (toSobolevGraph (ofSeparated T p hH ψ)) = _
  rw [hsob, CylinderTraceTheorem.sliceTrace_c1 hT p hs φ]
  rfl

end ParabolicW2p

end

end AnalysisBase.Sobolev.CylinderW2p

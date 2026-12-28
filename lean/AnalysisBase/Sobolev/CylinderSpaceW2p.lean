/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderWeakHessian

/-! # The second-order spatial Sobolev space `Lᵖ(0, T; W^{2,p}(𝕋ᵈ))` on the cylinder

`SpaceW2p d T p`, built as a closed consistency subspace of `CylinderLp` triples `(u, ∇u, D²u)`
with continuous linear maps `value`, `gradient`, `hessian`, `laplacian`, exact max norm,
completeness for all `1 ≤ p ≤ ∞`, and reflexivity, separable dual and bounded weak sequential
compactness for `1 < p < ∞`. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderTrace

namespace AnalysisBase.Sobolev.CylinderW2p

noncomputable section

/-! ### Private dual-separability helpers -/

private theorem separable_dual_pi {ι : Type*} [Finite ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, TopologicalSpace.SeparableSpace (StrongDual ℝ (E i))] :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (∀ i, E i)) := by
  classical
  let := Fintype.ofFinite ι
  let L : (∀ i, StrongDual ℝ (E i)) →L[ℝ] StrongDual ℝ (∀ i, E i) :=
    ∑ i, ((ContinuousLinearMap.proj (R := ℝ) (φ := E) i).precomp ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => StrongDual ℝ (E i)) i)
  have hL : Function.Surjective L := fun f =>
    ⟨fun i => f.comp (ContinuousLinearMap.single ℝ E i), by
      ext v
      simpa [L, Finset.sum_apply] using
        ContinuousLinearMap.sum_comp_single (R := ℝ) (φ := E) f v⟩
  exact hL.denseRange.separableSpace L.continuous

namespace Helpers

/-- The strong dual of a product of two normed spaces with separable strong duals is separable. -/
theorem separable_dual_prod {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace (StrongDual ℝ X)]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace.SeparableSpace (StrongDual ℝ Y)] :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (X × Y)) := by
  let e : (StrongDual ℝ X × StrongDual ℝ Y) ≃L[ℝ] StrongDual ℝ (X × Y) :=
    ContinuousLinearMap.coprodEquivL ℝ
  exact e.surjective.denseRange.separableSpace e.continuous

end Helpers

open Helpers

namespace Helpers

/-- The strong dual of a closed-or-arbitrary submodule of a normed space with separable strong dual
is separable (by Hahn–Banach restriction). -/
theorem separable_dual_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] (S : Submodule ℝ E) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ S) := by
  let R : StrongDual ℝ E →L[ℝ] StrongDual ℝ S := S.subtypeL.precomp ℝ
  have hR : Function.Surjective R := fun g =>
    let ⟨f, hf, _⟩ := exists_extension_norm_eq S g
    ⟨f, ContinuousLinearMap.ext hf⟩
  exact hR.denseRange.separableSpace R.continuous

end Helpers

/-! ### The second-order spatial Sobolev space `SpaceW2p d T p = Lᵖ(0, T; W^{2,p}(𝕋ᵈ))` -/

/-- Value, spatial gradient, and spatial Hessian classes in `CylinderLp d T p`, equipped with the
inherited finite-product maximum norm. -/
abbrev SpaceW2pJet (d : ℕ) (T : ℝ) (p : ℝ≥0∞) :=
  (CylinderLp d T p × (Fin d → CylinderLp d T p)) × (Fin d → Fin d → CylinderLp d T p)

private def jetValue {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    SpaceW2pJet d T p →L[ℝ] CylinderLp d T p :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)

private def jetGrad {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin d) :
    SpaceW2pJet d T p →L[ℝ] CylinderLp d T p :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

private def jetHess {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i j : Fin d) :
    SpaceW2pJet d T p →L[ℝ] CylinderLp d T p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => CylinderLp d T p) j).comp
    ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d => Fin d → CylinderLp d T p) i).comp
      (ContinuousLinearMap.snd ℝ (CylinderLp d T p × (Fin d → CylinderLp d T p))
        (Fin d → Fin d → CylinderLp d T p)))

private def spaceGradResidual {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (i : Fin d) (φ : C1PeriodicTest d) : SpaceW2pJet d T p →L[ℝ] ℝ :=
  (testPairing φ.toCylinder (φ.toCylinder_memLp_top T)).comp (jetGrad i) +
    (testPairing (φ.spaceDeriv i) (φ.spaceDeriv_memLp_top T i)).comp jetValue

private def spaceHessResidual {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (i j : Fin d) (φ : C1PeriodicTest d) : SpaceW2pJet d T p →L[ℝ] ℝ :=
  (testPairing φ.toCylinder (φ.toCylinder_memLp_top T)).comp (jetHess i j) +
    (testPairing (φ.spaceDeriv i) (φ.spaceDeriv_memLp_top T i)).comp (jetGrad j)

/-- Closed weak spatial Hessian graph inside `SpaceW2pJet d T p`. -/
def weakSpaceHessianGraph (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (SpaceW2pJet d T p) :=
  (⨅ a : Fin d × C1PeriodicTest d, (spaceGradResidual (T := T) (p := p) a.1 a.2).ker) ⊓
    ⨅ a : (Fin d × Fin d) × C1PeriodicTest d,
      (spaceHessResidual (T := T) (p := p) a.1.1 a.1.2 a.2).ker

/-- Spatial second-order Sobolev space `Lᵖ(0, T; W^{2,p}(𝕋ᵈ))` on the cylinder `(0, T) × 𝕋ᵈ` for
`1 ≤ p ≤ ∞`. -/
abbrev SpaceW2p (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  ↥(weakSpaceHessianGraph d T p)

/-- Membership in `weakSpaceHessianGraph` is equivalent to `HasWeakSpaceHessian` of the value,
gradient, and Hessian coordinates. -/
theorem mem_weakSpaceHessianGraph_iff {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SpaceW2pJet d T p) :
    u ∈ weakSpaceHessianGraph d T p ↔
      HasWeakSpaceHessian (T := T) u.1.1 (fun i => u.1.2 i) (fun i j => u.2 i j) := by
  have hint : ∀ w : CylinderLp d T p, Integrable w (cylinderMeasure d T) := fun w =>
    (Lp.memLp w).integrable Fact.out
  simp only [weakSpaceHessianGraph, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    spaceGradResidual, spaceHessResidual, ContinuousLinearMap.coe_coe, add_apply,
    ContinuousLinearMap.comp_apply, jetValue, jetGrad, jetHess,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    testPairing_apply, Prod.forall]
  constructor
  · rintro ⟨hg, hh⟩
    exact ⟨fun i => ⟨hint _, hint _, fun φ => eq_neg_of_add_eq_zero_left (hg i φ)⟩,
      fun i j => ⟨hint _, hint _, fun φ => eq_neg_of_add_eq_zero_left (hh i j φ)⟩⟩
  · rintro ⟨hg, hh⟩
    exact ⟨fun i φ => eq_neg_iff_add_eq_zero.mp ((hg i).2.2 φ),
      fun i j φ => eq_neg_iff_add_eq_zero.mp ((hh i j).2.2 φ)⟩

/-- `weakSpaceHessianGraph d T p` is norm closed in `SpaceW2pJet d T p`. -/
theorem weakSpaceHessianGraph_isClosed (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (weakSpaceHessianGraph d T p : Set (SpaceW2pJet d T p)) := by
  simp only [weakSpaceHessianGraph, Submodule.coe_inf, Submodule.coe_iInf]
  exact (isClosed_iInter fun a : Fin d × C1PeriodicTest d =>
      (spaceGradResidual (T := T) (p := p) a.1 a.2).isClosed_ker).inter
    (isClosed_iInter fun a : (Fin d × Fin d) × C1PeriodicTest d =>
      (spaceHessResidual (T := T) (p := p) a.1.1 a.1.2 a.2).isClosed_ker)

/-- `SpaceW2p d T p` is a Banach space for every `1 ≤ p ≤ ∞`. -/
instance spaceW2p_complete (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (SpaceW2p d T p) :=
  (weakSpaceHessianGraph_isClosed d T p).completeSpace_coe

namespace SpaceW2p

/-- Value coordinate projection `SpaceW2p d T p →L[ℝ] CylinderLp d T p`. -/
def value {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    SpaceW2p d T p →L[ℝ] CylinderLp d T p :=
  jetValue.comp (weakSpaceHessianGraph d T p).subtypeL

/-- First-order spatial derivative projection `SpaceW2p d T p →L[ℝ] CylinderLp d T p`. -/
def gradient {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin d) :
    SpaceW2p d T p →L[ℝ] CylinderLp d T p :=
  (jetGrad i).comp (weakSpaceHessianGraph d T p).subtypeL

/-- Second-order spatial derivative projection `∂ᵢ ∂ⱼ u` in `CylinderLp d T p`. -/
def hessian {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i j : Fin d) :
    SpaceW2p d T p →L[ℝ] CylinderLp d T p :=
  (jetHess i j).comp (weakSpaceHessianGraph d T p).subtypeL

/-- Weak spatial Laplacian `Δₓ u = ∑ᵢ ∂ᵢ∂ᵢ u` in `CylinderLp d T p`. -/
def laplacian {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    SpaceW2p d T p →L[ℝ] CylinderLp d T p :=
  ∑ i : Fin d, hessian i i

/-- Every element of `SpaceW2p d T p` satisfies `HasWeakSpaceHessian` in its coordinates. -/
theorem hasWeakSpaceHessian {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SpaceW2p d T p) :
    HasWeakSpaceHessian (T := T) (value u) (fun i => gradient i u)
      (fun i j => hessian i j u) :=
  (mem_weakSpaceHessianGraph_iff u.val).mp u.property

/-- First-order weak spatial derivative relation for `u : SpaceW2p d T p`. -/
theorem hasWeakSpaceDeriv_gradient {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SpaceW2p d T p) (i : Fin d) :
    HasWeakSpaceDeriv (T := T) i (value u) (gradient i u) :=
  (hasWeakSpaceHessian u).1 i

/-- Second-order weak spatial derivative relation for `u : SpaceW2p d T p`. -/
theorem hasWeakSpaceDeriv_hessian {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SpaceW2p d T p) (i j : Fin d) :
    HasWeakSpaceDeriv (T := T) i (gradient j u) (hessian i j u) :=
  (hasWeakSpaceHessian u).2 i j

/-- Schwarz symmetry of weak spatial second derivatives in `SpaceW2p d T p`. -/
theorem hessian_comm {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SpaceW2p d T p) (i j : Fin d) : hessian i j u = hessian j i u :=
  Lp.ext (hasWeakSpaceHessian_symm (hasWeakSpaceHessian u) i j)

/-- Exact characterization of the inherited maximum graph norm on `SpaceW2p d T p` (all `d : ℕ`). -/
theorem norm_eq {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SpaceW2p d T p) :
    ‖u‖ = max (max ‖value u‖ ‖fun i => gradient i u‖) ‖fun i j => hessian i j u‖ := by
  rw [← Submodule.norm_coe u, Prod.norm_def, Prod.norm_def]
  rfl

/-- `‖value u‖ ≤ ‖u‖` on `SpaceW2p d T p`. -/
theorem norm_value_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SpaceW2p d T p) :
    ‖value u‖ ≤ ‖u‖ :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans_eq (norm_eq u).symm

/-- `‖gradient i u‖ ≤ ‖u‖` on `SpaceW2p d T p`. -/
theorem norm_gradient_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SpaceW2p d T p) (i : Fin d) : ‖gradient i u‖ ≤ ‖u‖ :=
  (norm_le_pi_norm (fun j => gradient j u) i).trans
    (((le_max_right _ _).trans (le_max_left _ _)).trans_eq (norm_eq u).symm)

/-- `‖hessian i j u‖ ≤ ‖u‖` on `SpaceW2p d T p`. -/
theorem norm_hessian_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SpaceW2p d T p) (i j : Fin d) : ‖hessian i j u‖ ≤ ‖u‖ :=
  ((norm_le_pi_norm (hessian i · u) j).trans (norm_le_pi_norm (fun a b => hessian a b u) i)).trans
    ((le_max_right _ _).trans_eq (norm_eq u).symm)

/-- `‖laplacian u‖ ≤ d * ‖u‖` on `SpaceW2p d T p`. -/
theorem norm_laplacian_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SpaceW2p d T p) :
    ‖laplacian u‖ ≤ (d : ℝ) * ‖u‖ := by
  rw [show laplacian u = ∑ i : Fin d, hessian i i u by simp only [laplacian, sum_apply]]
  calc
    ‖∑ i : Fin d, hessian i i u‖ ≤ ∑ i : Fin d, ‖hessian i i u‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖u‖ := Finset.sum_le_sum fun i _ => norm_hessian_le u i i
    _ = (d : ℝ) * ‖u‖ := by simp

/-- The value projection `SpaceW2p.value` is injective. -/
theorem value_injective {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (value : SpaceW2p d T p → CylinderLp d T p) := by
  intro u v huv
  have hw := hasWeakSpaceHessian u
  have hv := hasWeakSpaceHessian v
  have hgu : ∀ i, gradient i u = gradient i v := fun i => by
    apply Lp.ext
    have hui : HasWeakSpaceDeriv (T := T) i (value v) (gradient i u) :=
      (hasWeakSpaceDeriv_congr (by rw [huv]) (ae_eq_refl _)).mp (hw.1 i)
    exact hui.unique (hv.1 i)
  have hhu : ∀ i j, hessian i j u = hessian i j v := fun i j => by
    apply Lp.ext
    have huij : HasWeakSpaceDeriv (T := T) i (gradient j v) (hessian i j u) :=
      (hasWeakSpaceDeriv_congr (by dsimp only; rw [hgu j]) (ae_eq_refl _)).mp (hw.2 i j)
    exact huij.unique (hv.2 i j)
  apply Subtype.ext
  apply Prod.ext
  · exact Prod.ext huv (funext hgu)
  · ext1 i; ext1 j; exact hhu i j

/-- Assemble an element of `SpaceW2p d T p` from `MemLp` representatives satisfying
`HasWeakSpaceHessian`. -/
def ofWeakSpaceHessian {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hh : ∀ i j, MemLp (h i j) p (cylinderMeasure d T))
    (hw : HasWeakSpaceHessian (T := T) f g h) : SpaceW2p d T p :=
  let jet : SpaceW2pJet d T p :=
    ((hf.toLp f, fun i => (hg i).toLp (g i)), fun i j => (hh i j).toLp (h i j))
  ⟨jet, (mem_weakSpaceHessianGraph_iff jet).mpr
    ((hasWeakSpaceHessian_congr (MemLp.coeFn_toLp hf).symm
      (fun i => (MemLp.coeFn_toLp (hg i)).symm)
      (fun i j => (MemLp.coeFn_toLp (hh i j)).symm)).mp hw)⟩

theorem value_ofWeakSpaceHessian {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hh : ∀ i j, MemLp (h i j) p (cylinderMeasure d T))
    (hw : HasWeakSpaceHessian (T := T) f g h) :
    (value (ofWeakSpaceHessian f g h hf hg hh hw) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[
      cylinderMeasure d T] f := by
  dsimp [value, jetValue, ofWeakSpaceHessian]
  exact MemLp.coeFn_toLp hf

theorem gradient_ofWeakSpaceHessian {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hh : ∀ i j, MemLp (h i j) p (cylinderMeasure d T))
    (hw : HasWeakSpaceHessian (T := T) f g h) (i : Fin d) :
    (gradient i (ofWeakSpaceHessian f g h hf hg hh hw) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[
      cylinderMeasure d T] g i := by
  dsimp [gradient, jetGrad, ofWeakSpaceHessian]
  exact MemLp.coeFn_toLp (hg i)

theorem hessian_ofWeakSpaceHessian {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hh : ∀ i j, MemLp (h i j) p (cylinderMeasure d T))
    (hw : HasWeakSpaceHessian (T := T) f g h) (i j : Fin d) :
    (hessian i j (ofWeakSpaceHessian f g h hf hg hh hw) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[
      cylinderMeasure d T] h i j := by
  dsimp [hessian, jetHess, ofWeakSpaceHessian]
  exact MemLp.coeFn_toLp (hh i j)

/-- `SpaceW2p d T p` is separable for every finite exponent `1 ≤ p < ∞`. -/
theorem separableSpace (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (SpaceW2p d T p) := by
  have : Fact (p ≠ ⊤) := ⟨hp_top⟩
  have : SecondCountableTopology (CylinderLp d T p) := Lp.SecondCountableTopology
  infer_instance

/-- `SpaceW2p d T p` is reflexive for `1 < p < ∞`. -/
theorem reflexive (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (SpaceW2p d T p)) := by
  have hLp := AnalysisBase.Lp.reflexive_lp (μ := cylinderMeasure d T) hp hp_top
  have hG : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Fin d → CylinderLp d T p)) :=
    AnalysisBase.FunctionalAnalysis.reflexive_pi (fun _ => hLp)
  have hH : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Fin d → Fin d → CylinderLp d T p)) :=
    AnalysisBase.FunctionalAnalysis.reflexive_pi fun _ =>
      AnalysisBase.FunctionalAnalysis.reflexive_pi fun _ => hLp
  exact AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed
    (AnalysisBase.FunctionalAnalysis.reflexive_prod
      (AnalysisBase.FunctionalAnalysis.reflexive_prod hLp hG) hH)
    (weakSpaceHessianGraph d T p) (weakSpaceHessianGraph_isClosed d T p)

/-- The strong dual of `SpaceW2p d T p` is separable for `1 < p < ∞`. -/
theorem separableSpace_dual (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (SpaceW2p d T p)) := by
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (CylinderLp d T p)) :=
    AnalysisBase.Lp.separableSpace_dual_lp hp hp_top
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (Fin d → CylinderLp d T p)) :=
    separable_dual_pi _
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (Fin d → Fin d → CylinderLp d T p)) :=
    separable_dual_pi _
  have : TopologicalSpace.SeparableSpace
      (StrongDual ℝ (CylinderLp d T p × (Fin d → CylinderLp d T p))) :=
    separable_dual_prod
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (SpaceW2pJet d T p)) :=
    separable_dual_prod
  exact separable_dual_submodule (weakSpaceHessianGraph d T p)

/-- Every bounded sequence in `SpaceW2p d T p` (`1 < p < ∞`) has a weakly convergent
subsequence. -/
theorem exists_subseq_weakly_tendsto {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → SpaceW2p d T p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (v : SpaceW2p d T p) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ F : StrongDual ℝ (SpaceW2p d T p),
        Tendsto (fun n => F (u (φ n))) atTop (𝓝 (F v)) := by
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (SpaceW2p d T p)) :=
    separableSpace_dual d T p hp hp_top
  exact AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto
    (X := SpaceW2p d T p) (reflexive d T p hp hp_top) hu

/-- If a bounded sequence in `SpaceW2p d T p` (`1 < p < ∞`) converges weakly in `CylinderLp`, its
weak limit lies in `SpaceW2p d T p`. -/
theorem exists_of_bounded_weak_limit {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → SpaceW2p d T p}
    (hu : Bornology.IsBounded (Set.range u)) {v : CylinderLp d T p}
    (hv : ∀ F : StrongDual ℝ (CylinderLp d T p),
      Tendsto (fun n => F (value (u n))) atTop (𝓝 (F v))) :
    ∃ w : SpaceW2p d T p, value w = v := by
  obtain ⟨w, φ, hφ, hw⟩ := exists_subseq_weakly_tendsto hp hp_top hu
  have hFeq : ∀ F : StrongDual ℝ (CylinderLp d T p), F (value w) = F v := fun F =>
    tendsto_nhds_unique (hw (F.comp value)) ((hv F).comp hφ.tendsto_atTop)
  obtain ⟨F, _, hF⟩ := exists_dual_vector'' (𝕜 := ℝ) (value w - v)
  rw [map_sub, hFeq F, sub_self] at hF
  exact ⟨w, sub_eq_zero.mp (norm_eq_zero.mp hF.symm)⟩

end SpaceW2p

end

end AnalysisBase.Sobolev.CylinderW2p

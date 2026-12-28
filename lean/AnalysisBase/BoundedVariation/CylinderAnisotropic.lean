/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.Spec.Sobolev.Cylinder
import AnalysisBase.Sobolev.CylinderPeriodicExtension

/-!
# Anisotropic bounded variation on the periodic cylinder

Definitions of the *anisotropic* BV relation on the cylinder `(0,T) × 𝕋ᵈ`, with a finite signed
measure for the time derivative and an integrable function for the spatial gradient, and of
averaged time traces.

* `AnalysisBase.BoundedVariation.HasAnisotropicBV`: `u ∈ L¹`, its spatial weak gradient is the
  `L¹` function `g`, and its weak time derivative is the finite signed measure `τ`, supported in
  the open cylinder.
* `AnalysisBase.BoundedVariation.HasTimeTraces`: averaged interior `L¹` traces.
* `AnalysisBase.BoundedVariation.euclideanCylinderCell`, `cellLift`: the lift to one open
  Euclidean fundamental cell.
* `AnalysisBase.BoundedVariation.anisotropic_memBV_cell`: the anisotropic relation implies
  Euclidean `MemBV` on the open cell, with the variation bounded by `|τ|(Q) + ‖g‖₁`.
  The implication is one way: BV on a single cell does not exclude a spatial seam jump.

These definitions are new and need the owner's approval before they are used by a challenge.
-/

set_option autoImplicit false

open MeasureTheory Filter Set AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderPeriodicExtension
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- The open cylinder `(0,T) × 𝕋ᵈ` inside `ℝ × 𝕋ᵈ`. -/
def openCylinder (d : ℕ) (T : ℝ) : Set (ℝ × UnitAddTorus (Fin d)) := Ioo 0 T ×ˢ univ

/-- The complement of the open cylinder is measurable. -/
theorem measurableSet_openCylinder_compl (d : ℕ) (T : ℝ) : MeasurableSet (openCylinder d T)ᶜ :=
  (measurableSet_Ioo.prod MeasurableSet.univ).compl

/-- The anisotropic BV relation on the cylinder: `u ∈ L¹`, the spatial weak gradient is the
integrable function `g`, and the time derivative is the finite signed measure `τ`, carried by the
open cylinder, tested against periodic `C¹` functions vanishing at both time faces. -/
def HasAnisotropicBV {d : ℕ} (T : ℝ) (u : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) : Prop :=
  0 < T ∧ Integrable u (cylinderMeasure d T) ∧
    Integrable g (cylinderMeasure d T) ∧ τ.variation (openCylinder d T)ᶜ = 0 ∧
    (∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      τ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•τ) =
        -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T)) ∧
    ∀ i : Fin d, HasWeakSpaceDeriv (T := T) i u (fun z => g z i)

/-- Averaged interior traces at the two time faces, independent of null time slices. -/
def HasTimeTraces {d : ℕ} (T : ℝ) (u : ℝ × UnitAddTorus (Fin d) → ℝ)
    (a b : UnitAddTorus (Fin d) → ℝ) : Prop :=
  0 < T ∧ Integrable u (cylinderMeasure d T) ∧
    Integrable a (torusMeasure d) ∧ Integrable b (torusMeasure d) ∧
    Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo 0 r, ∫ x, |u (t, x) - a x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo (T - r) T, ∫ x, |u (t, x) - b x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0)

/-- One open Euclidean fundamental cell of the cylinder, with no periodic gluing of its
spatial boundary. -/
def euclideanCylinderCell (d : ℕ) (T : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {z | z 0 ∈ Ioo 0 T ∧ ∀ i : Fin d, z i.succ ∈ Ioo 0 1}

/-- The cell point `(z₀, (z₁, …, z_d))` as a cylinder point. -/
def cellMap {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ × UnitAddTorus (Fin d) :=
  (z 0, torusQuotient d (WithLp.toLp 2 (fun i : Fin d => z i.succ)))

/-- The lift of a cylinder function to the Euclidean cell. -/
def cellLift {d : ℕ} (u : ℝ × UnitAddTorus (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  u (z 0, torusQuotient d (WithLp.toLp 2 (fun i : Fin d => z i.succ)))

theorem cellLift_eq {d : ℕ} (u : ℝ × UnitAddTorus (Fin d) → ℝ) :
    cellLift u = u ∘ cellMap := rfl

/-! ### Measure transfer between the Euclidean cell and the cylinder -/

/-- Splitting a Euclidean point into its time coordinate and its spatial part. -/
def splitPoint {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ × EuclideanSpace ℝ (Fin d) :=
  (z 0, WithLp.toLp 2 (fun i : Fin d => z i.succ))

theorem splitPoint_measurePreserving (d : ℕ) :
    MeasurePreserving (splitPoint (d := d)) volume volume := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (d + 1))
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (d + 1) => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin d))
  have h4 := h3.comp (h2.comp h1)
  convert h4 using 1
  funext z
  refine Prod.ext rfl ?_
  ext i
  rfl

theorem ae_openUnitCell_eq_euclideanCell (d : ℕ) :
    openUnitCell d =ᵐ[volume] euclideanCell d := by
  have h : {x : Fin d → ℝ | ∀ i, x i ∈ Ioo (0 : ℝ) 1} =ᵐ[volume]
      {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    simpa only [Set.pi, Set.mem_univ, forall_const, volume_pi] using
      (Measure.ae_eq_set_pi (I := Set.univ) (μ := fun _ : Fin d => (volume : Measure ℝ))
        (s := fun _ => Ioo (0 : ℝ) 1) (t := fun _ => Ioc (0 : ℝ) 1)
        (fun _ _ => Ioo_ae_eq_Ioc))
  exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae h

theorem measurableSet_openUnitCell (d : ℕ) : MeasurableSet (openUnitCell d) := by
  have h := MeasurableSet.univ_pi' (fun _ : Fin d =>
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1)))
  exact h.preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

theorem restrict_openUnitCell (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (openUnitCell d) =
      volume.restrict (euclideanCell d) :=
  Measure.restrict_congr_set (ae_openUnitCell_eq_euclideanCell d)

theorem euclideanCylinderCell_eq {d : ℕ} (T : ℝ) :
    euclideanCylinderCell d T = splitPoint ⁻¹' (Ioo 0 T ×ˢ openUnitCell d) := by
  ext z
  simp [euclideanCylinderCell, splitPoint, openUnitCell, Set.mem_prod]

theorem measurableSet_euclideanCylinderCell (d : ℕ) (T : ℝ) :
    MeasurableSet (euclideanCylinderCell d T) := by
  rw [euclideanCylinderCell_eq]
  exact (splitPoint_measurePreserving d).measurable
    (measurableSet_Ioo.prod (measurableSet_openUnitCell d))

theorem cellMap_measurePreserving (d : ℕ) (T : ℝ) :
    MeasurePreserving (cellMap (d := d)) (volume.restrict (euclideanCylinderCell d T))
      (cylinderMeasure d T) := by
  have h1 := (splitPoint_measurePreserving d).restrict_preimage
    (measurableSet_Ioo.prod (measurableSet_openUnitCell d) :
      MeasurableSet (Ioo 0 T ×ˢ openUnitCell d))
  have e : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
      (Ioo 0 T ×ˢ openUnitCell d) =
      ((volume : Measure ℝ).restrict (Ioo 0 T)).prod
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (euclideanCell d)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_openUnitCell]
  rw [← euclideanCylinderCell_eq, e] at h1
  have h2 := (MeasurePreserving.id ((volume : Measure ℝ).restrict (Ioo 0 T))).prod
    (torusQuotient_measurePreserving d)
  have h3 := h2.comp h1
  exact h3

/-- Integrals over the Euclidean cell are integrals over the cylinder. -/
theorem integral_cell_comp {d : ℕ} (T : ℝ) {H : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hH : AEStronglyMeasurable H (cylinderMeasure d T)) :
    ∫ z in euclideanCylinderCell d T, H (cellMap z) = ∫ z, H z ∂cylinderMeasure d T := by
  have hm := cellMap_measurePreserving d T
  rw [← hm.map_eq] at hH ⊢
  exact (integral_map hm.measurable.aemeasurable hH).symm

/-! ### Cell components as periodic tests -/

/-- The linear embedding `(t, x) ↦ (t, x₁, …, x_d)` of `ℝ × ℝᵈ` into `ℝᵈ⁺¹`. -/
def joinPoint (d : ℕ) : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 (Fin.cons p.1 (fun i => p.2 i) : Fin (d + 1) → ℝ)
      map_add' := by
        intro p q
        ext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp
      map_smul' := by
        intro c p
        ext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp }

@[simp] theorem joinPoint_zero {d : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    joinPoint d p 0 = p.1 := by simp [joinPoint]

@[simp] theorem joinPoint_succ {d : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    joinPoint d p i.succ = p.2 i := by simp [joinPoint]

theorem splitPoint_joinPoint {d : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    splitPoint (joinPoint d p) = p := by
  refine Prod.ext (by simp [splitPoint]) ?_
  ext i
  simp [splitPoint]

theorem joinPoint_splitPoint {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    joinPoint d (splitPoint z) = z := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [splitPoint]

theorem joinPoint_time {d : ℕ} :
    joinPoint d ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) = EuclideanSpace.single 0 1 := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

theorem joinPoint_space {d : ℕ} (i : Fin d) :
    joinPoint d ((0 : ℝ), (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d))) =
      EuclideanSpace.single i.succ 1 := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp

theorem fderiv_comp_joinPoint {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hf : Differentiable ℝ f) (p v : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun q => f (joinPoint d q)) p v = fderiv ℝ f (joinPoint d p) (joinPoint d v) := by
  have := (hf (joinPoint d p)).hasFDerivAt.comp p (joinPoint d).hasFDerivAt
  rw [show (fun q => f (joinPoint d q)) = f ∘ joinPoint d from rfl, this.fderiv]
  rfl

theorem torusSection_torusQuotient {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclideanCell d) : torusSection d (torusQuotient d x) = x := by
  let y : Cell d := ⟨WithLp.ofLp x, by simpa [euclideanCell] using hx⟩
  have h : cellEquiv d (torusQuotient d x) = y :=
    periodize_cell d (fun y : Cell d => y) y
  simp [torusSection, h, y]

theorem openUnitCell_subset (d : ℕ) : openUnitCell d ⊆ euclideanCell d :=
  fun _ hx i => ⟨(hx i).1, (hx i).2.le⟩

theorem cylinderSection_cellMap {d : ℕ} {T : ℝ} {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : z ∈ euclideanCylinderCell d T) : cylinderSection d (cellMap z) = splitPoint z := by
  have hx : (WithLp.toLp 2 (fun i : Fin d => z i.succ) : EuclideanSpace ℝ (Fin d)) ∈
      euclideanCell d := openUnitCell_subset d fun i => hz.2 i
  simp only [cylinderSection, cellMap, splitPoint]
  rw [torusSection_torusQuotient hx]

/-- A cell-supported `C¹` function on `ℝᵈ⁺¹` is, on the cell, a periodic `C¹` test on the
cylinder vanishing at both time faces; its derivatives are the coordinate derivatives. -/
theorem exists_test_of_cell {d : ℕ} {T : ℝ} (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ euclideanCylinderCell d T) :
    ∃ P : C1PeriodicTest d, P.InteriorTime T ∧
      (∀ w, P.toCylinder w = f (joinPoint d (cylinderSection d w))) ∧
      (∀ z ∈ euclideanCylinderCell d T, P.timeDeriv (cellMap z) = coordDeriv f 0 z) ∧
      (∀ z ∈ euclideanCylinderCell d T, ∀ i : Fin d,
        P.spaceDeriv i (cellMap z) = coordDeriv f i.succ z) := by
  set ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q => f (joinPoint d q) with hψ
  have hψc : ContDiff ℝ 1 ψ := hf.comp (joinPoint d).contDiff
  have hmem : ∀ q ∈ tsupport ψ, q ∈ Ioo 0 T ×ˢ openUnitCell d := by
    intro q hq
    have h0 : tsupport ψ ⊆ joinPoint d ⁻¹' tsupport f := by
      refine closure_minimal ?_ ((isClosed_tsupport f).preimage (joinPoint d).continuous)
      intro q hq
      exact subset_tsupport f hq
    have h2 := hs (h0 hq)
    rw [euclideanCylinderCell_eq] at h2
    have h3 : splitPoint (joinPoint d q) ∈ Ioo 0 T ×ˢ openUnitCell d := h2
    rwa [splitPoint_joinPoint] at h3
  have hψs : tsupport ψ ⊆ univ ×ˢ openUnitCell d := fun q hq => ⟨mem_univ _, (hmem q hq).2⟩
  have hvan : ∀ t, t ∉ Ioo 0 T → ∀ x, ψ (t, x) = 0 := by
    intro t ht x
    by_contra hne
    exact ht (hmem (t, x) (subset_tsupport _ (Function.mem_support.mpr hne))).1
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_periodicTest hψc hψs
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  refine ⟨P, ⟨hP3 0 (hvan 0 (by simp)), hP3 T (hvan T (by simp))⟩, ?_, ?_, ?_⟩
  · intro w
    exact hP1 w.1 _ (torusSection_mem_cell d w.2)
  · intro z hz
    have hsec := cylinderSection_cellMap hz
    have hcell : (splitPoint z).2 ∈ euclideanCell d :=
      openUnitCell_subset d fun i => hz.2 i
    change fderiv ℝ P (cylinderSection d (cellMap z)) (1, 0) = _
    rw [hsec, hP2 (splitPoint z).1 (splitPoint z).2 hcell]
    have := fderiv_comp_joinPoint f hdiff (splitPoint z) (1, 0)
    simp only [hψ]
    rw [this, joinPoint_splitPoint, joinPoint_time]
    rfl
  · intro z hz i
    have hsec := cylinderSection_cellMap hz
    have hcell : (splitPoint z).2 ∈ euclideanCell d :=
      openUnitCell_subset d fun i => hz.2 i
    change fderiv ℝ P (cylinderSection d (cellMap z)) (0, EuclideanSpace.single i 1) = _
    rw [hsec, hP2 (splitPoint z).1 (splitPoint z).2 hcell]
    have := fderiv_comp_joinPoint f hdiff (splitPoint z) (0, EuclideanSpace.single i 1)
    simp only [hψ]
    rw [this, joinPoint_splitPoint, joinPoint_space]
    rfl

/-! ### The bound on the variational pairing -/

theorem norm_tail_le {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖(WithLp.toLp 2 (fun i : Fin d => w i.succ) : EuclideanSpace ℝ (Fin d))‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_succ]
  simp only [WithLp.ofLp_toLp]
  have : 0 ≤ ‖w 0‖ ^ 2 := by positivity
  linarith

theorem integral_mul_div_le {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))} (hBV : HasAnisotropicBV T u g τ)
    (φ : UnitField (d + 1) (euclideanCylinderCell d T)) :
    (∫ x in euclideanCylinderCell d T, cellLift u x * div φ.val x) ≤
      (τ.variation univ).toReal + ∫ z, ‖g z‖ ∂cylinderMeasure d T := by
  obtain ⟨hT, hu, hg, hτ0, htime, hspace⟩ := hBV
  have : IsFiniteMeasure τ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  have hmeasΩ : MeasurableSet (euclideanCylinderCell d T) := measurableSet_euclideanCylinderCell d T
  have hc1 : ∀ j, ContDiff ℝ 1 (fun y => φ.val y j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp φ.regular
  have hsupp : ∀ j, tsupport (fun y => φ.val y j) ⊆ (euclideanCylinderCell d T) := fun j =>
    (tsupport_comp_subset (g := fun y : EuclideanSpace ℝ (Fin (d + 1)) => y j) rfl
      φ.val).trans φ.inside
  have hcs : ∀ j, HasCompactSupport (fun y => φ.val y j) := fun j =>
    φ.compact.comp_left (g := fun y : EuclideanSpace ℝ (Fin (d + 1)) => y j) rfl
  have hDcont : ∀ j k, Continuous (coordDeriv (fun y => φ.val y j) k) := fun j k =>
    ((hc1 j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDbdd : ∀ j k, ∃ C, ∀ x, ‖coordDeriv (fun y => φ.val y j) k x‖ ≤ C := fun j k => by
    have h1 : HasCompactSupport (coordDeriv (fun y => φ.val y j) k) :=
      ((hcs j).fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ =>
        L (EuclideanSpace.single k 1)) (by simp)
    exact h1.exists_bound_of_continuous (hDcont j k)
  have hint : Integrable (cellLift u) (volume.restrict (euclideanCylinderCell d T)) :=
    ((cellMap_measurePreserving d T).integrable_comp hu.aestronglyMeasurable).mpr hu
  have hterm : ∀ j k, Integrable (fun x => cellLift u x * coordDeriv (fun y => φ.val y j) k x)
      (volume.restrict (euclideanCylinderCell d T)) := fun j k => by
    obtain ⟨C, hC⟩ := hDbdd j k
    exact hint.mul_bdd (hDcont j k).aestronglyMeasurable (Eventually.of_forall hC)
  have hsplit : (∫ x in (euclideanCylinderCell d T), cellLift u x * div φ.val x) =
      ∑ j : Fin (d + 1), ∫ x in (euclideanCylinderCell d T),
        cellLift u x * coordDeriv (fun y => φ.val y j) j x := by
    have : ∀ x, cellLift u x * div φ.val x =
        ∑ j : Fin (d + 1), cellLift u x * coordDeriv (fun y => φ.val y j) j x := fun x => by
      rw [← Finset.mul_sum]; rfl
    simp_rw [this]
    exact integral_finsetSum _ fun j _ => hterm j j
  rw [hsplit, Fin.sum_univ_succ]
  -- the time term
  obtain ⟨P0, hP0int, hP0cyl, hP0t, -⟩ :=
    exists_test_of_cell (T := T) _ (hc1 0) (hsupp 0)
  have hT0 : (∫ x in (euclideanCylinderCell d T),
      cellLift u x * coordDeriv (fun y => φ.val y 0) 0 x) =
      -(∫ᵛ z, P0.toCylinder z ∂•τ) := by
    have h1 : (∫ x in (euclideanCylinderCell d T),
        cellLift u x * coordDeriv (fun y => φ.val y 0) 0 x) =
        ∫ x in (euclideanCylinderCell d T), (fun w => u w * P0.timeDeriv w) (cellMap x) := by
      refine setIntegral_congr_fun hmeasΩ fun z hz => ?_
      simp only [cellLift_eq, Function.comp, hP0t z hz]
    obtain ⟨-, hI, hE⟩ := htime P0 hP0int
    rw [h1, integral_cell_comp T hI.aestronglyMeasurable]
    linarith
  have hP0b : ∀ w, ‖P0.toCylinder w‖ ≤ 1 := fun w => by
    rw [hP0cyl w]
    exact (PiLp.norm_apply_le _ 0).trans (φ.bound _)
  have hVal : ‖∫ᵛ z, P0.toCylinder z ∂•τ‖ ≤ (τ.variation univ).toReal := by
    have := VectorMeasure.norm_integral_le_of_norm_le_const (μ := τ)
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := P0.toCylinder) (C := 1)
      (Eventually.of_forall hP0b)
    simpa [Measure.real] using this
  -- the spatial terms
  have hex := fun i : Fin d => exists_test_of_cell (T := T) (fun y => φ.val y i.succ)
    (hc1 i.succ) (hsupp i.succ)
  choose P hPint hPcyl hPt hPs using hex
  have hPb : ∀ i w, ‖(P i).toCylinder w‖ ≤ 1 := fun i w => by
    rw [hPcyl i w]
    exact (PiLp.norm_apply_le _ i.succ).trans (φ.bound _)
  have hgP : ∀ i, Integrable (fun z => g z i * (P i).toCylinder z) (cylinderMeasure d T) :=
    fun i => (hspace i).2.1.mul_bdd ((P i).toCylinder_memLp_top T).aestronglyMeasurable
      (Eventually.of_forall (hPb i))
  have hS : ∀ i : Fin d, (∫ x in (euclideanCylinderCell d T), cellLift u x *
      coordDeriv (fun y => φ.val y i.succ) i.succ x) =
      -(∫ z, g z i * (P i).toCylinder z ∂cylinderMeasure d T) := by
    intro i
    have h1 : (∫ x in (euclideanCylinderCell d T),
        cellLift u x * coordDeriv (fun y => φ.val y i.succ) i.succ x) =
        ∫ x in (euclideanCylinderCell d T), (fun w => u w * (P i).spaceDeriv i w) (cellMap x) := by
      refine setIntegral_congr_fun hmeasΩ fun z hz => ?_
      simp only [cellLift_eq, Function.comp, hPs i z hz i]
    have hI : AEStronglyMeasurable (fun w => u w * (P i).spaceDeriv i w)
        (cylinderMeasure d T) :=
      hu.1.mul ((P i).spaceDeriv_memLp_top T i).aestronglyMeasurable
    rw [h1, integral_cell_comp T hI]
    have := (hspace i).2.2 (P i)
    linarith
  have hsumS : (∑ i : Fin d, ∫ x in (euclideanCylinderCell d T), cellLift u x *
      coordDeriv (fun y => φ.val y i.succ) i.succ x) =
      -(∫ z, ∑ i : Fin d, g z i * (P i).toCylinder z ∂cylinderMeasure d T) := by
    rw [integral_finsetSum _ fun i _ => hgP i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hS i
  have hpt : ∀ z, |∑ i : Fin d, g z i * (P i).toCylinder z| ≤ ‖g z‖ := by
    intro z
    set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (P i).toCylinder z) with hv
    have hvn : ‖v‖ ≤ 1 := by
      have : v = WithLp.toLp 2 (fun i : Fin d =>
          (φ.val (joinPoint d (cylinderSection d z))) i.succ) := by
        ext i; simp [hv, hPcyl i z]
      rw [this]
      exact (norm_tail_le _).trans (φ.bound _)
    have hin : ∑ i : Fin d, g z i * (P i).toCylinder z = inner ℝ (g z) v := by
      simp [PiLp.inner_apply, hv, mul_comm]
    rw [hin]
    calc |inner ℝ (g z) v| ≤ ‖g z‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖g z‖ * 1 := by gcongr
      _ = ‖g z‖ := mul_one _
  have hsumI : Integrable (fun z => ∑ i : Fin d, g z i * (P i).toCylinder z)
      (cylinderMeasure d T) := integrable_finsetSum _ fun i _ => hgP i
  have hspaceBound : -(∫ z, ∑ i : Fin d, g z i * (P i).toCylinder z ∂cylinderMeasure d T) ≤
      ∫ z, ‖g z‖ ∂cylinderMeasure d T := by
    rw [← integral_neg]
    refine integral_mono hsumI.neg hg.norm fun z => ?_
    have := hpt z
    simp only [Pi.neg_apply]
    linarith [neg_abs_le (∑ i : Fin d, g z i * (P i).toCylinder z)]
  rw [hT0, hsumS]
  have := neg_le_abs (∫ᵛ z, P0.toCylinder z ∂•τ)
  rw [Real.norm_eq_abs] at hVal
  linarith

/-- **The anisotropic relation implies Euclidean `MemBV` on the open cell.** The spatial
gradient is an `L¹` function and the time derivative a finite signed measure, so the total
variation on the cell is bounded by `|τ|(Q) + ‖g‖₁`. The converse fails: BV on a single cell
does not exclude a spatial seam jump on the torus. -/
theorem anisotropic_memBV_cell {d : ℕ} {T : ℝ} (u : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hBV : HasAnisotropicBV T u g τ) :
    MemBV (euclideanCylinderCell d T) (cellLift u) ∧
      variation (euclideanCylinderCell d T) (cellLift u) ≤
        τ.variation univ + ENNReal.ofReal (∫ z, ‖g z‖ ∂cylinderMeasure d T) := by
  have : IsFiniteMeasure τ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  have hfin : τ.variation univ ≠ ⊤ := measure_ne_top _ _
  have hle : variation (euclideanCylinderCell d T) (cellLift u) ≤
      τ.variation univ + ENNReal.ofReal (∫ z, ‖g z‖ ∂cylinderMeasure d T) := by
    refine iSup_le fun φ => ?_
    have h1 := integral_mul_div_le hBV φ
    have hG : 0 ≤ ∫ z, ‖g z‖ ∂cylinderMeasure d T := integral_nonneg fun z => norm_nonneg _
    calc ENNReal.ofReal (∫ x in euclideanCylinderCell d T, cellLift u x * div φ.val x)
        ≤ ENNReal.ofReal ((τ.variation univ).toReal + ∫ z, ‖g z‖ ∂cylinderMeasure d T) :=
          ENNReal.ofReal_le_ofReal h1
      _ = τ.variation univ + ENNReal.ofReal (∫ z, ‖g z‖ ∂cylinderMeasure d T) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hG, ENNReal.ofReal_toReal hfin]
  refine ⟨⟨?_, lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hfin.lt_top, ENNReal.ofReal_lt_top⟩)⟩,
    hle⟩
  exact ((cellMap_measurePreserving d T).integrable_comp hBV.2.1.aestronglyMeasurable).mpr
    hBV.2.1

end

end AnalysisBase.BoundedVariation

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorus
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# The half-open cube, the torus and the cylinder: quotient and section

The quotient map `cubeQ : (Fin d → ℝ) → UnitAddTorus (Fin d)` and the section
`cubeSecIco : UnitAddTorus (Fin d) → (Fin d → ℝ)` into the half-open cube `[0,1)^d`, with the
time factor added for the cylinder (`cylQ`, `cylSecIco`). The section into `[0,1)^d`, rather
than the library's section into `(0,1]^d`, matches the cell on which a challenge stated on
`[0,1)^d` carries its measures: a function may be read through either section, a signed measure
may not (see `CubeTorusCylinderMeasure`).

`cubeQ` is measure preserving from `volume.restrict [0,1)^d` to the torus, `cubeSecIco` is a
measurable embedding and measure preserving the other way, and the same holds for the cylinder
`(0,T) × [0,1)^d` against `cylinderMeasure d T`. Hence functions, `Lp` membership,
integrals and almost-everywhere statements transfer in both directions, with no periodicity
assumption: a function on the torus is read on the cube by the periodic extension `F ∘ cylQ`, a
function on the cube is read on the torus by `f ∘ cylSecIco`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace AnalysisBase.Domains

noncomputable section

/-- The half-open unit cube `[0,1)^d` in supremum-norm coordinates. -/
def cubeIco (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1

theorem measurableSet_cubeIco (d : ℕ) : MeasurableSet (cubeIco d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- The quotient map from coordinate space onto the torus. -/
def cubeQ (d : ℕ) (x : Fin d → ℝ) : UnitAddTorus (Fin d) := fun i => (x i : UnitAddCircle)

/-- The section of the quotient into the half-open cube `[0,1)^d`. -/
def cubeSecIco (d : ℕ) (x : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun i => (AddCircle.equivIco (1 : ℝ) 0 (x i)).1

theorem cubeQ_eq (d : ℕ) : cubeQ d = fun x => torusQuotient d (WithLp.toLp 2 x) := rfl

theorem measurable_cubeQ (d : ℕ) : Measurable (cubeQ d) :=
  Measurable.of_eval fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)

theorem cubeSecIco_mem (d : ℕ) (x : UnitAddTorus (Fin d)) : cubeSecIco d x ∈ cubeIco d := by
  intro i _
  obtain ⟨h1, h2⟩ := (AddCircle.equivIco (1 : ℝ) 0 (x i)).2
  simp only [zero_add] at h2
  exact ⟨h1, h2⟩

theorem cubeQ_cubeSecIco (d : ℕ) (x : UnitAddTorus (Fin d)) : cubeQ d (cubeSecIco d x) = x := by
  funext i
  exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (x i)

theorem cubeSecIco_cubeQ_of_mem {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ cubeIco d) :
    cubeSecIco d (cubeQ d x) = x := by
  funext i
  have hi : x i ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hx i (mem_univ i)
  have := AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) hi
  exact congrArg Subtype.val this

theorem cubeSecIco_injective (d : ℕ) : Function.Injective (cubeSecIco d) :=
  Function.LeftInverse.injective (cubeQ_cubeSecIco d)

/-- Reading the quotient back through the section is the fractional part. -/
theorem cubeSecIco_cubeQ (d : ℕ) (x : Fin d → ℝ) :
    cubeSecIco d (cubeQ d x) = fun i => Int.fract (x i) := by
  funext i
  have hmem : cubeSecIco d (cubeQ d x) i ∈ Ico (0 : ℝ) 1 := cubeSecIco_mem d _ i (mem_univ i)
  have hq : ((cubeSecIco d (cubeQ d x) i : ℝ) : UnitAddCircle) = (x i : UnitAddCircle) :=
    congrFun (cubeQ_cubeSecIco d (cubeQ d x)) i
  have hz : ((x i - cubeSecIco d (cubeQ d x) i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hq, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  symm
  rw [Int.fract_eq_iff]
  exact ⟨hmem.1, hmem.2, n, by simpa using hn.symm⟩

theorem cubeQ_fract (d : ℕ) (x : Fin d → ℝ) : cubeQ d (fun i => Int.fract (x i)) = cubeQ d x := by
  rw [← cubeSecIco_cubeQ, cubeQ_cubeSecIco]

theorem measurableEmbedding_cubeSecIco (d : ℕ) : MeasurableEmbedding (cubeSecIco d) := by
  let e : UnitAddTorus (Fin d) ≃ᵐ {x : Fin d → ℝ // ∀ i, x i ∈ Ico (0 : ℝ) (0 + 1)} :=
    (MeasurableEquiv.piCongrRight fun _ : Fin d => AddCircle.measurableEquivIco (1 : ℝ) 0).trans
      MeasurableEquiv.subtypePiEquivPi.symm
  have hs : MeasurableSet {x : Fin d → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) (0 + 1)} := by
    simp only [zero_add]
    exact MeasurableSet.univ_pi' fun _ : Fin d => measurableSet_Ico
  have h := (MeasurableEmbedding.subtype_coe hs).comp e.measurableEmbedding
  exact h

private theorem cubeIco_restrict_eq_piCell (d : ℕ) :
    volume.restrict (cubeIco d) = volume.restrict (piCell d) := by
  apply Measure.restrict_congr_set
  simpa only [cubeIco, piCell, Set.pi, Set.mem_univ, forall_const, volume_pi] using
    (Measure.ae_eq_set_pi (I := Set.univ) (μ := fun _ : Fin d => (volume : Measure ℝ))
      (s := fun _ => Ico (0 : ℝ) 1) (t := fun _ => Ioc (0 : ℝ) 1)
      (fun _ _ => Ico_ae_eq_Ioc))

/-- The quotient from the half-open cube is measure preserving onto the torus. -/
theorem cubeQ_measurePreserving (d : ℕ) :
    MeasurePreserving (cubeQ d) (volume.restrict (cubeIco d)) (torusMeasure d) := by
  rw [cubeIco_restrict_eq_piCell]
  exact (torusQuotient_measurePreserving d).comp (toLp_cell_measurePreserving d)

/-- The section into the half-open cube is measure preserving. -/
theorem cubeSecIco_measurePreserving (d : ℕ) :
    MeasurePreserving (cubeSecIco d) (torusMeasure d) (volume.restrict (cubeIco d)) := by
  refine ⟨(measurableEmbedding_cubeSecIco d).measurable, ?_⟩
  have hq := cubeQ_measurePreserving d
  rw [← hq.map_eq, Measure.map_map (measurableEmbedding_cubeSecIco d).measurable
    (measurable_cubeQ d)]
  have : (cubeSecIco d ∘ cubeQ d) =ᵐ[volume.restrict (cubeIco d)] id := by
    refine (ae_restrict_iff' (measurableSet_cubeIco d)).mpr (Filter.Eventually.of_forall ?_)
    intro x hx
    exact cubeSecIco_cubeQ_of_mem hx
  rw [Measure.map_congr this, Measure.map_id]

/-! ### The cylinder -/

/-- The quotient from `ℝ × (Fin d → ℝ)` to the cylinder `ℝ × 𝕋ᵈ`. -/
def cylQ (d : ℕ) : ℝ × (Fin d → ℝ) → ℝ × UnitAddTorus (Fin d) := Prod.map id (cubeQ d)

/-- The section of the cylinder into `ℝ × [0,1)^d`. -/
def cylSecIco (d : ℕ) : ℝ × UnitAddTorus (Fin d) → ℝ × (Fin d → ℝ) := Prod.map id (cubeSecIco d)

theorem cylQ_apply (d : ℕ) (z : ℝ × (Fin d → ℝ)) : cylQ d z = (z.1, cubeQ d z.2) := rfl

theorem cylSecIco_apply (d : ℕ) (z : ℝ × UnitAddTorus (Fin d)) :
    cylSecIco d z = (z.1, cubeSecIco d z.2) := rfl

theorem cylQ_cylSecIco (d : ℕ) (z : ℝ × UnitAddTorus (Fin d)) : cylQ d (cylSecIco d z) = z := by
  simp [cylQ_apply, cylSecIco_apply, cubeQ_cubeSecIco]

theorem cylSecIco_cylQ_of_mem {d : ℕ} {T : ℝ} {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ Ioo 0 T ×ˢ cubeIco d) : cylSecIco d (cylQ d z) = z := by
  simp [cylQ_apply, cylSecIco_apply, cubeSecIco_cubeQ_of_mem hz.2]

theorem measurable_cylQ (d : ℕ) : Measurable (cylQ d) :=
  measurable_fst.prodMk ((measurable_cubeQ d).comp measurable_snd)

theorem measurableEmbedding_cylSecIco (d : ℕ) : MeasurableEmbedding (cylSecIco d) :=
  MeasurableEmbedding.id.prodMap (measurableEmbedding_cubeSecIco d)

theorem cylinderCubeMeasure_eq (d : ℕ) (T : ℝ) :
    (volume : Measure (ℝ × (Fin d → ℝ))).restrict (Ioo 0 T ×ˢ cubeIco d) =
      (volume.restrict (Ioo 0 T)).prod (volume.restrict (cubeIco d)) := by
  rw [Measure.prod_restrict, Measure.volume_eq_prod]

theorem cylQ_measurePreserving (d : ℕ) (T : ℝ) :
    MeasurePreserving (cylQ d)
      ((volume : Measure (ℝ × (Fin d → ℝ))).restrict (Ioo 0 T ×ˢ cubeIco d))
      (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) := by
  rw [cylinderCubeMeasure_eq]
  exact (MeasurePreserving.id _).prod (cubeQ_measurePreserving d)

theorem cylSecIco_measurePreserving (d : ℕ) (T : ℝ) :
    MeasurePreserving (cylSecIco d) (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)
      ((volume : Measure (ℝ × (Fin d → ℝ))).restrict (Ioo 0 T ×ˢ cubeIco d)) := by
  rw [cylinderCubeMeasure_eq]
  exact (MeasurePreserving.id _).prod (cubeSecIco_measurePreserving d)

/-! ### Transfers along a measure-preserving embedding -/

section Generic

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {s : X → Y}

theorem eLpNorm_comp_emb [NormedAddCommGroup E] (hs : MeasurePreserving s μ ν)
    (he : MeasurableEmbedding s) (f : Y → E) (p : ℝ≥0∞) :
    eLpNorm (f ∘ s) p μ = eLpNorm f p ν := by
  rw [← hs.map_eq]
  exact he.eLpNorm_map_measure.symm

theorem aestronglyMeasurable_comp_emb_iff [TopologicalSpace E] (hs : MeasurePreserving s μ ν)
    (he : MeasurableEmbedding s) (f : Y → E) :
    AEStronglyMeasurable (f ∘ s) μ ↔ AEStronglyMeasurable f ν := by
  rw [← hs.map_eq]
  exact he.aestronglyMeasurable_map_iff.symm

theorem memLp_comp_emb_iff [NormedAddCommGroup E] (hs : MeasurePreserving s μ ν)
    (he : MeasurableEmbedding s) (f : Y → E) (p : ℝ≥0∞) :
    MemLp (f ∘ s) p μ ↔ MemLp f p ν := by
  rw [← hs.map_eq]
  exact he.memLp_map_measure_iff.symm

theorem integrable_comp_emb_iff [NormedAddCommGroup E] (hs : MeasurePreserving s μ ν)
    (he : MeasurableEmbedding s) (f : Y → E) :
    Integrable (f ∘ s) μ ↔ Integrable f ν :=
  hs.integrable_comp_emb he

theorem integral_comp_emb [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : MeasurePreserving s μ ν)
    (he : MeasurableEmbedding s) (f : Y → E) :
    ∫ x, f (s x) ∂μ = ∫ y, f y ∂ν :=
  hs.integral_comp he f

theorem ae_comp_emb_iff (hs : MeasurePreserving s μ ν) (he : MeasurableEmbedding s)
    (P : Y → Prop) : (∀ᵐ x ∂μ, P (s x)) ↔ ∀ᵐ y ∂ν, P y := by
  rw [← hs.map_eq]
  exact (he.ae_map_iff (p := P)).symm

end Generic

/-! ### Transfers for the cube -/

section Cube

variable {d : ℕ} {E : Type*}

/-- Chal to Lean: a coordinate function read on the torus through the section. -/
theorem cubeSecIco_eLpNorm [NormedAddCommGroup E] (f : (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    eLpNorm (f ∘ cubeSecIco d) p (torusMeasure d) = eLpNorm f p (volume.restrict (cubeIco d)) :=
  eLpNorm_comp_emb (cubeSecIco_measurePreserving d) (measurableEmbedding_cubeSecIco d) f p

theorem cubeSecIco_aestronglyMeasurable_iff [TopologicalSpace E] (f : (Fin d → ℝ) → E) :
    AEStronglyMeasurable (f ∘ cubeSecIco d) (torusMeasure d) ↔
      AEStronglyMeasurable f (volume.restrict (cubeIco d)) :=
  aestronglyMeasurable_comp_emb_iff (cubeSecIco_measurePreserving d)
    (measurableEmbedding_cubeSecIco d) f

theorem cubeSecIco_memLp_iff [NormedAddCommGroup E] (f : (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    MemLp (f ∘ cubeSecIco d) p (torusMeasure d) ↔ MemLp f p (volume.restrict (cubeIco d)) :=
  memLp_comp_emb_iff (cubeSecIco_measurePreserving d) (measurableEmbedding_cubeSecIco d) f p

theorem cubeSecIco_integrable_iff [NormedAddCommGroup E] (f : (Fin d → ℝ) → E) :
    Integrable (f ∘ cubeSecIco d) (torusMeasure d) ↔ Integrable f (volume.restrict (cubeIco d)) :=
  integrable_comp_emb_iff (cubeSecIco_measurePreserving d) (measurableEmbedding_cubeSecIco d) f

theorem cubeSecIco_integral [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (Fin d → ℝ) → E) :
    ∫ x, f (cubeSecIco d x) ∂torusMeasure d = ∫ x, f x ∂volume.restrict (cubeIco d) :=
  integral_comp_emb (cubeSecIco_measurePreserving d) (measurableEmbedding_cubeSecIco d) f

theorem cubeSecIco_ae_iff (P : (Fin d → ℝ) → Prop) :
    (∀ᵐ x ∂torusMeasure d, P (cubeSecIco d x)) ↔ ∀ᵐ x ∂volume.restrict (cubeIco d), P x :=
  ae_comp_emb_iff (cubeSecIco_measurePreserving d) (measurableEmbedding_cubeSecIco d) P

/-- Lean to Chal: a torus function read on the cube by periodic extension. -/
theorem cubeQ_eLpNorm [NormedAddCommGroup E] (F : UnitAddTorus (Fin d) → E) (p : ℝ≥0∞) :
    eLpNorm (F ∘ cubeQ d) p (volume.restrict (cubeIco d)) = eLpNorm F p (torusMeasure d) := by
  have := cubeSecIco_eLpNorm (F ∘ cubeQ d) p
  rw [Function.comp_assoc] at this
  simpa [Function.comp_def, cubeQ_cubeSecIco] using this.symm

theorem cubeQ_aestronglyMeasurable_iff [TopologicalSpace E] (F : UnitAddTorus (Fin d) → E) :
    AEStronglyMeasurable (F ∘ cubeQ d) (volume.restrict (cubeIco d)) ↔
      AEStronglyMeasurable F (torusMeasure d) := by
  have := cubeSecIco_aestronglyMeasurable_iff (F ∘ cubeQ d)
  simpa [Function.comp_def, cubeQ_cubeSecIco] using this.symm

theorem cubeQ_memLp_iff [NormedAddCommGroup E] (F : UnitAddTorus (Fin d) → E) (p : ℝ≥0∞) :
    MemLp (F ∘ cubeQ d) p (volume.restrict (cubeIco d)) ↔ MemLp F p (torusMeasure d) := by
  have := cubeSecIco_memLp_iff (F ∘ cubeQ d) p
  simpa [Function.comp_def, cubeQ_cubeSecIco] using this.symm

theorem cubeQ_integrable_iff [NormedAddCommGroup E] (F : UnitAddTorus (Fin d) → E) :
    Integrable (F ∘ cubeQ d) (volume.restrict (cubeIco d)) ↔ Integrable F (torusMeasure d) := by
  have := cubeSecIco_integrable_iff (F ∘ cubeQ d)
  simpa [Function.comp_def, cubeQ_cubeSecIco] using this.symm

theorem cubeQ_integral [NormedAddCommGroup E] [NormedSpace ℝ E] (F : UnitAddTorus (Fin d) → E) :
    ∫ x, F (cubeQ d x) ∂volume.restrict (cubeIco d) = ∫ x, F x ∂torusMeasure d := by
  have := cubeSecIco_integral (F ∘ cubeQ d)
  simpa [Function.comp_def, cubeQ_cubeSecIco] using this.symm

theorem cubeQ_ae_iff (P : UnitAddTorus (Fin d) → Prop) :
    (∀ᵐ x ∂volume.restrict (cubeIco d), P (cubeQ d x)) ↔ ∀ᵐ x ∂torusMeasure d, P x := by
  have := cubeSecIco_ae_iff (fun x => P (cubeQ d x))
  simpa [cubeQ_cubeSecIco] using this.symm

end Cube

/-! ### Transfers for the cylinder -/

section Cylinder

variable {d : ℕ} {T : ℝ} {E : Type*}

open AnalysisBase.Sobolev.Cylinder

/-- The cylinder in cube coordinates: `(0,T) × [0,1)^d` with Lebesgue measure. -/
theorem cylSecIco_eLpNorm [NormedAddCommGroup E] (f : ℝ × (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    eLpNorm (f ∘ cylSecIco d) p (cylinderMeasure d T) =
      eLpNorm f p (volume.restrict (Ioo 0 T ×ˢ cubeIco d)) :=
  eLpNorm_comp_emb (cylSecIco_measurePreserving d T) (measurableEmbedding_cylSecIco d) f p

theorem cylSecIco_aestronglyMeasurable_iff [TopologicalSpace E] (f : ℝ × (Fin d → ℝ) → E) :
    AEStronglyMeasurable (f ∘ cylSecIco d) (cylinderMeasure d T) ↔
      AEStronglyMeasurable f (volume.restrict (Ioo 0 T ×ˢ cubeIco d)) :=
  aestronglyMeasurable_comp_emb_iff (cylSecIco_measurePreserving d T)
    (measurableEmbedding_cylSecIco d) f

theorem cylSecIco_memLp_iff [NormedAddCommGroup E] (f : ℝ × (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    MemLp (f ∘ cylSecIco d) p (cylinderMeasure d T) ↔
      MemLp f p (volume.restrict (Ioo 0 T ×ˢ cubeIco d)) :=
  memLp_comp_emb_iff (cylSecIco_measurePreserving d T) (measurableEmbedding_cylSecIco d) f p

theorem cylSecIco_integrable_iff [NormedAddCommGroup E] (f : ℝ × (Fin d → ℝ) → E) :
    Integrable (f ∘ cylSecIco d) (cylinderMeasure d T) ↔
      Integrable f (volume.restrict (Ioo 0 T ×ˢ cubeIco d)) :=
  integrable_comp_emb_iff (cylSecIco_measurePreserving d T) (measurableEmbedding_cylSecIco d) f

theorem cylSecIco_integral [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × (Fin d → ℝ) → E) :
    ∫ z, f (cylSecIco d z) ∂cylinderMeasure d T =
      ∫ z, f z ∂(volume.restrict (Ioo 0 T ×ˢ cubeIco d)) :=
  integral_comp_emb (cylSecIco_measurePreserving d T) (measurableEmbedding_cylSecIco d) f

theorem cylSecIco_ae_iff (P : ℝ × (Fin d → ℝ) → Prop) :
    (∀ᵐ z ∂cylinderMeasure d T, P (cylSecIco d z)) ↔
      ∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ cubeIco d)), P z :=
  ae_comp_emb_iff (cylSecIco_measurePreserving d T) (measurableEmbedding_cylSecIco d) P

theorem cylQ_eLpNorm [NormedAddCommGroup E] (F : ℝ × UnitAddTorus (Fin d) → E) (p : ℝ≥0∞) :
    eLpNorm (F ∘ cylQ d) p (volume.restrict (Ioo 0 T ×ˢ cubeIco d)) =
      eLpNorm F p (cylinderMeasure d T) := by
  have := cylSecIco_eLpNorm (T := T) (F ∘ cylQ d) p
  simpa [Function.comp_def, cylQ_cylSecIco] using this.symm

theorem cylQ_aestronglyMeasurable_iff [TopologicalSpace E] (F : ℝ × UnitAddTorus (Fin d) → E) :
    AEStronglyMeasurable (F ∘ cylQ d) (volume.restrict (Ioo 0 T ×ˢ cubeIco d)) ↔
      AEStronglyMeasurable F (cylinderMeasure d T) := by
  have := cylSecIco_aestronglyMeasurable_iff (T := T) (F ∘ cylQ d)
  simpa [Function.comp_def, cylQ_cylSecIco] using this.symm

theorem cylQ_memLp_iff [NormedAddCommGroup E] (F : ℝ × UnitAddTorus (Fin d) → E) (p : ℝ≥0∞) :
    MemLp (F ∘ cylQ d) p (volume.restrict (Ioo 0 T ×ˢ cubeIco d)) ↔
      MemLp F p (cylinderMeasure d T) := by
  have := cylSecIco_memLp_iff (T := T) (F ∘ cylQ d) p
  simpa [Function.comp_def, cylQ_cylSecIco] using this.symm

theorem cylQ_integrable_iff [NormedAddCommGroup E] (F : ℝ × UnitAddTorus (Fin d) → E) :
    Integrable (F ∘ cylQ d) (volume.restrict (Ioo 0 T ×ˢ cubeIco d)) ↔
      Integrable F (cylinderMeasure d T) := by
  have := cylSecIco_integrable_iff (T := T) (F ∘ cylQ d)
  simpa [Function.comp_def, cylQ_cylSecIco] using this.symm

theorem cylQ_integral [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × UnitAddTorus (Fin d) → E) :
    ∫ z, F (cylQ d z) ∂(volume.restrict (Ioo 0 T ×ˢ cubeIco d)) =
      ∫ z, F z ∂cylinderMeasure d T := by
  have := cylSecIco_integral (T := T) (F ∘ cylQ d)
  simpa [Function.comp_def, cylQ_cylSecIco] using this.symm

theorem cylQ_ae_iff (P : ℝ × UnitAddTorus (Fin d) → Prop) :
    (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ cubeIco d)), P (cylQ d z)) ↔
      ∀ᵐ z ∂cylinderMeasure d T, P z := by
  have := cylSecIco_ae_iff (T := T) (fun z => P (cylQ d z))
  simpa [cylQ_cylSecIco] using this.symm

/-- The shift modulo one of the challenge is the translation of the torus. -/
theorem cylQ_shift (d : ℕ) (z : ℝ × (Fin d → ℝ)) (s : ℝ) (y : Fin d → ℝ) :
    cylQ d (z.1 - s, fun i => Int.fract (z.2 i - y i)) = (z.1 - s, cubeQ d z.2 - cubeQ d y) := by
  rw [cylQ_apply]
  refine Prod.ext rfl ?_
  change cubeQ d (fun i => Int.fract (z.2 i - y i)) = _
  rw [cubeQ_fract]
  funext i
  simp [cubeQ]

end Cylinder

end

end AnalysisBase.Domains

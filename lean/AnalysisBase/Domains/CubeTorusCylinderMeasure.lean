/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinder

/-!
# Signed measures on the cube cylinder and on the torus cylinder

A signed measure `ν` on `ℝ × (Fin d → ℝ)`, carried by `(0,T) × [0,1)^d`, and a signed measure
`τ` on `ℝ × 𝕋ᵈ`, carried by `(0,T) × 𝕋ᵈ`, correspond through the pushforwards
`signedToTorus ν := ν.map cylQ` and `signedToCube τ := τ.map cylSecIco`. The cell must be the
half-open `[0,1)^d` of the cube, which is why `cylSecIco` and not the library's section into
`(0,1]^d` is used: a signed measure may charge the faces `{x_i = 0}`, which the
`(0,1]^d` section does not reach, so that a transfer through it would lose mass.

We prove: the two maps are inverse on measures carried by the cell cylinder
(`signedToCube_signedToTorus`) and `signedToTorus ∘ signedToCube = id`
(`signedToTorus_signedToCube`); the carrying conditions, in the challenge's form (`ν A = 0` for
measurable `A` disjoint from the cell cylinder) and in the library's form (`variation` of the
complement of the open cylinder is zero), correspond; and the Jordan decomposition of a
pushforward along a measurable embedding is the pushforward of the Jordan decomposition.
-/

open MeasureTheory Set

namespace AnalysisBase.Domains

noncomputable section

variable {d : ℕ}

/-- Chal from Lean: the pushforward of a signed measure on the torus cylinder to the cube
cylinder along the section into `ℝ × [0,1)^d`. -/
def signedToCube (d : ℕ) (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) :
    SignedMeasure (ℝ × (Fin d → ℝ)) :=
  τ.map (cylSecIco d)

/-- Lean from Chal: the pushforward of a signed measure on the cube cylinder along the
quotient map; no restriction to the cell is needed. -/
def signedToTorus (d : ℕ) (ν : SignedMeasure (ℝ × (Fin d → ℝ))) :
    SignedMeasure (ℝ × UnitAddTorus (Fin d)) :=
  ν.map (cylQ d)

theorem signedToCube_apply (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    {A : Set (ℝ × (Fin d → ℝ))} (hA : MeasurableSet A) :
    signedToCube d τ A = τ (cylSecIco d ⁻¹' A) :=
  VectorMeasure.map_apply _ (measurableEmbedding_cylSecIco d).measurable hA

theorem signedToTorus_apply (ν : SignedMeasure (ℝ × (Fin d → ℝ)))
    {A : Set (ℝ × UnitAddTorus (Fin d))} (hA : MeasurableSet A) :
    signedToTorus d ν A = ν (cylQ d ⁻¹' A) :=
  VectorMeasure.map_apply _ (measurable_cylQ d) hA

/-- Lean to Chal and back is the identity, for every signed measure. -/
theorem signedToTorus_signedToCube (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) :
    signedToTorus d (signedToCube d τ) = τ := by
  ext A hA
  rw [signedToTorus_apply _ hA, signedToCube_apply _ ((measurable_cylQ d) hA), ← preimage_comp]
  have : cylQ d ∘ cylSecIco d = id := funext (cylQ_cylSecIco d)
  rw [this, preimage_id]

/-- A signed measure on the cube cylinder is carried by the cell cylinder `(0,T) × [0,1)^d`:
the challenge's `timeDeriv_carried`. -/
def CarriedByCell (T : ℝ) (ν : SignedMeasure (ℝ × (Fin d → ℝ))) : Prop :=
  ∀ A : Set (ℝ × (Fin d → ℝ)), MeasurableSet A → Disjoint A (Ioo 0 T ×ˢ cubeIco d) → ν A = 0

theorem measurableSet_openCylinder_compl (d : ℕ) (T : ℝ) :
    MeasurableSet (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ :=
  (measurableSet_Ioo.prod MeasurableSet.univ).compl

/-- A measure carried by the open cylinder on the torus gives a measure carried by the cell. -/
theorem carriedByCell_signedToCube {T : ℝ} {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0) :
    CarriedByCell T (signedToCube d τ) := by
  intro A hA hdisj
  rw [signedToCube_apply _ hA]
  refine ((VectorMeasure.variation_apply_eq_zero (measurableSet_openCylinder_compl d T)).1 hτ)
    _ ?_ ((measurableEmbedding_cylSecIco d).measurable hA)
  intro z hz hzmem
  refine Set.disjoint_left.1 hdisj hz ?_
  refine ⟨?_, ?_⟩
  · exact hzmem.1
  · rw [cylSecIco_apply]
    exact fun i _ => cubeSecIco_mem d z.2 i (mem_univ i)

/-- Conversely, a measure carried by the cell cylinder gives one carried by the open
cylinder on the torus. -/
theorem variation_signedToTorus_eq_zero {T : ℝ} {ν : SignedMeasure (ℝ × (Fin d → ℝ))}
    (hν : CarriedByCell T ν) :
    (signedToTorus d ν).variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0 := by
  refine (VectorMeasure.variation_apply_eq_zero (measurableSet_openCylinder_compl d T)).2 ?_
  intro t hts ht
  rw [signedToTorus_apply _ ht]
  refine hν _ ((measurable_cylQ d) ht) ?_
  rw [Set.disjoint_left]
  intro z hz hzC
  have := hts hz
  simp only [mem_compl_iff, mem_prod, mem_univ, and_true] at this
  have h1 : (cylQ d z).1 ∈ Ioo 0 T := hzC.1
  exact this h1 |>.elim

/-- A signed measure carried by a measurable set equals its restriction to that set. -/
theorem apply_eq_apply_inter {T : ℝ} {ν : SignedMeasure (ℝ × (Fin d → ℝ))}
    (hν : CarriedByCell T ν) {A : Set (ℝ × (Fin d → ℝ))} (hA : MeasurableSet A) :
    ν A = ν (A ∩ (Ioo 0 T ×ˢ cubeIco d)) := by
  have hC : MeasurableSet (Ioo 0 T ×ˢ cubeIco d) :=
    measurableSet_Ioo.prod (measurableSet_cubeIco d)
  have h0 : ν (A \ (Ioo 0 T ×ˢ cubeIco d)) = 0 :=
    hν _ (hA.diff hC) (Set.disjoint_left.2 fun z hz hzC => hz.2 hzC)
  have hd : Disjoint (A ∩ (Ioo 0 T ×ˢ cubeIco d)) (A \ (Ioo 0 T ×ˢ cubeIco d)) :=
    Set.disjoint_left.2 fun z hz hz' => hz'.2 hz.2
  conv_lhs => rw [← Set.inter_union_sdiff A (Ioo 0 T ×ˢ cubeIco d)]
  rw [VectorMeasure.of_union hd (hA.inter hC) (hA.diff hC), h0, add_zero]

/-- Chal to Lean and back is the identity for measures carried by the cell cylinder. -/
theorem signedToCube_signedToTorus {T : ℝ} {ν : SignedMeasure (ℝ × (Fin d → ℝ))}
    (hν : CarriedByCell T ν) : signedToCube d (signedToTorus d ν) = ν := by
  ext A hA
  have hB : MeasurableSet (cylQ d ⁻¹' (cylSecIco d ⁻¹' A)) :=
    (measurable_cylQ d) ((measurableEmbedding_cylSecIco d).measurable hA)
  rw [signedToCube_apply _ hA, signedToTorus_apply _ ((measurableEmbedding_cylSecIco d).measurable
    hA), apply_eq_apply_inter hν hB, apply_eq_apply_inter hν hA]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := cylSecIco_cylQ_of_mem h2
    rwa [this] at h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := cylSecIco_cylQ_of_mem h2
    rwa [this]

/-! ### Jordan decomposition of a pushforward along a measurable embedding -/

section Jordan

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The Jordan decomposition of the pushforward of a signed measure along a measurable
embedding is the pushforward of its Jordan decomposition. -/
theorem toJordanDecomposition_map (ν : SignedMeasure X) {φ : X → Y} (hφ : MeasurableEmbedding φ) :
    (SignedMeasure.toJordanDecomposition (ν.map φ)).posPart =
        ν.toJordanDecomposition.posPart.map φ ∧
      (SignedMeasure.toJordanDecomposition (ν.map φ)).negPart =
        ν.toJordanDecomposition.negPart.map φ := by
  let j := ν.toJordanDecomposition
  let j' : JordanDecomposition Y :=
    ⟨j.posPart.map φ, j.negPart.map φ, hφ.mutuallySingular_map j.mutuallySingular⟩
  have h : j'.toSignedMeasure = ν.map φ := by
    ext A hA
    rw [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hA,
      VectorMeasure.map_apply _ hφ.measurable hA,
      SignedMeasure.apply_eq_posPart_real_sub_negPart_real ν (hφ.measurable hA)]
    simp only [measureReal_def, j', j, Measure.map_apply hφ.measurable hA]
  have hj : SignedMeasure.toJordanDecomposition (ν.map φ) = j' := by
    rw [← h]
    exact JordanDecomposition.toJordanDecomposition_toSignedMeasure j'
  rw [hj]
  exact ⟨rfl, rfl⟩

end Jordan

/-! ### The Jordan integral against the vector-measure integral -/

section Integral

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- For a finite signed measure, the vector-measure integral of an integrable real function is
`∫ f dν⁺ - ∫ f dν⁻`. -/
theorem integral_signed_eq_jordan (τ : SignedMeasure X) {f : X → ℝ} (hf : τ.Integrable f) :
    ∫ᵛ x, f x ∂•τ = (∫ x, f x ∂τ.toJordanDecomposition.posPart) -
      ∫ x, f x ∂τ.toJordanDecomposition.negPart := by
  set j := τ.toJordanDecomposition with hj
  have hτ : τ = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure :=
    (SignedMeasure.toSignedMeasure_toJordanDecomposition τ).symm
  have hvar : τ.variation = j.posPart + j.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    rfl
  have hf' : Integrable f (j.posPart + j.negPart) := by
    have : Integrable f τ.variation := hf
    rwa [hvar] at this
  have hp : (j.posPart.toSignedMeasure).Integrable f := by
    change Integrable f (j.posPart.toSignedMeasure).variation
    rw [Measure.variation_toSignedMeasure]
    exact hf'.left_of_add_measure
  have hn : (j.negPart.toSignedMeasure).Integrable f := by
    change Integrable f (j.negPart.toSignedMeasure).variation
    rw [Measure.variation_toSignedMeasure]
    exact hf'.right_of_add_measure
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip := by
    ext x y
    simp [mul_comm]
  conv_lhs => rw [hτ]
  rw [VectorMeasure.integral_sub_vectorMeasure hp hn, hflip]
  simp only [VectorMeasure.integral_toSignedMeasure]

/-- The Jordan integral is unchanged by a measurable embedding: this is the pushforward
`∫ f d(ν.map φ)⁺ - ∫ f d(ν.map φ)⁻ = ∫ f ∘ φ dν⁺ - ∫ f ∘ φ dν⁻`, without any integrability. -/
theorem jordan_integral_map (ν : SignedMeasure X) {φ : X → Y} (hφ : MeasurableEmbedding φ)
    (f : Y → ℝ) :
    (∫ y, f y ∂(SignedMeasure.toJordanDecomposition (ν.map φ)).posPart) -
        ∫ y, f y ∂(SignedMeasure.toJordanDecomposition (ν.map φ)).negPart =
      (∫ x, f (φ x) ∂ν.toJordanDecomposition.posPart) -
        ∫ x, f (φ x) ∂ν.toJordanDecomposition.negPart := by
  obtain ⟨h1, h2⟩ := toJordanDecomposition_map ν hφ
  rw [h1, h2, hφ.integral_map, hφ.integral_map]

end Integral

end

end AnalysisBase.Domains

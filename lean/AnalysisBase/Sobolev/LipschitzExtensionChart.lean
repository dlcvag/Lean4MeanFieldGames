/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Interface.Sobolev.WholeSpace
import AnalysisBase.Sobolev.LipschitzExtensionAux
import AnalysisBase.Sobolev.LipschitzExtensionOps

/-!
# The local extension operator through one graph chart

Let `c` be a Lipschitz chart fitting `Ω` at `x`.  For a smooth compactly supported cut-off `ψ`
supported in the chart ball, and a smooth compactly supported `η` supported in the chart ball with
`η = 1` on the support of `ψ`, we build a bounded linear operator
`T : W^{1,p}(Ω) → W^{1,p}(ℝ^(n+1))` with `T u = ψ u` on `Ω` and `T u = 0` almost everywhere
outside the support of `η` (Evans, *Partial Differential Equations*, §5.4, Theorem 1, the local
step).

`T` is the composition of: restriction to `Ω ∩ B`, transport to the model space by the rigid
motion of the chart, localization with `ψ`, the reflection extension above the graph, transport
back, and multiplication by `η`.

## Main results

* `exists_localExtension`.
-/

open MeasureTheory TopologicalSpace Filter Module Metric Set
open scoped ContDiff ENNReal NNReal Topology Gradient
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

set_option maxHeartbeats 1000000 in
-- the statement and proof involve large instance unification problems
/-- The local extension operator through one graph chart, for an abstract normal-coordinate
space `E`. -/
theorem exists_localExtension_aux {A E : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens A) (m : A ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (g : E → ℝ) {K : ℝ≥0} (hg : LipschitzWith K g)
    {x : A} {r : ℝ}
    (hc : m '' ((Ω : Set A) ∩ ball x r) = graphRegion g ∩ m '' ball x r)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ η : A → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ ball x r)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ ball x r)
    (hη1 : ∀ y ∈ tsupport ψ, η y = 1) :
    ∃ T : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens A) p, ∀ u,
      (∀ᵐ y ∂(volume.restrict (Ω : Set A)),
        TauCeti.W1p.value (T u) y = ψ y * TauCeti.W1p.value u y) ∧
      ∀ᵐ y ∂(volume : Measure A), y ∉ tsupport η → TauCeti.W1p.value (T u) y = 0 := by
  classical
  have hSo : IsOpen ((Ω : Set (A)) ∩ ball x r) :=
    Ω.isOpen.inter isOpen_ball
  have hmS : IsOpen (m '' ((Ω : Set (A)) ∩ ball x r)) := by
    have := m.toHomeomorph.isOpenMap _ hSo
    simpa only [AffineIsometryEquiv.coe_toHomeomorph] using this
  obtain ⟨Ub, hUb⟩ : ∃ Ub : Opens (A),
      (Ub : Set (A)) = (Ω : Set (A)) ∩ ball x r :=
    ⟨⟨_, hSo⟩, rfl⟩
  obtain ⟨UC, hUC⟩ : ∃ UC : Opens (WithLp 2 (ℝ × E)),
      (UC : Set (WithLp 2 (ℝ × E))) = m '' ((Ω : Set (A)) ∩ ball x r) :=
    ⟨⟨_, hmS⟩, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : C(E, ℝ), (φ : E → ℝ) = g :=
    ⟨⟨g, hg.continuous⟩, rfl⟩
  have hφL : LipschitzWith K φ := by
    rw [hφ]
    exact hg
  have hUCle : UC ≤ normalEpigraph φ := by
    intro z hz
    have hz1 : z ∈ (UC : Set (WithLp 2 (ℝ × E))) := hz
    rw [hUC, hc] at hz1
    refine (mem_normalEpigraph φ z).2 ?_
    rw [hφ]
    exact hz1.1
  have hUble : Ub ≤ Ω := by
    intro y hy
    have hy1 : y ∈ (Ub : Set (A)) := hy
    rw [hUb] at hy1
    exact hy1.1
  have hUCpre : (UC : Set (WithLp 2 (ℝ × E))) = m.symm ⁻¹' (Ub : Set (A)) := by
    rw [hUC, hUb]
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hz
      exact ⟨m.symm z, hz, m.apply_symm_apply z⟩
  have hmaps1 : MapsTo m.symm (UC : Set (WithLp 2 (ℝ × E))) (Ub : Set (A)) := by
    rw [hUCpre]
    exact mapsTo_preimage _ _
  have hmaps2 : MapsTo m (Ub : Set (A)) (UC : Set (WithLp 2 (ℝ × E))) := by
    intro y hy
    rw [hUb] at hy
    rw [hUC]
    exact ⟨y, hy, rfl⟩
  -- the cut-off in the model space
  have hψ' : ContDiff ℝ ∞ (fun z => ψ (m.symm z)) :=
    hψ.comp (contDiff_affineIsometryEquiv m.symm)
  have hψ'c : HasCompactSupport (fun z => ψ (m.symm z)) :=
    hψc.comp_homeomorph m.symm.toHomeomorph
  have hts : (normalEpigraph φ : Set (WithLp 2 (ℝ × E))) ∩
      tsupport (fun z => ψ (m.symm z)) ⊆ UC := by
    rintro z ⟨hz1, hz2⟩
    have h1 : tsupport (fun z => ψ (m.symm z)) ⊆ m.symm ⁻¹' tsupport ψ := by
      refine closure_minimal ?_ (isClosed_tsupport ψ |>.preimage m.symm.continuous)
      intro w hw
      exact subset_tsupport ψ (show m.symm w ∈ Function.support ψ from hw)
    have h2 : m.symm z ∈ ball x r := hψs (h1 hz2)
    have h3 : g z.snd < z.fst := by
      have := (mem_normalEpigraph φ z).1 hz1
      rw [hφ] at this
      exact this
    change z ∈ (UC : Set (WithLp 2 (ℝ × E)))
    rw [hUC, hc]
    exact ⟨h3, ⟨m.symm z, h2, m.apply_symm_apply z⟩⟩
  -- the operators, with their effect on values
  obtain ⟨R1, hR1⟩ : ∃ R1 : W1p volume Ω p →L[ℝ] W1p volume Ub p, ∀ u : W1p volume Ω p,
      ∀ᵐ y ∂(volume.restrict (Ub : Set (A))),
        TauCeti.W1p.value (R1 u) y = TauCeti.W1p.value u y :=
    ⟨w1p_restrictL hUble, fun u => w1p_value_restrictL_ae hUble u⟩
  obtain ⟨C2, hC2⟩ := exists_compAffineL (p := p) m.symm hUCpre
  obtain ⟨C3, hC3⟩ := exists_localizeL (p := p) hUCle hψ' hψ'c hts
  obtain ⟨C4, hC4⟩ := exists_epigraphExtensionL (p := p) hφL
  obtain ⟨C5, hC5⟩ := exists_compAffineL (p := p) (U := (⊤ : Opens (A)))
    (V := (⊤ : Opens (WithLp 2 (ℝ × E)))) m (by simp)
  obtain ⟨C6, hC6⟩ := exists_smulL (p := p) (Ω := (⊤ : Opens (A))) hη hηc
  refine ⟨C6.comp (C5.comp (C4.comp (C3.comp (C2.comp R1)))), fun u => ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  have F6 := hC6 (C5 (C4 (C3 (C2 (R1 u)))))
  have F5 := hC5 (C4 (C3 (C2 (R1 u))))
  -- values of the chain on `UC`
  have G1 : ∀ᵐ z ∂(volume.restrict (UC : Set (WithLp 2 (ℝ × E)))),
      TauCeti.W1p.value (C4 (C3 (C2 (R1 u)))) z =
        ψ (m.symm z) • TauCeti.W1p.value (C2 (R1 u)) z := by
    have h4 := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hUCle) (hC4 (C3 (C2 (R1 u))))
    have h3 := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hUCle) (hC3 (C2 (R1 u)))
    filter_upwards [h4, h3, ae_restrict_mem UC.isOpen.measurableSet] with z e4 e3 hz
    exact (e4.trans e3).trans (Set.indicator_of_mem hz _)
  have G2 : ∀ᵐ z ∂(volume.restrict (UC : Set (WithLp 2 (ℝ × E)))),
      TauCeti.W1p.value (C4 (C3 (C2 (R1 u)))) z =
        ψ (m.symm z) • TauCeti.W1p.value u (m.symm z) := by
    have h1 : ∀ᵐ z ∂(volume.restrict (UC : Set (WithLp 2 (ℝ × E)))),
        TauCeti.W1p.value (R1 u) (m.symm z) = TauCeti.W1p.value u (m.symm z) :=
      (measurePreserving_affineIsometryEquiv m.symm).quasiMeasurePreserving.restrict hmaps1
        |>.ae (p := fun y => TauCeti.W1p.value (R1 u) y = TauCeti.W1p.value u y) (hR1 u)
    filter_upwards [G1, hC2 (R1 u), h1] with z e1 e2 e3
    exact e1.trans (congrArg (fun t => ψ (m.symm z) • t) (e2.trans e3))
  have G3 : ∀ᵐ y ∂(volume.restrict (Ub : Set (A))),
      TauCeti.W1p.value (C4 (C3 (C2 (R1 u)))) (m y) =
        ψ y • TauCeti.W1p.value u y := by
    have h : ∀ᵐ y ∂(volume.restrict (Ub : Set (A))),
        TauCeti.W1p.value (C4 (C3 (C2 (R1 u)))) (m y) =
          ψ (m.symm (m y)) • TauCeti.W1p.value u (m.symm (m y)) :=
      (measurePreserving_affineIsometryEquiv m).quasiMeasurePreserving.restrict hmaps2
        |>.ae (p := fun z => TauCeti.W1p.value (C4 (C3 (C2 (R1 u)))) z =
          ψ (m.symm z) • TauCeti.W1p.value u (m.symm z)) G2
    filter_upwards [h] with y e
    rw [m.symm_apply_apply] at e
    exact e
  have hsubUb : (Ub : Set (A)) ⊆ ((⊤ : Opens (A)) : Set _) :=
    fun y _ => Set.mem_univ y
  have G4 : ∀ᵐ y ∂(volume.restrict (Ub : Set (A))),
      TauCeti.W1p.value (C6 (C5 (C4 (C3 (C2 (R1 u)))))) y = ψ y * TauCeti.W1p.value u y := by
    have hΩ6 := ae_restrict_of_ae_restrict_of_subset hsubUb F6
    have hΩ5 := ae_restrict_of_ae_restrict_of_subset hsubUb F5
    filter_upwards [hΩ6, hΩ5, G3] with y e6 e5 e3
    have hηψ : η y * ψ y = ψ y := by
      by_cases hy : y ∈ tsupport ψ
      · rw [hη1 y hy, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    calc TauCeti.W1p.value (C6 (C5 (C4 (C3 (C2 (R1 u)))))) y
        = η y • TauCeti.W1p.value (C5 (C4 (C3 (C2 (R1 u))))) y := e6
      _ = η y • TauCeti.W1p.value (C4 (C3 (C2 (R1 u)))) (m y) :=
        congrArg (fun t => η y • t) e5
      _ = η y • (ψ y • TauCeti.W1p.value u y) := congrArg (fun t => η y • t) e3
      _ = (η y * ψ y) * TauCeti.W1p.value u y := by rw [smul_eq_mul, smul_eq_mul, mul_assoc]
      _ = ψ y * TauCeti.W1p.value u y := by rw [hηψ]
  have hsubD : (Ω : Set (A)) \ (Ub : Set (A)) ⊆
      ((⊤ : Opens (A)) : Set _) := fun y _ => Set.mem_univ y
  have G5 : ∀ᵐ y ∂(volume.restrict ((Ω : Set (A)) \ Ub)),
      TauCeti.W1p.value (C6 (C5 (C4 (C3 (C2 (R1 u)))))) y = ψ y * TauCeti.W1p.value u y := by
    have hΩ6 := ae_restrict_of_ae_restrict_of_subset hsubD F6
    filter_upwards [hΩ6, ae_restrict_mem (Ω.isOpen.measurableSet.diff Ub.isOpen.measurableSet)]
      with y e6 hy
    have hyb : y ∉ ball x r := by
      intro h
      apply hy.2
      rw [hUb]
      exact ⟨hy.1, h⟩
    have h1 : η y = 0 := image_eq_zero_of_notMem_tsupport fun h => hyb (hηs h)
    have h2 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hyb (hψs h)
    exact e6.trans (by simp [h1, h2])
  refine ⟨?_, ?_⟩
  · have hcov : (Ω : Set (A)) ⊆
        (Ub : Set (A)) ∪ ((Ω : Set (A)) \ Ub) := by
      intro y hy
      by_cases hyb : y ∈ (Ub : Set (A))
      · exact Or.inl hyb
      · exact Or.inr ⟨hy, hyb⟩
    exact ae_restrict_of_ae_restrict_of_subset hcov ((ae_restrict_union_iff _ _ _).2 ⟨G4, G5⟩)
  · filter_upwards [ae_of_ae_restrict_top F6] with y e hy
    exact e.trans (by simp [image_eq_zero_of_notMem_tsupport hy])

/-- The local extension operator through one graph chart. -/
theorem exists_localExtension {n : ℕ} (Ω : Opens (Ambient (n + 1))) (c : LipschitzChart n)
    {x : Ambient (n + 1)} (hc : c.Fits (Ω : Set (Ambient (n + 1))) x)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ η : Ambient (n + 1) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ ball x c.radius)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ ball x c.radius)
    (hη1 : ∀ y ∈ tsupport ψ, η y = 1) :
    ∃ T : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (Ambient (n + 1))) p, ∀ u,
      (∀ᵐ y ∂(volume.restrict (Ω : Set (Ambient (n + 1)))),
        TauCeti.W1p.value (T u) y = ψ y * TauCeti.W1p.value u y) ∧
      ∀ᵐ y ∂(volume : Measure (Ambient (n + 1))), y ∉ tsupport η →
        TauCeti.W1p.value (T u) y = 0 :=
  exists_localExtension_aux Ω c.motion c.graph c.lipschitz hc hψ hψc hψs hη hηc hηs hη1

end AnalysisBase.Sobolev

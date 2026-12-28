/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.BoundedVariation.DeformationCompactAssembly
import AnalysisBase.BoundedVariation.DeformationBoundaryStripMain

/-! # Compactness of the embedding of bounded deformation into `L¹`

A cutoff `χ` equal to `1` away from a thin strip along `∂Ω` makes `χ uₖ` a bounded sequence of
fields of bounded deformation on `ℝ^{n+1}` with support in a fixed ball
(`deformationVariation_cutoff_le`). The translation estimate from the fundamental solution of the
Laplacian (`bd_translation_uniform`) and the Kolmogorov–Riesz theorem
(`kolmogorov_riesz_tight`) make the components of these fields totally bounded in `L¹`. The strip
carries a mass `≤ ε ‖uₖ‖_{BD}` uniformly, by averaging directional shifts over the shift length
(`bd_boundary_strip`). Hence the sequence is totally bounded in `L¹(Ω)`, a subsequence converges,
and the limit has bounded deformation by lower semicontinuity of the total deformation
(`deformationVariation_lowerSemicontinuous`).

* `AnalysisBase.BoundedVariation.bd_compact_embedding`: the compact embedding (Temam and Strang,
  *Functions of bounded deformation*, 1980), in every dimension `n + 1`. It lives apart from
  `DeformationLipschitz`, the solution module of the challenge, because the Poincaré–Korn
  inequality, which is proved there, uses it.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

variable {n : ℕ}

/-- The part of a field lost by a cutoff equal to `1` away from the boundary strip is small. -/
theorem cutoff_error_le {Ω : Set (E (n + 1))} {χ : E (n + 1) → ℝ} (hχ : IsCutoff Ω χ) {η : ℝ}
    (hχ1 : ∀ x ∈ Ω, η ≤ Metric.infDist x (frontier Ω) → χ x = 1) {u : E (n + 1) → E (n + 1)}
    (hΩ : MeasurableSet Ω) (hu : Integrable u (volume.restrict Ω)) :
    eLpNorm (u - fun x : E (n + 1) => (χ x • u x : E (n + 1))) 1 (volume.restrict Ω) ≤
      ENNReal.ofReal (∫ x in Ω ∩ {x | Metric.infDist x (frontier Ω) < η}, ‖u x‖) := by
  have hS : MeasurableSet {x : E (n + 1) | Metric.infDist x (frontier Ω) < η} :=
    (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hFi : Integrable (fun x : E (n + 1) => (χ x • u x : E (n + 1))) (volume.restrict Ω) :=
    (integrable_cutoff_smul hχ hu).restrict
  have hdi : Integrable (u - fun x : E (n + 1) => (χ x • u x : E (n + 1)))
      (volume.restrict Ω) := hu.sub hFi
  rw [eLpNorm_one_eq_lintegral_enorm hdi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hdi]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← setIntegral_indicator hS]
  refine setIntegral_mono_on hdi.norm (hu.norm.indicator hS) hΩ fun x hx => ?_
  by_cases hxS : x ∈ {x : E (n + 1) | Metric.infDist x (frontier Ω) < η}
  · rw [indicator_of_mem hxS]
    have : ‖(u - fun x : E (n + 1) => (χ x • u x : E (n + 1))) x‖ = (1 - χ x) * ‖u x‖ := by
      have h : (u - fun x : E (n + 1) => (χ x • u x : E (n + 1))) x = (1 - χ x) • u x := by
        simp [sub_smul]
      rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hχ.le_one x))]
    rw [this]
    nlinarith [hχ.nonneg x, norm_nonneg (u x)]
  · have h1 := hχ1 x hx (not_lt.1 hxS)
    rw [indicator_of_notMem hxS]
    simp [h1]

/-- **Compact embedding `BD(Ω) ↪ L¹(Ω)`.** A sequence bounded in BD on a bounded Lipschitz
domain has a subsequence converging in `L¹(Ω)` to a field of bounded deformation. -/
theorem bd_compact_embedding {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω)
    {u : ℕ → E (n + 1) → E (n + 1)} (hu : ∀ k, MemBD Ω (u k)) {C : ℝ≥0∞} (hC : C < ⊤)
    (hbd : ∀ k, bdNorm Ω (u k) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E (n + 1) → E (n + 1), MemBD Ω v ∧
      Tendsto (fun k => eLpNorm (u (φ k) - v) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
  have hw : ∀ k, MemLp (u k) 1 (volume.restrict Ω) := fun k =>
    memLp_one_iff_integrable.2 (hu k).1
  have hVC : ∀ k, deformationVariation Ω (u k) ≤ C := fun k =>
    le_trans (by unfold bdNorm; exact le_add_self) (hbd k)
  have hLC : ∀ k, ∫ x in Ω, ‖u k x‖ ≤ C.toReal := fun k => by
    have := toReal_bdNorm (hu k)
    have h2 := ENNReal.toReal_mono hC.ne (hbd k)
    have h3 : 0 ≤ (deformationVariation Ω (u k)).toReal := ENNReal.toReal_nonneg
    linarith
  have hTB : TotallyBounded (range fun k => (hw k).toLp (u k)) := by
    refine totallyBounded_range_of_nets hw fun ε hε => ?_
    have hC1 : 0 < C.toReal + 1 := by positivity
    obtain ⟨η, hη, hstrip⟩ := bd_boundary_strip hΩ hb hL
      (show 0 < ε / (4 * (C.toReal + 1)) by positivity)
    set K : Set (E (n + 1)) := closure Ω ∩ {x | η ≤ Metric.infDist x (frontier Ω)} with hKdef
    have hKc : IsCompact K :=
      Metric.isCompact_of_isClosed_isBounded
        (isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _)))
        (hb.closure.subset inter_subset_left)
    have hKΩ : K ⊆ Ω := by
      rintro x ⟨hx1, hx2⟩
      by_contra hx
      have : x ∈ frontier Ω := ⟨hx1, by rwa [hΩ.interior_eq]⟩
      have hx2' : η ≤ Metric.infDist x (frontier Ω) := hx2
      rw [Metric.infDist_zero_of_mem this] at hx2'
      linarith
    obtain ⟨χ, hχ, hχ1⟩ := exists_cutoff_one_on hΩ hKc hKΩ
    obtain ⟨T, hT, hTm, hk⟩ := vector_nets_of_component_nets
      (μ := volume.restrict Ω) (F := fun k x => χ x • u k x) Measure.restrict_le_self
      (fun k => integrable_cutoff_smul hχ (hu k).1)
      (fun ε' hε' => cut_components_nets hb hχ (fun k => (hu k).1) ENNReal.toReal_nonneg hLC hC
        hVC hε') (ε := ε / 2) (by positivity)
    refine ⟨T, hT, hTm, fun k => ?_⟩
    obtain ⟨g, hg, hlt⟩ := hk k
    refine ⟨g, hg, ?_⟩
    let Fk : E (n + 1) → E (n + 1) := fun x => χ x • u k x
    have herr : eLpNorm (u k - Fk) 1 (volume.restrict Ω) < ENNReal.ofReal (ε / 2) := by
      refine lt_of_le_of_lt (cutoff_error_le hχ (fun x hx hxη => hχ1 x
        ⟨subset_closure hx, hxη⟩) hΩ.measurableSet (hu k).1) ?_
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      have h1 := hstrip (u k) (hu k)
      have h2 : (bdNorm Ω (u k)).toReal ≤ C.toReal := ENNReal.toReal_mono hC.ne (hbd k)
      have h3 : ε / (4 * (C.toReal + 1)) * C.toReal ≤ ε / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [ENNReal.toReal_nonneg (a := C)]
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε / (4 * (C.toReal + 1)))
      linarith
    have hsplit : u k - g = (u k - Fk) + (Fk - g) := by
      ext x; simp
    have hm1 : AEStronglyMeasurable (u k - Fk) (volume.restrict Ω) :=
      ((hw k).aestronglyMeasurable).sub
        (integrable_cutoff_smul hχ (hu k).1).restrict.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (Fk - g) (volume.restrict Ω) :=
      (integrable_cutoff_smul hχ (hu k).1).restrict.aestronglyMeasurable.sub
        (hTm g hg).aestronglyMeasurable
    calc eLpNorm (u k - g) 1 (volume.restrict Ω)
        ≤ eLpNorm (u k - Fk) 1 (volume.restrict Ω) + eLpNorm (Fk - g) 1 (volume.restrict Ω) := by
          rw [hsplit]; exact eLpNorm_add_le le_rfl
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add herr hlt
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hcpt : IsCompact (closure (range fun k => (hw k).toLp (u k))) :=
    hTB.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun k => (hw k).toLp (u k))
    fun k => subset_closure ⟨k, rfl⟩
  have hv : Integrable (⇑a) (volume.restrict Ω) := memLp_one_iff_integrable.1 (Lp.memLp a)
  have hconv : Tendsto (fun k => eLpNorm (u (φ k) - ⇑a) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
    have hd : Tendsto (fun k => dist ((hw (φ k)).toLp (u (φ k))) a) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 hlim
    have hfin : ∀ k, eLpNorm (u (φ k) - ⇑a) 1 (volume.restrict Ω) ≠ ⊤ := fun k =>
      ((hw (φ k)).sub (Lp.memLp a)).eLpNorm_ne_top
    refine (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).1 ?_
    rw [ENNReal.toReal_zero]
    refine hd.congr fun k => ?_
    rw [Lp.dist_def, eLpNorm_congr_ae
      ((MemLp.coeFn_toLp (hw (φ k))).sub (Filter.EventuallyEq.refl _ (⇑a)))]
  refine ⟨φ, hφ, ⇑a, ⟨hv, ?_⟩, hconv⟩
  have hlsc := deformationVariation_lowerSemicontinuous hΩ (u := fun k => u (φ k))
    (fun k => (hu (φ k)).1) hv hconv
  refine lt_of_le_of_lt (hlsc.trans ?_) hC
  calc liminf (fun k => deformationVariation Ω (u (φ k))) atTop
      ≤ liminf (fun _ => C) atTop := liminf_le_liminf (Eventually.of_forall fun k => hVC (φ k))
    _ = C := liminf_const _

end AnalysisBase.BoundedVariation

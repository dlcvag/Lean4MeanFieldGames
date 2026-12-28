/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationOpenSubset
import AnalysisBase.BoundedVariation.DeformationTraceBdTrace
import AnalysisBase.BoundedVariation.DeformationTraceCutoffPairing
import AnalysisBase.BoundedVariation.DeformationTracePairing
import AnalysisBase.BoundedVariation.DeformationTraceCover

/-! # The bound for the trace, localized to a boundary strip

Temam and Strang, *Functions of bounded deformation* (1980), the bound (1.15), in the localized
form used for continuity of the trace for strict convergence (Anzellotti and Giaquinta, 1980).
If a cutoff `ζ` equals `1` near `∂Ω`, then `ζ u` has the same trace as `u`, so the bound for
the trace applies to `ζ u`, and `|ε(ζ u)|(Ω)` is controlled by `|ε(u)|` on the support of `ζ`
and an `L¹` error (`deformationVariation_cutoff_local_le`).

* `bdTrace_cutoff_ae_eq`: a cutoff equal to `1` near `∂Ω` does not change the trace.
* `exists_boundary_cutoff`: such a cutoff, supported in the `δ`-neighbourhood of `∂Ω`.
* `exists_bdTrace_localized_bound`: `‖γ w‖_{L¹(∂Ω)} ≤ C (K_δ ‖w‖_{L¹(Ω)} + |ε(w)|(Ω_δ))`, where
  `Ω_δ` is the part of `Ω` within `δ` of `∂Ω`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {n : ℕ} {Ω : Set (E (n + 1))}

/-- **A cutoff equal to `1` near the boundary does not change the trace.** -/
theorem bdTrace_cutoff_ae_eq (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {ζ : E (n + 1) → ℝ} (hζs : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) {N : Set (E (n + 1))} (hN : IsOpen N) (hfr : frontier Ω ⊆ N)
    (hζ1 : ∀ x ∈ N, ζ x = 1) {w : E (n + 1) → E (n + 1)} (hw : MemBD Ω w) :
    bdTrace Ω (fun x => ζ x • w x) =ᵐ[Sobolev.boundaryMeasure Ω] bdTrace Ω w := by
  obtain ⟨ε, hε⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hw
  have hε' := hε.cutoff (Ω' := Ω) (W := univ) hΩ hΩ rfl hζs hζc (subset_univ _)
  have hspec := bdTrace_spec hΩ hb hL hε
  refine IsBoundaryTrace.ae_eq hΩ hb hL (bdTrace_spec hΩ hb hL hε')
    ⟨hspec.1, hspec.2.1, fun {ν} hν {Φ} hΦ hΦc i j => ?_⟩
  rw [HasBDDerivative.cutoff_pairing hε hΩ hΩ rfl hζs hζc (subset_univ _) hΦ hΦc i j]
  have hf : ContDiff ℝ ∞ fun x => ζ x * Φ x := hζs.mul hΦ
  have hfc : HasCompactSupport fun x => ζ x * Φ x := hΦc.mul_left
  have hg : ContDiff ℝ ∞ fun x => Φ x - ζ x * Φ x := hΦ.sub hf
  have hgc : HasCompactSupport fun x => Φ x - ζ x * Φ x := hΦc.sub hfc
  have hzero : strainPairing Ω w ε i j (fun x => Φ x - ζ x * Φ x) = 0 :=
    strainPairing_eq_zero_of_vanish_near_frontier hΩ hε hN hfr hg hgc
      (fun x hx => by simp [hζ1 x hx]) i j
  have h := strainPairing_add hε hf hfc hg hgc i j
  have h4 : (fun y => ζ y * Φ y + (Φ y - ζ y * Φ y)) = Φ := funext fun y => by ring
  rw [h4, hzero, add_zero] at h
  rw [← h]
  exact hspec.2.2 hν hΦ hΦc i j

/-- **A cutoff equal to `1` near the boundary**, supported in the `δ`-neighbourhood of `∂Ω`. -/
theorem exists_boundary_cutoff {d : ℕ} {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ζ : E d → ℝ, IsCutoff (univ : Set (E d)) ζ ∧ ∃ N : Set (E d), IsOpen N ∧
      frontier Ω ⊆ N ∧ (∀ x ∈ N, ζ x = 1) ∧
      tsupport ζ ⊆ Metric.thickening δ (frontier Ω) := by
  have hF : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  have hK : IsCompact (Metric.cthickening (δ / 2) (frontier Ω)) := hF.cthickening
  have hKU : Metric.cthickening (δ / 2) (frontier Ω) ⊆ Metric.thickening δ (frontier Ω) :=
    Metric.cthickening_subset_thickening' hδ (by linarith) _
  obtain ⟨η, hηs, hηc, hηU, hη1, hη01⟩ :=
    exists_cutoff_of_compact hK Metric.isOpen_thickening hKU
  refine ⟨η, ⟨hηs, hηc, subset_univ _, fun x => (hη01 x).1, fun x => (hη01 x).2⟩,
    Metric.thickening (δ / 2) (frontier Ω), Metric.isOpen_thickening,
    Metric.self_subset_thickening (half_pos hδ) _, fun x hx =>
      hη1 x (Metric.thickening_subset_cthickening _ _ hx), hηU⟩

/-- **The bound (1.15), localized to a boundary strip.** There is `C` such that for every `δ > 0`
there is `K` with `‖γ w‖_{L¹(∂Ω)} ≤ C (K ‖w‖_{L¹(Ω)} + |ε(w)|(Ω_δ))`, where `Ω_δ` is the part of
`Ω` within `δ` of `∂Ω`. -/
theorem exists_bdTrace_localized_bound (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) :
    ∃ C : ℝ≥0, ∀ δ : ℝ, 0 < δ → ∃ K : ℝ≥0, ∀ w : E (n + 1) → E (n + 1), MemBD Ω w →
      eLpNorm (bdTrace Ω w) 1 (Sobolev.boundaryMeasure Ω) ≤
        C * (K * eLpNorm w 1 (volume.restrict Ω) +
          deformationVariation (Ω ∩ Metric.thickening δ (frontier Ω)) w) := by
  obtain ⟨C, hC⟩ := exists_bdTrace_bound hΩ hb hL
  refine ⟨C, fun δ hδ => ?_⟩
  obtain ⟨ζ, hζ, N, hN, hfr, hζ1, hζU⟩ := exists_boundary_cutoff hb hδ
  have hsupp : tsupport ζ ∩ Ω ⊆ Ω ∩ Metric.thickening δ (frontier Ω) := fun x hx =>
    ⟨hx.2, hζU hx.1⟩
  obtain ⟨c, hc0, hc⟩ := deformationVariation_cutoff_local_le hζ hΩ.measurableSet
    inter_subset_left hsupp
  refine ⟨1 + c.toNNReal, fun w hw => ?_⟩
  obtain ⟨ε, hε⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hw
  have hε' := hε.cutoff (Ω' := Ω) (W := univ) hΩ hΩ rfl hζ.smooth hζ.compact (subset_univ _)
  have hζw : MemBD Ω (fun x => ζ x • w x) :=
    (memBD_iff_exists_hasBDDerivative hΩ).2 ⟨_, hε'⟩
  have hae := bdTrace_cutoff_ae_eq hΩ hb hL hζ.smooth hζ.compact hN hfr hζ1 hw
  have h1 := hC _ hζw
  rw [eLpNorm_congr_ae hae] at h1
  refine h1.trans ?_
  gcongr
  unfold bdNorm
  have hnorm : eLpNorm (fun x => ζ x • w x) 1 (volume.restrict Ω) ≤
      eLpNorm w 1 (volume.restrict Ω) := by
    refine eLpNorm_mono (hζ.smooth.continuous.aestronglyMeasurable.smul
      hw.1.aestronglyMeasurable) fun x => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hζ.nonneg x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζ.le_one x)
  have hJe : ENNReal.ofReal (∫ x in Ω, ‖w x‖) = eLpNorm w 1 (volume.restrict Ω) := by
    rw [eLpNorm_one_eq_lintegral_enorm hw.1.aestronglyMeasurable]
    exact ofReal_integral_norm_eq_lintegral_enorm hw.1
  have hJ0 : 0 ≤ ∫ x in Ω, ‖w x‖ := setIntegral_nonneg hΩ.measurableSet fun _ _ => norm_nonneg _
  have h2 := hc w hw.1
  rw [ENNReal.ofReal_mul hc0, hJe] at h2
  calc eLpNorm (fun x => ζ x • w x) 1 (volume.restrict Ω) +
        deformationVariation Ω (fun x => ζ x • w x)
      ≤ eLpNorm w 1 (volume.restrict Ω) + (deformationVariation
          (Ω ∩ Metric.thickening δ (frontier Ω)) w +
          ENNReal.ofReal c * eLpNorm w 1 (volume.restrict Ω)) := add_le_add hnorm h2
    _ = ((1 + c.toNNReal : ℝ≥0) : ℝ≥0∞) * eLpNorm w 1 (volume.restrict Ω) +
        deformationVariation (Ω ∩ Metric.thickening δ (frontier Ω)) w := by
        push_cast
        rw [add_mul, one_mul, ENNReal.ofReal]
        ring

end

end AnalysisBase.BoundedVariation

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationC1Field

/-! # Series in the norm of bounded deformation

A series of fields of bounded deformation whose BD norms are summable converges, almost
everywhere and in `L¹`, to a field of bounded deformation, and the tails of the series converge
to zero in the BD norm. This is the completeness used in Gagliardo's construction (Temam and
Strang, *Functions of bounded deformation* (1980), p. 12): the sum is taken in `L¹`, and lower
semicontinuity of the total deformation (`deformationVariation_lowerSemicontinuous`) bounds the
tails.

* `exists_bd_series`: if `∑ ‖wₖ‖_{BD} < ∞`, there is `u` of bounded deformation with
  `‖u - ∑_{k<N} wₖ‖_{BD} ≤ ∑_{k} ‖w_{k+N}‖_{BD}`. -/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {Ω : Set (E d)}

/-- The tail of a series of fields, at a point. -/
def seriesTail (w : ℕ → E d → E d) (M : ℕ) (x : E d) : E d := ∑' k, w (k + M) x

section Series

variable {w : ℕ → E d → E d}

theorem eLpNorm_le_bdNorm (u : E d → E d) : eLpNorm u 1 (volume.restrict Ω) ≤ bdNorm Ω u :=
  le_self_add

/-- Almost everywhere, the series of norms converges. -/
theorem ae_summable_norm (hw : ∀ k, Integrable (w k) (volume.restrict Ω))
    (hsum : ∑' k, eLpNorm (w k) 1 (volume.restrict Ω) ≠ ⊤) :
    ∀ᵐ x ∂(volume.restrict Ω), Summable fun k => ‖w k x‖ := by
  have hmeas : ∀ k, AEMeasurable (fun x => ‖w k x‖ₑ) (volume.restrict Ω) := fun k =>
    (hw k).aestronglyMeasurable.enorm
  have hint : ∫⁻ x, ∑' k, ‖w k x‖ₑ ∂(volume.restrict Ω) ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    intro h
    apply hsum
    rw [← h]
    exact tsum_congr fun k => eLpNorm_one_eq_lintegral_enorm (hw k).aestronglyMeasurable
  have hae := ae_lt_top' (AEMeasurable.tsum hmeas) hint
  filter_upwards [hae] with x hx
  have h := ENNReal.summable_toReal hx.ne
  exact h.congr fun k => by simp

theorem seriesTail_eq (hw : ∀ k, Integrable (w k) (volume.restrict Ω))
    (hsum : ∑' k, eLpNorm (w k) 1 (volume.restrict Ω) ≠ ⊤) (M m : ℕ) :
    ∀ᵐ x ∂(volume.restrict Ω),
      seriesTail w M x = ∑ k ∈ Finset.range m, w (k + M) x + seriesTail w (m + M) x := by
  filter_upwards [ae_summable_norm hw hsum] with x hx
  have hs : Summable fun k => w (k + M) x :=
    (hx.comp_injective (add_left_injective M)).of_norm
  have := hs.sum_add_tsum_nat_add m
  unfold seriesTail
  rw [← this]
  congr 1
  refine tsum_congr fun k => ?_
  rw [add_assoc, add_comm m M, ← add_assoc]

theorem aestronglyMeasurable_seriesTail (hw : ∀ k, Integrable (w k) (volume.restrict Ω))
    (hsum : ∑' k, eLpNorm (w k) 1 (volume.restrict Ω) ≠ ⊤) (M : ℕ) :
    AEStronglyMeasurable (seriesTail w M) (volume.restrict Ω) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun m x => ∑ k ∈ Finset.range m, w (k + M) x)
    (fun m => by
      have h := Finset.aestronglyMeasurable_sum (Finset.range m)
        (fun k _ => (hw (k + M)).aestronglyMeasurable)
      convert h using 1
      funext x
      simp [Finset.sum_apply])
    ?_
  filter_upwards [ae_summable_norm hw hsum] with x hx
  have hs : Summable fun k => w (k + M) x :=
    (hx.comp_injective (add_left_injective M)).of_norm
  exact hs.hasSum.tendsto_sum_nat

theorem eLpNorm_seriesTail_le (hw : ∀ k, Integrable (w k) (volume.restrict Ω))
    (hsum : ∑' k, eLpNorm (w k) 1 (volume.restrict Ω) ≠ ⊤) (M : ℕ) :
    eLpNorm (seriesTail w M) 1 (volume.restrict Ω) ≤
      ∑' k, eLpNorm (w (k + M)) 1 (volume.restrict Ω) := by
  rw [eLpNorm_one_eq_lintegral_enorm (aestronglyMeasurable_seriesTail hw hsum M)]
  calc ∫⁻ x, ‖seriesTail w M x‖ₑ ∂(volume.restrict Ω)
      ≤ ∫⁻ x, ∑' k, ‖w (k + M) x‖ₑ ∂(volume.restrict Ω) :=
        lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    _ = ∑' k, ∫⁻ x, ‖w (k + M) x‖ₑ ∂(volume.restrict Ω) :=
        lintegral_tsum fun k => (hw (k + M)).aestronglyMeasurable.enorm
    _ = _ := tsum_congr fun k =>
        (eLpNorm_one_eq_lintegral_enorm (hw (k + M)).aestronglyMeasurable).symm

theorem tsum_shift_le (f : ℕ → ℝ≥0∞) (M : ℕ) : ∑' k, f (k + M) ≤ ∑' k, f k :=
  ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective M) f

theorem integrable_seriesTail (hw : ∀ k, Integrable (w k) (volume.restrict Ω))
    (hsum : ∑' k, eLpNorm (w k) 1 (volume.restrict Ω) ≠ ⊤) (M : ℕ) :
    Integrable (seriesTail w M) (volume.restrict Ω) := by
  have ham := aestronglyMeasurable_seriesTail hw hsum M
  refine ⟨ham, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, ← eLpNorm_one_eq_lintegral_enorm ham]
  exact lt_of_le_of_lt (eLpNorm_seriesTail_le hw hsum M)
    (lt_of_le_of_lt (tsum_shift_le (fun k => eLpNorm (w k) 1 (volume.restrict Ω)) M)
      hsum.lt_top)

/-- **Completeness of the BD norm along series.** If `∑ ‖wₖ‖_{BD} < ∞`, the series converges to
a field of bounded deformation, and the tails of the series are small in the BD norm. -/
theorem exists_bd_series (hΩ : IsOpen Ω) (hw : ∀ k, MemBD Ω (w k))
    (hsum : ∑' k, bdNorm Ω (w k) ≠ ⊤) :
    ∃ u : E d → E d, MemBD Ω u ∧ ∀ N,
      MemBD Ω (fun x => u x - ∑ k ∈ Finset.range N, w k x) ∧
        bdNorm Ω (fun x => u x - ∑ k ∈ Finset.range N, w k x) ≤ ∑' k, bdNorm Ω (w (k + N)) := by
  have hwi : ∀ k, Integrable (w k) (volume.restrict Ω) := fun k => (hw k).1
  have hsum1 : ∑' k, eLpNorm (w k) 1 (volume.restrict Ω) ≠ ⊤ := fun h =>
    hsum (top_unique (h ▸ ENNReal.tsum_le_tsum fun k => eLpNorm_le_bdNorm (w k)))
  have key : ∀ N, MemBD Ω (fun x => seriesTail w 0 x - ∑ k ∈ Finset.range N, w k x) ∧
      bdNorm Ω (fun x => seriesTail w 0 x - ∑ k ∈ Finset.range N, w k x) ≤
        ∑' k, bdNorm Ω (w (k + N)) := by
    intro N
    set v : E d → E d := fun x => seriesTail w 0 x - ∑ k ∈ Finset.range N, w k x with hv
    have hvt : v =ᵐ[volume.restrict Ω] seriesTail w N := by
      filter_upwards [seriesTail_eq hwi hsum1 0 N] with x hx
      simp only [hv]
      rw [hx]
      simp [add_comm]
    have hvi : Integrable v (volume.restrict Ω) :=
        (integrable_seriesTail hwi hsum1 N).congr hvt.symm
    set vm : ℕ → E d → E d := fun m x => ∑ k ∈ Finset.range m, w (k + N) x with hvm
    have hvmi : ∀ m, Integrable (vm m) (volume.restrict Ω) := fun m =>
      integrable_finsetSum _ fun k _ => hwi (k + N)
    have hdiff : ∀ m, eLpNorm (vm m - v) 1 (volume.restrict Ω) ≤
        ∑' k, eLpNorm (w (k + (m + N))) 1 (volume.restrict Ω) := by
      intro m
      have h1 : vm m - v =ᵐ[volume.restrict Ω] fun x => -seriesTail w (m + N) x := by
        filter_upwards [hvt, seriesTail_eq hwi hsum1 N m] with x hx hx'
        simp only [Pi.sub_apply, hvm]
        rw [hx, hx']
        simp
      rw [eLpNorm_congr_ae h1]
      have hneg : (fun x => -seriesTail w (m + N) x) = -(seriesTail w (m + N)) := rfl
      rw [hneg, eLpNorm_neg]
      exact eLpNorm_seriesTail_le hwi hsum1 (m + N)
    have hlim : Tendsto (fun m => eLpNorm (vm m - v) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
      have h0 := (ENNReal.tendsto_sum_nat_add (fun k => eLpNorm (w k) 1 (volume.restrict Ω))
        hsum1).comp (tendsto_add_atTop_nat N)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun m => bot_le) fun m => ?_
      simpa [Function.comp, add_comm] using hdiff m
    have hlsc := deformationVariation_lowerSemicontinuous hΩ hvmi hvi hlim
    have hvm_le : ∀ m, deformationVariation Ω (vm m) ≤
        ∑' k, deformationVariation Ω (w (k + N)) := fun m =>
      (deformationVariation_sum_le (Finset.range m) fun k _ => hwi (k + N)).trans
        (ENNReal.sum_le_tsum _)
    have hvar : deformationVariation Ω v ≤ ∑' k, deformationVariation Ω (w (k + N)) :=
      hlsc.trans ((liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall hvm_le)))
    have hnorm : eLpNorm v 1 (volume.restrict Ω) ≤ ∑' k,
        eLpNorm (w (k + N)) 1 (volume.restrict Ω) :=
      (eLpNorm_congr_ae hvt).trans_le (eLpNorm_seriesTail_le hwi hsum1 N)
    have hb : bdNorm Ω v ≤ ∑' k, bdNorm Ω (w (k + N)) := by
      unfold bdNorm
      rw [ENNReal.tsum_add]
      exact add_le_add hnorm hvar
    refine ⟨⟨hvi, ?_⟩, hb⟩
    exact lt_of_le_of_lt (le_add_self.trans (hb.trans
      (tsum_shift_le (fun k => bdNorm Ω (w k)) N))) hsum.lt_top
  refine ⟨seriesTail w 0, ?_, fun N => key N⟩
  simpa using (key 0).1

end Series

end

end AnalysisBase.BoundedVariation

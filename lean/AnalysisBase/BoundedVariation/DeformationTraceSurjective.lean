/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceMain
import AnalysisBase.BoundedVariation.DeformationTraceLinear
import AnalysisBase.BoundedVariation.DeformationLift
import AnalysisBase.BoundedVariation.DeformationBDSeries
import AnalysisBase.BoundedVariation.DeformationTraceDensity

/-! # Surjectivity of the trace of fields of bounded deformation

Temam and Strang, *Functions of bounded deformation* (1980), Theorem 1.1, the surjectivity of the
trace onto `L¹(∂Ω)` (p. 12). The paper observes that `W^{1,1}(Ω) ⊆ BD(Ω)` with the same trace and
cites Gagliardo's theorem that the traces of `W^{1,1}` fill `L¹(∂Ω)`. Here Gagliardo's
construction is carried out for fields of class `C¹`:

* `exists_lift` (`DeformationLift`): a smooth field `h` extends, with the same boundary values, to
  a `C¹` field of BD norm at most `C ‖h‖_{L¹(∂Ω)} + ν`;
* the boundary is approximated in `L¹` by smooth fields `Hₖ` (`DeformationTraceDensity`), with
  errors `2⁻ᵏ`; the differences `Hₖ₊₁ - Hₖ` are extended with BD norms summable, and the sum of
  the extensions converges in the BD norm (`exists_bd_series`);
* the trace is continuous in the BD norm (`exists_bdTrace_bound`) and equal to the boundary value
  for the continuous partial sums (`bdTrace_ae_eq_of_continuousOn`), which gives the limit.

* `MemBD.sub`: differences of fields of bounded deformation.
* `bdTrace_ae_eq_of_limit`: the trace of a limit in the BD norm.
* `bdTrace_surjective`: every integrable field on `∂Ω` is the trace of a field of bounded
  deformation. -/

set_option autoImplicit false

open MeasureTheory Set Filter Metric AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Limit

variable {n : ℕ} {Ω : Set (E (n + 1))} {u v : E (n + 1) → E (n + 1)}

/-- Differences of fields of bounded deformation have bounded deformation. -/
theorem MemBD.sub' (hΩ : IsOpen Ω) (hu : MemBD Ω u) (hv : MemBD Ω v) :
    MemBD Ω (fun x => u x - v x) := by
  obtain ⟨ε, hε⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hu
  obtain ⟨ε', hε'⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hv
  have e : (fun x => u x - v x) = fun x => u x + (-1 : ℝ) • v x := by
    funext x
    simp [sub_eq_add_neg]
  rw [e]
  exact memBD_of_hasBDDerivative (hε.add (hε'.smul (-1)))

/-- **The trace of a limit in the BD norm.** If `R N` are fields of bounded deformation, continuous
up to the boundary, with `‖u - R N‖_{BD} → 0` and `R N → g` in `L¹(∂Ω)`, then `u` has trace `g`. -/
theorem bdTrace_ae_eq_of_limit (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) (hu : MemBD Ω u) {R : ℕ → E (n + 1) → E (n + 1)}
    (hR : ∀ N, MemBD Ω (R N)) (hRc : ∀ N, ContinuousOn (R N) (closure Ω))
    {g : E (n + 1) → E (n + 1)} (hg : Integrable g (Sobolev.boundaryMeasure Ω))
    (h1 : Tendsto (fun N => bdNorm Ω (fun x => u x - R N x)) atTop (𝓝 0))
    (h2 : Tendsto (fun N => eLpNorm (fun x => R N x - g x) 1 (Sobolev.boundaryMeasure Ω)) atTop
      (𝓝 0)) :
    bdTrace Ω u =ᵐ[Sobolev.boundaryMeasure Ω] g := by
  obtain ⟨C, hC⟩ := exists_bdTrace_bound hΩ hb hL
  have hui := integrable_bdTrace hΩ hb hL hu
  have key : ∀ N, eLpNorm (fun x => bdTrace Ω u x - g x) 1 (Sobolev.boundaryMeasure Ω) ≤
      C * bdNorm Ω (fun x => u x - R N x) +
        eLpNorm (fun x => R N x - g x) 1 (Sobolev.boundaryMeasure Ω) := by
    intro N
    have hsub := MemBD.sub' hΩ hu (hR N)
    have e1 := bdTrace_sub hΩ hb hL hu (hR N)
    have e2 := bdTrace_ae_eq_of_continuousOn hΩ hb hL (hR N) (hRc N)
    have e3 : (fun x => bdTrace Ω u x - R N x) =ᵐ[Sobolev.boundaryMeasure Ω]
        bdTrace Ω (fun x => u x - R N x) := by
      filter_upwards [e1, e2] with x hx1 hx2
      rw [hx1, hx2]
    have hN := integrable_bdTrace hΩ hb hL (hR N)
    have hRN : Integrable (R N) (Sobolev.boundaryMeasure Ω) := hN.congr e2
    calc eLpNorm (fun x => bdTrace Ω u x - g x) 1 (Sobolev.boundaryMeasure Ω)
        = eLpNorm ((fun x => bdTrace Ω u x - R N x) + (fun x => R N x - g x)) 1
            (Sobolev.boundaryMeasure Ω) := by
          congr 1
          funext x
          simp
      _ ≤ eLpNorm (fun x => bdTrace Ω u x - R N x) 1 (Sobolev.boundaryMeasure Ω) +
          eLpNorm (fun x => R N x - g x) 1 (Sobolev.boundaryMeasure Ω) :=
          eLpNorm_add_le le_rfl
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          rw [eLpNorm_congr_ae e3]
          exact hC _ hsub
  have hlim : Tendsto (fun N => C * bdNorm Ω (fun x => u x - R N x) +
      eLpNorm (fun x => R N x - g x) 1 (Sobolev.boundaryMeasure Ω)) atTop (𝓝 0) := by
    have h3 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    have := h3.add h2
    simpa using this
  have h0 : eLpNorm (fun x => bdTrace Ω u x - g x) 1 (Sobolev.boundaryMeasure Ω) = 0 :=
    le_antisymm (ge_of_tendsto' hlim key) bot_le
  have hsm : AEStronglyMeasurable (fun x => bdTrace Ω u x - g x) (Sobolev.boundaryMeasure Ω) :=
    hui.aestronglyMeasurable.sub hg.aestronglyMeasurable
  have := (eLpNorm_eq_zero_iff one_ne_zero).1 h0
  filter_upwards [this] with x hx
  simpa [sub_eq_zero] using hx

/-- Sums of fields of bounded deformation. -/
theorem MemBD.add' (hΩ : IsOpen Ω) (hu : MemBD Ω u) (hv : MemBD Ω v) :
    MemBD Ω (fun x => u x + v x) := by
  obtain ⟨ε, hε⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hu
  obtain ⟨ε', hε'⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hv
  exact memBD_of_hasBDDerivative (hε.add hε')

theorem hasCompactSupport_sub_field {f g : E (n + 1) → E (n + 1)} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) : HasCompactSupport fun x => f x - g x := by
  refine HasCompactSupport.intro (K := tsupport f ∪ tsupport g) (hf.union hg) fun x hx => ?_
  rw [mem_union, not_or] at hx
  simp [image_eq_zero_of_notMem_tsupport hx.1, image_eq_zero_of_notMem_tsupport hx.2]

end Limit

section Surjective

variable {n : ℕ} {Ω : Set (E (n + 1))}

/-- **Surjectivity of the trace** (Temam and Strang (1980), Theorem 1.1, p. 12): every integrable
field on the boundary is the trace of a field of bounded deformation. -/
theorem bdTrace_surjective (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) :
    ∀ g : E (n + 1) → E (n + 1), Integrable g (Sobolev.boundaryMeasure Ω) →
      ∃ u, MemBD Ω u ∧ bdTrace Ω u =ᵐ[Sobolev.boundaryMeasure Ω] g := by
  intro g hg
  obtain ⟨C, hC0, hlift⟩ := exists_lift hΩ hb hL
  have hdens := fun k : ℕ => exists_smooth_field_close hΩ hb hL hg
    (δ := (1 / 2 : ℝ) ^ k) (by positivity)
  choose H hH1 hHc hHd using hdens
  have hd1 : ∀ k, ContDiff ℝ 1 fun x => H (k + 1) x - H k x := fun k => (hH1 _).sub (hH1 k)
  have hdc : ∀ k, HasCompactSupport fun x => H (k + 1) x - H k x := fun k =>
    hasCompactSupport_sub_field (hHc (k + 1)) (hHc k)
  have hlifts := fun k : ℕ => hlift (fun x => H (k + 1) x - H k x) (hd1 k) (hdc k)
    ((1 / 2 : ℝ) ^ k) (by positivity)
  choose w hw1 hwc hwfr hwb using hlifts
  -- summability of the BD norms
  have hdiff : ∀ k, ∫⁻ x, ENNReal.ofReal ‖H (k + 1) x - H k x‖ ∂Sobolev.boundaryMeasure Ω ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hm : AEMeasurable (fun x => ENNReal.ofReal ‖g x - H (k + 1) x‖)
        (Sobolev.boundaryMeasure Ω) :=
      (hg.aestronglyMeasurable.sub
          (hH1 _).continuous.aestronglyMeasurable).norm.aemeasurable.ennreal_ofReal
    calc ∫⁻ x, ENNReal.ofReal ‖H (k + 1) x - H k x‖ ∂Sobolev.boundaryMeasure Ω
        ≤ ∫⁻ x, (ENNReal.ofReal ‖g x - H (k + 1) x‖ + ENNReal.ofReal ‖g x - H k x‖)
            ∂Sobolev.boundaryMeasure Ω := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖H (k + 1) x - H k x‖ = ‖(g x - H k x) - (g x - H (k + 1) x)‖ := by
                congr 1; abel
            _ ≤ ‖g x - H k x‖ + ‖g x - H (k + 1) x‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
      _ = ∫⁻ x, ENNReal.ofReal ‖g x - H (k + 1) x‖ ∂Sobolev.boundaryMeasure Ω +
          ∫⁻ x, ENNReal.ofReal ‖g x - H k x‖ ∂Sobolev.boundaryMeasure Ω :=
          lintegral_add_left' hm _
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
          add_le_add (hHd (k + 1)) (hHd k)
      _ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [pow_succ]
          nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) k]
  have hwb' : ∀ k, bdNorm Ω (w k) ≤ ENNReal.ofReal ((2 * C + 1) * (1 / 2 : ℝ) ^ k) := by
    intro k
    refine (hwb k).trans ?_
    calc ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ‖H (k + 1) x - H k x‖ ∂Sobolev.boundaryMeasure Ω +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k)
        ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := add_le_add (mul_le_mul_right (hdiff k) _) le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hsum : ∑' k, bdNorm Ω (w k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hwb')
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_two.mul_left _)]
    exact ENNReal.ofReal_ne_top
  have hwBD : ∀ k, MemBD Ω (w k) := fun k => memBD_of_contDiff (hw1 k) (hwc k)
  obtain ⟨U, hUBD, hU⟩ := exists_bd_series hΩ hwBD hsum
  have hH0 : MemBD Ω (H 0) := memBD_of_contDiff (hH1 0) (hHc 0)
  -- the partial sums
  have hR1 : ∀ N, ContDiff ℝ 1 fun x => H 0 x + ∑ k ∈ Finset.range N, w k x := fun N =>
    (hH1 0).add (ContDiff.sum fun k _ => hw1 k)
  have hRc : ∀ N, HasCompactSupport fun x => H 0 x + ∑ k ∈ Finset.range N, w k x := by
    intro N
    refine HasCompactSupport.intro (K := tsupport (H 0) ∪ ⋃ k ∈ Finset.range N, tsupport (w k))
      ((hHc 0).union ((Finset.range N).finite_toSet.isCompact_biUnion fun k _ => hwc k)) fun x hx =>
        ?_
    rw [mem_union, not_or, mem_iUnion₂] at hx
    push_neg at hx
    rw [image_eq_zero_of_notMem_tsupport hx.1, Finset.sum_eq_zero fun k hk =>
      image_eq_zero_of_notMem_tsupport (hx.2 k hk), add_zero]
  have hRBD : ∀ N, MemBD Ω fun x => H 0 x + ∑ k ∈ Finset.range N, w k x := fun N =>
    memBD_of_contDiff (hR1 N) (hRc N)
  refine ⟨fun x => H 0 x + U x, MemBD.add' hΩ hH0 hUBD, ?_⟩
  refine bdTrace_ae_eq_of_limit hΩ hb hL (MemBD.add' hΩ hH0 hUBD) hRBD
    (fun N => (hR1 N).continuous.continuousOn) hg ?_ ?_
  · -- the BD norm of the remainder
    have hτ := ENNReal.tendsto_sum_nat_add (fun k => bdNorm Ω (w k)) hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hτ
      (fun N => bot_le) fun N => ?_
    refine le_trans (le_of_eq ?_) (hU N).2
    congr 1
    funext x
    simp only [add_sub_add_left_eq_sub]
  · -- convergence of the partial sums on the boundary
    have hgeo : Tendsto (fun N : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
      (fun N => bot_le) fun N => ?_
    have hae : (fun x => (H 0 x + ∑ k ∈ Finset.range N, w k x) - g x) =ᵐ[Sobolev.boundaryMeasure Ω]
        fun x => H N x - g x := by
      filter_upwards [ae_boundary_mem_frontier Ω] with x hx
      have : ∑ k ∈ Finset.range N, w k x = H N x - H 0 x := by
        rw [Finset.sum_congr rfl fun k _ => hwfr k x hx]
        exact Finset.sum_range_sub (fun k => H k x) N
      simp [this]
    rw [eLpNorm_congr_ae hae]
    have hmeas : AEStronglyMeasurable (fun x => H N x - g x) (Sobolev.boundaryMeasure Ω) :=
      (hH1 N).continuous.aestronglyMeasurable.sub hg.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm hmeas]
    refine le_trans (le_of_eq ?_) (hHd N)
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, norm_sub_rev]

end Surjective

end

end AnalysisBase.BoundedVariation

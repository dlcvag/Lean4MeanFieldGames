/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationLayerField
import AnalysisBase.BoundedVariation.DeformationTraceCover

/-! # Gagliardo's extension of a smooth boundary field

Temam and Strang, *Functions of bounded deformation* (1980), p. 12: the traces of `W^{1,1}`
functions fill `L¹(∂Ω)` (Gagliardo). Here the extension is built by hand. For a `C¹` field `h` with
compact support on `ℝ^{n+1}` and `ν > 0` there is a `C¹` field `w` with compact support, equal to
`h` on `∂Ω`, with `‖w‖_{BD(Ω)} ≤ C ∫_{∂Ω} |h| dS + ν`, where `C` depends only on `Ω`. It is the sum
over a finite cover of `∂Ω` by Lipschitz charts of the layer fields `Zₖ χₖ h` of
`DeformationLayerField`, with the layer thickness `t` small.

* `exists_field_constants`: bounds for a `C¹` field with compact support.
* `exists_lift`: the extension. -/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- A `C¹` field with compact support is bounded, has bounded partial derivatives, and its norm is
Lipschitz. -/
theorem exists_field_constants {f : E d → E d} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ (M B : ℝ) (Λ : ℝ≥0), 0 ≤ M ∧ 0 ≤ B ∧ (∀ x, ‖f x‖ ≤ M) ∧
      (∀ x i j, |coordDeriv (fun y => f y i) j x| ≤ B) ∧ LipschitzWith Λ (fun x => ‖f x‖) := by
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hc
  have hB : ∀ i, ∃ Bi : ℝ, ∀ x, ‖fderiv ℝ (fun y => f y i) x‖ ≤ Bi := fun i =>
    ((contDiff_component hf i).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((hasCompactSupport_component hc i).fderiv ℝ)
  choose Bi hBi using hB
  obtain ⟨Λ, hΛ⟩ := hf.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine ⟨max M 0, ∑ i, max (Bi i) 0, Λ, le_max_right _ _,
    Finset.sum_nonneg fun i _ => le_max_right _ _, fun x => (hM x).trans (le_max_left _ _),
    fun x i j => ?_, ?_⟩
  · refine (abs_coordDeriv_le _ x j).trans ((hBi i x).trans ?_)
    exact (le_max_left (Bi i) 0).trans (Finset.single_le_sum (f := fun i => max (Bi i) 0)
      (fun i _ => le_max_right _ _) (Finset.mem_univ i))
  · have := lipschitzWith_one_norm.comp hΛ
    rwa [one_mul] at this

section Lift

variable {n : ℕ} {Ω : Set (E (n + 1))}

theorem ae_boundary_mem_frontier (Ω : Set (E (n + 1))) :
    ∀ᵐ x ∂Sobolev.boundaryMeasure Ω, x ∈ frontier Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

/-- **Gagliardo's extension** (Temam and Strang (1980), p. 12): a `C¹` field with compact support
extends, with the same boundary values, to a `C¹` field with compact support whose BD norm on `Ω`
is at most `C ∫_{∂Ω} |h| dS + ν`. -/
theorem exists_lift (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : E (n + 1) → E (n + 1), ContDiff ℝ 1 h → HasCompactSupport h →
      ∀ ν : ℝ, 0 < ν → ∃ w : E (n + 1) → E (n + 1), ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
        (∀ x ∈ frontier Ω, w x = h x) ∧
        bdNorm Ω w ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ‖h x‖ ∂Sobolev.boundaryMeasure Ω +
          ENNReal.ofReal ν := by
  classical
  obtain ⟨𝒞⟩ := exists_boundaryCover hb hL
  letI := 𝒞.fintype
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
      (1 + ∑ k, ((𝒞.c k).lip : ℝ)) := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCs]; positivity
  refine ⟨Cs, hCs0, ?_⟩
  intro h hh hhc ν hν
  have hf1 : ∀ k, ContDiff ℝ 1 fun x => 𝒞.χ k x • h x := fun k =>
    ((𝒞.χ_smooth k).of_le (by simp)).smul hh
  have hfc : ∀ k, HasCompactSupport fun x => 𝒞.χ k x • h x := fun k =>
    HasCompactSupport.intro (𝒞.χ_compact k) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hfb : ∀ k, tsupport (fun x => 𝒞.χ k x • h x) ⊆ ball (𝒞.x₀ k) (𝒞.c k).radius := fun k =>
    (tsupport_smul_subset_left (𝒞.χ k) h).trans (𝒞.χ_sub k)
  choose M B Λ hM0 hB0 hM hB hΛ using fun k => exists_field_constants (hf1 k) (hfc k)
  obtain ⟨a, ha⟩ : ∃ a : 𝒞.ι → ℝ, ∀ k, a k = (M k + ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * B k) *
      layerConst (𝒞.c k) (𝒞.x₀ k) + Cs * layerConst (𝒞.c k) (𝒞.x₀ k) * Λ k := ⟨_, fun _ => rfl⟩
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    rw [ha k]
    exact add_nonneg (mul_nonneg (add_nonneg (hM0 k) (by have := hB0 k; positivity))
      (layerConst_nonneg _ _)) (mul_nonneg (mul_nonneg hCs0 (layerConst_nonneg _ _))
        (NNReal.coe_nonneg _))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ k, a k := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ Finset.sum_nonneg fun k _ => ha0 k
  have ht : 0 < ν / (A + 1) := by positivity
  choose Z hZ1 hZ01 hZfr hZb using fun k => exists_layer_field hΩ (𝒞.fits k) ht
  have hT1 : ∀ k, ContDiff ℝ 1 fun x => Z k x • (𝒞.χ k x • h x) := fun k => (hZ1 k).smul (hf1 k)
  have hTc : ∀ k, HasCompactSupport fun x => Z k x • (𝒞.χ k x • h x) := fun k =>
    hasCompactSupport_smul_field (hfc k)
  have hwc : ContDiff ℝ 1 fun x => ∑ k, Z k x • (𝒞.χ k x • h x) :=
    ContDiff.sum fun k _ => hT1 k
  have hwcs : HasCompactSupport fun x => ∑ k, Z k x • (𝒞.χ k x • h x) := by
    refine HasCompactSupport.intro (isCompact_iUnion fun k => hfc k) fun x hx => ?_
    refine Finset.sum_eq_zero fun k _ => ?_
    have : x ∉ tsupport fun x => 𝒞.χ k x • h x := fun h' => hx (mem_iUnion.2 ⟨k, h'⟩)
    simp [image_eq_zero_of_notMem_tsupport this]
  have hwfr : ∀ x ∈ frontier Ω, (∑ k, Z k x • (𝒞.χ k x • h x)) = h x := by
    intro x hx
    have hterm : ∀ k, Z k x • (𝒞.χ k x • h x) = 𝒞.χ k x • h x := by
      intro k
      by_cases h0 : 𝒞.χ k x = 0
      · simp [h0]
      · have hxs : x ∈ tsupport (𝒞.χ k) := subset_tsupport _ (mem_support.2 h0)
        rw [hZfr k x ⟨hx, 𝒞.χ_sub k hxs⟩, one_smul]
    simp_rw [hterm]
    rw [← Finset.sum_smul, 𝒞.sum_eq_one x (𝒞.frontier_sub hx), one_smul]
  refine ⟨fun x => ∑ k, Z k x • (𝒞.χ k x • h x), hwc, hwcs, hwfr, ?_⟩
  have hI : ∑ k, ∫⁻ x, ENNReal.ofReal ‖𝒞.χ k x • h x‖ ∂Sobolev.boundaryMeasure Ω =
      ∫⁻ x, ENNReal.ofReal ‖h x‖ ∂Sobolev.boundaryMeasure Ω := by
    rw [← lintegral_finsetSum (f := fun k x => ENNReal.ofReal ‖𝒞.χ k x • h x‖) _
      (fun k _ => ENNReal.measurable_ofReal.comp
      (hf1 k).continuous.norm.measurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_boundary_mem_frontier Ω] with x hx
    have hn : ∀ k, ‖𝒞.χ k x • h x‖ = 𝒞.χ k x * ‖h x‖ := fun k => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (𝒞.χ_nonneg k x)]
    simp_rw [hn]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (𝒞.χ_nonneg k x) (norm_nonneg _)),
      ← Finset.sum_mul, 𝒞.sum_eq_one x (𝒞.frontier_sub hx), one_mul]
  have hk : ∀ k, bdNorm Ω (fun x => Z k x • (𝒞.χ k x • h x)) ≤
      ENNReal.ofReal (a k * (ν / (A + 1))) + ENNReal.ofReal Cs *
        ∫⁻ x, ENNReal.ofReal ‖𝒞.χ k x • h x‖ ∂Sobolev.boundaryMeasure Ω := by
    intro k
    refine (hZb k _ (hf1 k) (hfc k) (hfb k) (M k) (B k) (Λ k) (hM0 k) (hB0 k) (hM k) (hB k)
      (hΛ k)).trans ?_
    have hlip : ((𝒞.c k).lip : ℝ) ≤ ∑ k, ((𝒞.c k).lip : ℝ) :=
      Finset.single_le_sum (f := fun k => ((𝒞.c k).lip : ℝ)) (fun k _ => NNReal.coe_nonneg _)
        (Finset.mem_univ k)
    have hle : ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
        ENNReal.ofReal (1 + (𝒞.c k).lip) ≤ ENNReal.ofReal Cs := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hCs]
      have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have hKt : 0 ≤ layerConst (𝒞.c k) (𝒞.x₀ k) * (ν / (A + 1)) :=
      mul_nonneg (layerConst_nonneg _ _) ht.le
    have hX0 : 0 ≤ (M k + ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * B k) *
        (layerConst (𝒞.c k) (𝒞.x₀ k) * (ν / (A + 1))) :=
      mul_nonneg (add_nonneg (hM0 k) (by have := hB0 k; positivity)) hKt
    have hY0 : 0 ≤ Cs * (layerConst (𝒞.c k) (𝒞.x₀ k) * Λ k * (ν / (A + 1))) :=
      mul_nonneg hCs0 (mul_nonneg (mul_nonneg (layerConst_nonneg _ _) (NNReal.coe_nonneg _))
        ht.le)
    calc ENNReal.ofReal ((M k + ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * B k) *
          (layerConst (𝒞.c k) (𝒞.x₀ k) * (ν / (A + 1)))) +
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
          (ENNReal.ofReal (1 + (𝒞.c k).lip) *
            (∫⁻ x, ENNReal.ofReal ‖𝒞.χ k x • h x‖ ∂Sobolev.boundaryMeasure Ω +
              ENNReal.ofReal (layerConst (𝒞.c k) (𝒞.x₀ k) * Λ k * (ν / (A + 1)))))
        ≤ ENNReal.ofReal ((M k + ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * B k) *
          (layerConst (𝒞.c k) (𝒞.x₀ k) * (ν / (A + 1)))) +
        ENNReal.ofReal Cs *
            (∫⁻ x, ENNReal.ofReal ‖𝒞.χ k x • h x‖ ∂Sobolev.boundaryMeasure Ω +
              ENNReal.ofReal (layerConst (𝒞.c k) (𝒞.x₀ k) * Λ k * (ν / (A + 1)))) := by
          refine add_le_add_right ?_ _
          rw [← mul_assoc]
          gcongr
      _ = ENNReal.ofReal (a k * (ν / (A + 1))) + ENNReal.ofReal Cs *
          ∫⁻ x, ENNReal.ofReal ‖𝒞.χ k x • h x‖ ∂Sobolev.boundaryMeasure Ω := by
          rw [mul_add, ← ENNReal.ofReal_mul hCs0, ← add_assoc, add_right_comm,
            ← ENNReal.ofReal_add hX0 hY0]
          congr 2
          rw [ha k]
          ring
  have hbd := bdNorm_sum_le (Ω := Ω) (Finset.univ : Finset 𝒞.ι)
    (w := fun k x => Z k x • (𝒞.χ k x • h x)) fun k _ =>
      ((hT1 k).continuous.integrable_of_hasCompactSupport (hTc k)).restrict
  refine hbd.trans ?_
  have hAt : A * (ν / (A + 1)) ≤ ν := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc ∑ k, bdNorm Ω (fun x => Z k x • (𝒞.χ k x • h x))
      ≤ ∑ k, (ENNReal.ofReal (a k * (ν / (A + 1))) + ENNReal.ofReal Cs *
        ∫⁻ x, ENNReal.ofReal ‖𝒞.χ k x • h x‖ ∂Sobolev.boundaryMeasure Ω) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = ENNReal.ofReal (A * (ν / (A + 1))) + ENNReal.ofReal Cs *
        ∫⁻ x, ENNReal.ofReal ‖h x‖ ∂Sobolev.boundaryMeasure Ω := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hI,
          ← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (ha0 k) ht.le), ← Finset.sum_mul,
          ← hA]
    _ ≤ ENNReal.ofReal Cs * ∫⁻ x, ENNReal.ofReal ‖h x‖ ∂Sobolev.boundaryMeasure Ω +
        ENNReal.ofReal ν := by
        rw [add_comm]
        exact add_le_add_right (ENNReal.ofReal_le_ofReal hAt) _

end Lift

end

end AnalysisBase.BoundedVariation

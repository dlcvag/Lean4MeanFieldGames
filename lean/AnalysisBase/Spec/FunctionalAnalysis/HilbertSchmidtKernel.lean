/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: integral operators with square-integrable kernels

Definitions, with the lemmas the definition needs in order to elaborate. This file is part of the
trusted specification layer.

## Main definitions

* `AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator`: the continuous linear integral
  operator `Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ` of a kernel `K ∈ L²(μ × ν)` on `σ`-finite measure spaces,
  sending `f` to the class of `x ↦ ∫ y, K (x, y) * f y ∂ν` (Friedman 1982, Problem 4.4.9, p. 138,
  and Section 6.9, eq. (6.9.1), p. 237).
* `AnalysisBase.FunctionalAnalysis.hilbertSchmidtLinearMap`: the same operator as a linear map,
  before it is made continuous.

The lemmas `l2_norm_sq_eq_integral_norm_sq`, `memLp_two_conj`, `section_integrable_and_inner`,
`kernel_slice_memLp_ae`, `kernel_output_memLp_and_bound` and `hilbertSchmidtLinearMap_bound`
prove that the output of the operator is square integrable and bounded by `‖K‖ ‖f‖`, which the
definitions need.
-/

namespace AnalysisBase.FunctionalAnalysis

open scoped InnerProductSpace Topology ComplexConjugate ENNReal
open MeasureTheory Filter Set

lemma l2_norm_sq_eq_integral_norm_sq
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α} (u : Lp 𝕜 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : α → 𝕜) x‖ ^ 2 ∂μ := by
  have h1 : ((‖u‖ ^ 2 : ℝ) : 𝕜) = ⟪u, u⟫_𝕜 := by
    simp [RCLike.ofReal_pow]
  rw [L2.inner_def] at h1
  have h2 : (∫ x, ⟪(u : α → 𝕜) x, (u : α → 𝕜) x⟫_𝕜 ∂μ) =
      ((∫ x, ‖(u : α → 𝕜) x‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    rw [← integral_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [RCLike.ofReal_pow]
  rw [h2] at h1
  exact_mod_cast h1

lemma memLp_two_conj
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α}
    {g : α → 𝕜} (hg : MemLp g 2 μ) :
    MemLp (fun x => conj (g x)) 2 μ := by
  have h_meas : AEStronglyMeasurable (fun x => conj (g x)) μ :=
    RCLike.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm h_meas]
  have h_int : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  simpa only [RCLike.norm_conj] using h_int

lemma section_integrable_and_inner
    {Y 𝕜 : Type*} [MeasurableSpace Y] [RCLike 𝕜] {ν : Measure Y}
    {k : Y → 𝕜} (hk : MemLp k 2 ν) (f : Lp 𝕜 2 ν) :
    let k_conj := (memLp_two_conj hk).toLp (fun y => conj (k y))
    Integrable (fun y => k y * (f : Y → 𝕜) y) ν ∧
      ∫ y, k y * (f : Y → 𝕜) y ∂ν = ⟪k_conj, f⟫_𝕜 ∧
      ‖k_conj‖ ^ 2 = ∫ y, ‖k y‖ ^ 2 ∂ν := by
  intro k_conj
  have hk_coe := (memLp_two_conj hk).coeFn_toLp
  have h_ae : (fun y => ⟪(k_conj : Y → 𝕜) y, (f : Y → 𝕜) y⟫_𝕜) =ᵐ[ν]
      fun y => k y * (f : Y → 𝕜) y := by
    filter_upwards [hk_coe] with y hy
    rw [RCLike.inner_apply, hy, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have h_int : Integrable (fun y => k y * (f : Y → 𝕜) y) ν :=
    (L2.integrable_inner k_conj f).congr h_ae
  have h_eq : ∫ y, k y * (f : Y → 𝕜) y ∂ν = ⟪k_conj, f⟫_𝕜 := by
    rw [L2.inner_def]
    exact integral_congr_ae h_ae.symm
  have h_norm : ‖k_conj‖ ^ 2 = ∫ y, ‖k y‖ ^ 2 ∂ν := by
    rw [l2_norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hk_coe] with y hy
    rw [hy, RCLike.norm_conj]
  exact ⟨h_int, h_eq, h_norm⟩

lemma kernel_slice_memLp_ae
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => K (x, y)) 2 ν := by
  have hK_sq : Integrable (fun z : X × Y => ‖K z‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK
  filter_upwards [hK.aestronglyMeasurable.prodMk_left, hK_sq.prod_right_ae] with x hx_meas hx_int
  exact (memLp_two_iff_integrable_sq_norm hx_meas).mpr hx_int

lemma kernel_output_memLp_and_bound
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    MemLp (fun x => ∫ y, K (x, y) * (f : Y → 𝕜) y ∂ν) 2 μ ∧
      ∀ (hf_out : MemLp (fun x => ∫ y, K (x, y) * (f : Y → 𝕜) y ∂ν) 2 μ),
        ‖hf_out.toLp (fun x => ∫ y, K (x, y) * (f : Y → 𝕜) y ∂ν)‖ ≤ ‖hK.toLp K‖ * ‖f‖ := by
  have hK_sq : Integrable (fun z : X × Y => ‖K z‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK
  have hK_int_x : Integrable (fun x => ∫ y, ‖K (x, y)‖ ^ 2 ∂ν) μ := hK_sq.integral_prod_left
  have hK_norm_sq : ∫ x, (∫ y, ‖K (x, y)‖ ^ 2 ∂ν) ∂μ = ‖hK.toLp K‖ ^ 2 := by
    rw [← integral_prod _ hK_sq, l2_norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hK.coeFn_toLp] with z hz
    rw [hz]
  let F : X → 𝕜 := fun x => ∫ y, K (x, y) * (f : Y → 𝕜) y ∂ν
  have hF_meas : AEStronglyMeasurable F μ := by
    have hf_snd : AEStronglyMeasurable (fun z : X × Y => (f : Y → 𝕜) z.2) (μ.prod ν) :=
      (Lp.aestronglyMeasurable f).comp_snd
    exact (hK.aestronglyMeasurable.mul hf_snd).integral_prod_right'
  have hF_sq_bound : ∀ᵐ x ∂μ, ‖F x‖ ^ 2 ≤ ‖f‖ ^ 2 * ∫ y, ‖K (x, y)‖ ^ 2 ∂ν := by
    filter_upwards [kernel_slice_memLp_ae μ ν hK] with x hx
    obtain ⟨_, h_inner, h_kx_sq⟩ := section_integrable_and_inner hx f
    set k_conj := (memLp_two_conj hx).toLp (fun y => conj (K (x, y)))
    have h_cs : ‖F x‖ ≤ ‖k_conj‖ * ‖f‖ := by
      rw [show F x = ∫ y, K (x, y) * (f : Y → 𝕜) y ∂ν from rfl, h_inner]
      exact norm_inner_le_norm k_conj f
    calc
      ‖F x‖ ^ 2 ≤ (‖k_conj‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_cs 2
      _ = ‖f‖ ^ 2 * ‖k_conj‖ ^ 2 := by ring
      _ = ‖f‖ ^ 2 * ∫ y, ‖K (x, y)‖ ^ 2 ∂ν := by rw [h_kx_sq]
  have hF_memLp : MemLp F 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hF_meas]
    refine (hK_int_x.const_mul (‖f‖ ^ 2)).mono' (hF_meas.norm.pow 2) ?_
    filter_upwards [hF_sq_bound] with x hx
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx
  refine ⟨hF_memLp, fun hf_out => ?_⟩
  have h_sq : ‖hf_out.toLp F‖ ^ 2 ≤ (‖hK.toLp K‖ * ‖f‖) ^ 2 := by
    have h_lhs : ‖hf_out.toLp F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
      rw [l2_norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hf_out.coeFn_toLp] with x hx
      rw [hx]
    rw [h_lhs, mul_pow, mul_comm (‖hK.toLp K‖ ^ 2), ← hK_norm_sq, ← integral_const_mul]
    exact integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm hF_meas).mp hf_out)
      (hK_int_x.const_mul (‖f‖ ^ 2)) hF_sq_bound
  exact le_of_sq_le_sq h_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The integral operator of a square-integrable kernel `K` as a linear map
`Lp 𝕜 2 ν →ₗ[𝕜] Lp 𝕜 2 μ`, sending `f` to the class of `x ↦ ∫ y, K (x, y) * f y ∂ν`. -/
noncomputable def hilbertSchmidtLinearMap
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → 𝕜) (hK : MemLp K 2 (μ.prod ν)) :
    Lp 𝕜 2 ν →ₗ[𝕜] Lp 𝕜 2 μ where
  toFun f :=
    (kernel_output_memLp_and_bound μ ν hK f).1.toLp
      (fun x => ∫ y, K (x, y) * (f : Y → 𝕜) y ∂ν)
  map_add' f g := by
    rw [Lp.ext_iff]
    have hf_mem := (kernel_output_memLp_and_bound μ ν hK f).1
    have hg_mem := (kernel_output_memLp_and_bound μ ν hK g).1
    have hfg_mem := (kernel_output_memLp_and_bound μ ν hK (f + g)).1
    filter_upwards [hfg_mem.coeFn_toLp,
      Lp.coeFn_add (hf_mem.toLp _) (hg_mem.toLp _),
      hf_mem.coeFn_toLp, hg_mem.coeFn_toLp,
      kernel_slice_memLp_ae μ ν hK] with x hfg h_add hf hg hx
    obtain ⟨hf_int, _, _⟩ := section_integrable_and_inner hx f
    obtain ⟨hg_int, _, _⟩ := section_integrable_and_inner hx g
    rw [hfg, h_add, Pi.add_apply, hf, hg, ← integral_add hf_int hg_int]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy, Pi.add_apply, mul_add]
  map_smul' c f := by
    rw [Lp.ext_iff]
    have hf_mem := (kernel_output_memLp_and_bound μ ν hK f).1
    have hcf_mem := (kernel_output_memLp_and_bound μ ν hK (c • f)).1
    filter_upwards [hcf_mem.coeFn_toLp,
      Lp.coeFn_smul c (hf_mem.toLp _),
      hf_mem.coeFn_toLp] with x hcf h_smul hf
    simp only [RingHom.id_apply]
    rw [hcf, h_smul, Pi.smul_apply, hf, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm]

lemma hilbertSchmidtLinearMap_bound
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → 𝕜) (hK : MemLp K 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    ‖hilbertSchmidtLinearMap μ ν K hK f‖ ≤ ‖hK.toLp K‖ * ‖f‖ :=
  (kernel_output_memLp_and_bound μ ν hK f).2 (kernel_output_memLp_and_bound μ ν hK f).1

/-- **Friedman Problem 4.4.9 (p. 138) and Section 6.9, eq. (6.9.1) (p. 237)**
(`Hilbert-Schmidt-Integral-Operator`):
The continuous linear integral operator `Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ` associated with a
square-integrable kernel `K : X × Y → 𝕜` (`MemLp K 2 (μ.prod ν)`) on a product of `σ`-finite
measure spaces `(X, μ)` and `(Y, ν)`, sending `f ∈ L²(ν)` to the `L²(μ)` class of
`x ↦ ∫ y, K (x, y) * f y ∂ν`. -/
noncomputable def hilbertSchmidtOperator
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → 𝕜) (hK : MemLp K 2 (μ.prod ν)) :
    Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ :=
  (hilbertSchmidtLinearMap μ ν K hK).mkContinuous ‖hK.toLp K‖
    (hilbertSchmidtLinearMap_bound μ ν K hK)

end AnalysisBase.FunctionalAnalysis

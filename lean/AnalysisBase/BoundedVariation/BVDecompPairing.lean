/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# The data of a `BV_loc` function: structure measure, decomposition, pairing

Evans–Gariepy, revised edition, Section 5.1 (Theorem 5.1, p. 194, and the notation of p. 257),
used in the proof of Theorem 6.1 (pp. 258–260).

`BVDecomp f μ σ g N` bundles the hypotheses of the statements of `BVDifferentiability`: `σ μ` is
the derivative measure of `f` (structure theorem, `bvLoc_structure`), `N` is a Lebesgue-null
Borel set carrying the singular part, and `g` is the density of the absolutely continuous part
(`bvLoc_lebesgue_decomposition`), so that `σ μ = ℒⁿ g + σ (μ restricted to N)`.

## Main results

* `BVDecomp.restrict_compl_eq`: `μ` restricted to `Nᶜ` is `‖g‖ ℒⁿ` (since `|σ| = 1`).
* `BVDecomp.integral_inner_eq`: the pairing `∫ ψ · σ dμ = ∫ ψ · g dx + ∫_N ψ · σ dμ` for a
  continuous `ψ` with compact support.

This is the "pairing lemma" that the printed proof uses silently on p. 259 when it splits
`∫ φ(z/s) z · d[Df]` into the parts on `ℒⁿ` and on `[Df]_s`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

/-- The hypotheses of Theorem 6.1 on `f`, `μ`, `σ`, `g`, `N`: the conclusions of the structure
theorem and of the Lebesgue decomposition (`U = ℝⁿ`), and local integrability of `f`. -/
structure BVDecomp {d : ℕ} (f : E d → ℝ) (μ : Measure (E d)) (σ g : E d → E d)
    (N : Set (E d)) : Prop where
  hfloc : LocallyIntegrable f volume
  hμK : ∀ K : Set (E d), IsCompact K → μ K < ⊤
  hσm : AEStronglyMeasurable σ μ
  hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1
  hrep : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ
  hN : MeasurableSet N
  hN0 : volume N = 0
  hac : μ.restrict Nᶜ ≪ volume
  hg : LocallyIntegrable g volume
  hdec : ∀ K : Set (E d), IsCompact K → ∀ A : Set (E d), MeasurableSet A → A ⊆ K →
    (∫ x in A ∩ Nᶜ, σ x ∂μ) = ∫ x in A, g x

section

variable {d : ℕ} {f : E d → ℝ} {μ : Measure (E d)} {σ g : E d → E d} {N : Set (E d)}

theorem BVDecomp.isFiniteMeasureOnCompacts (h : BVDecomp f μ σ g N) :
    IsFiniteMeasureOnCompacts μ := ⟨h.hμK⟩

/-- On a compact set, `ρ σ = g` almost everywhere, where `ρ` is the density of `μ⌞Nᶜ`, and
`‖g‖ = ρ` almost everywhere. -/
theorem BVDecomp.density_data (h : BVDecomp f μ σ g N) :
    ∃ ρ : E d → ℝ≥0∞, Measurable ρ ∧ μ.restrict Nᶜ = volume.withDensity ρ ∧
      (∀ᵐ x, ρ x < ⊤) ∧ ∃ σ' : E d → E d, MeasureTheory.StronglyMeasurable σ' ∧
        σ =ᵐ[μ] σ' ∧ (∀ᵐ x ∂μ.restrict Nᶜ, ‖σ' x‖ = 1) ∧
        (∀ᵐ x, g x = (ρ x).toReal • σ' x) := by
  have := h.isFiniteMeasureOnCompacts
  set ν : Measure (E d) := μ.restrict Nᶜ with hν
  have : IsLocallyFiniteMeasure ν := by infer_instance
  set ρ := ν.rnDeriv volume with hρ
  have hρν : volume.withDensity ρ = ν := Measure.withDensity_rnDeriv_eq ν volume h.hac
  have hρm : Measurable ρ := Measure.measurable_rnDeriv ν volume
  have hρlt : ∀ᵐ x, ρ x < ⊤ := Measure.rnDeriv_lt_top ν volume
  set σ' := h.hσm.mk σ with hσ'
  have hσσ' : σ =ᵐ[μ] σ' := h.hσm.ae_eq_mk
  have hσ'ν : ∀ᵐ x ∂ν, ‖σ' x‖ = 1 := by
    have : ∀ᵐ x ∂μ, ‖σ' x‖ = 1 := by
      filter_upwards [hσσ', h.hσ] with x hx1 hx2 using by rw [← hx1]; exact hx2
    exact ae_restrict_of_ae this
  refine ⟨ρ, hρm, hρν.symm, hρlt, σ', h.hσm.stronglyMeasurable_mk, hσσ', hσ'ν, ?_⟩
  -- the identity `g = ρ σ'` on each ball
  have key : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (closedBall (0 : E d) n)),
      (ρ x).toReal • σ' x = g x := by
    intro n
    set K := closedBall (0 : E d) n with hK
    have hKc : IsCompact K := isCompact_closedBall _ _
    have hfin : volume.restrict K K < ⊤ := by simp [hKc.measure_lt_top]
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    -- integrability of `σ'` on subsets of `K` with respect to `ν`
    have hint : ∀ A : Set (E d), MeasurableSet A → A ⊆ K →
        Integrable σ' (ν.restrict A) := by
      intro A hA hAK
      have : IsFiniteMeasure (ν.restrict A) := ⟨by
        rw [Measure.restrict_apply_univ]
        calc ν A ≤ μ A := by rw [hν]; exact Measure.restrict_apply_le _ _
          _ ≤ μ K := measure_mono hAK
          _ < ⊤ := h.hμK K hKc⟩
      refine Integrable.of_bound h.hσm.stronglyMeasurable_mk.aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_of_ae hσ'ν] with x hx using hx.le
    have hρint : ∀ A : Set (E d), MeasurableSet A → A ⊆ K →
        Integrable (fun x => (ρ x).toReal • σ' x) (volume.restrict A) := by
      intro A hA hAK
      have := hint A hA hAK
      rw [← hρν, restrict_withDensity hA] at this
      exact (integrable_withDensity_iff_integrable_smul' hρm
        (ae_restrict_of_ae hρlt)).1 this
    have hgint : ∀ A : Set (E d), MeasurableSet A → A ⊆ K → Integrable g (volume.restrict A) :=
      fun A hA hAK => (h.hg.integrableOn_isCompact (hKc)).mono_set hAK
    have heq : ∀ A : Set (E d), MeasurableSet A → A ⊆ K →
        ∫ x in A, (ρ x).toReal • σ' x = ∫ x in A, g x := by
      intro A hA hAK
      rw [← h.hdec K hKc A hA hAK]
      have hrs : ν.restrict A = μ.restrict (A ∩ Nᶜ) := Measure.restrict_restrict hA
      have h1 : ∫ x in A ∩ Nᶜ, σ x ∂μ = ∫ x, σ' x ∂(ν.restrict A) := by
        rw [hrs]; exact integral_congr_ae (ae_restrict_of_ae hσσ')
      have h2 : ν.restrict A = (volume.restrict A).withDensity ρ := by
        rw [← hρν, restrict_withDensity hA]
      rw [h1, h2, integral_withDensity_eq_integral_toReal_smul hρm (ae_restrict_of_ae hρlt)]
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := volume.restrict K)
      (fun s hs _ => ?_) (fun s hs _ => ?_) (fun s hs _ => ?_)
    · have := hρint (s ∩ K) (hs.inter hKc.measurableSet) inter_subset_right
      rw [IntegrableOn, Measure.restrict_restrict hs]; exact this
    · have := hgint (s ∩ K) (hs.inter hKc.measurableSet) inter_subset_right
      rw [IntegrableOn, Measure.restrict_restrict hs]; exact this
    · rw [Measure.restrict_restrict hs]
      exact heq (s ∩ K) (hs.inter hKc.measurableSet) inter_subset_right
  have key' : ∀ᵐ x, ∀ n : ℕ, x ∈ closedBall (0 : E d) n → (ρ x).toReal • σ' x = g x := by
    rw [ae_all_iff]
    intro n
    exact (ae_restrict_iff' measurableSet_closedBall).1 (key n)
  filter_upwards [key'] with x hx
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  exact (hx n (by simpa using hn)).symm

/-- `μ` restricted to `Nᶜ` is `‖g‖ ℒⁿ`: the density of `μ⌞Nᶜ` is the norm of the density of
`σ μ⌞Nᶜ`, because `|σ| = 1`. -/
theorem BVDecomp.restrict_compl_eq (h : BVDecomp f μ σ g N) :
    μ.restrict Nᶜ = volume.withDensity (fun x => ‖g x‖ₑ) := by
  obtain ⟨ρ, hρm, hρ, hρlt, σ', hσ'm, hσσ', hσ'ν, hg⟩ := h.density_data
  rw [hρ] at hσ'ν ⊢
  rw [ae_withDensity_iff hρm] at hσ'ν
  refine withDensity_congr_ae ?_
  filter_upwards [hσ'ν, hρlt, hg] with x h1 h2 h3
  by_cases h0 : ρ x = 0
  · rw [h3, h0]; simp
  · have h4 := h1 h0
    rw [h3]
    have h5 : ‖σ' x‖ₑ = 1 := by rw [← ofReal_norm, h4]; simp
    rw [enorm_smul, h5, mul_one, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal h2.ne]

/-- The pairing of `σ μ` with a continuous field with compact support splits into the part on
`ℒⁿ`, with density `g`, and the part on the null set `N`. -/
theorem BVDecomp.integral_inner_eq (h : BVDecomp f μ σ g N) {ψ : E d → E d}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    (∫ x, inner ℝ (ψ x) (σ x) ∂μ) =
      (∫ x, inner ℝ (ψ x) (g x)) + ∫ x in N, inner ℝ (ψ x) (σ x) ∂μ := by
  obtain ⟨ρ, hρm, hρ, hρlt, σ', hσ'm, hσσ', hσ'ν, hg⟩ := h.density_data
  have hKc : IsCompact (tsupport ψ) := hψc
  have hint : Integrable (fun x => inner ℝ (ψ x) (σ x)) μ := by
    have hmeas : AEStronglyMeasurable (fun x => inner ℝ (ψ x) (σ x)) μ :=
      hψ.aestronglyMeasurable.inner h.hσm
    obtain ⟨C, hC⟩ := hψc.exists_bound_of_continuous hψ
    have hK : μ (tsupport ψ) < ⊤ := h.hμK _ hKc
    have h1 : IntegrableOn (fun x => inner ℝ (ψ x) (σ x)) (tsupport ψ) μ := by
      refine IntegrableOn.of_bound hK (hmeas.restrict) C ?_
      filter_upwards [ae_restrict_of_ae h.hσ] with x hx
      calc ‖inner ℝ (ψ x) (σ x)‖ ≤ ‖ψ x‖ * ‖σ x‖ := norm_inner_le_norm _ _
        _ ≤ C := by rw [hx, mul_one]; exact hC x
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
    intro x hx
    by_contra hxs
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hxs])
  rw [← integral_add_compl h.hN hint, add_comm]
  congr 1
  have e1 : ∫ x in Nᶜ, inner ℝ (ψ x) (σ x) ∂μ =
      ∫ x, inner ℝ (ψ x) (σ' x) ∂(μ.restrict Nᶜ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hσσ'] with x hx
    rw [hx]
  rw [e1, hρ, integral_withDensity_eq_integral_toReal_smul hρm hρlt]
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [hx, real_inner_smul_right, smul_eq_mul, mul_comm]

/-- A function in `BV_loc(ℝⁿ)` is locally integrable. -/
theorem locallyIntegrable_of_bvLoc (hf : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) →
    MemBV V f) : LocallyIntegrable f volume := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x one_pos, (hf _ isOpen_ball ?_).1⟩
  exact (isCompact_closedBall x 1).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall

/-- Build the data from the hypotheses of the statements of `BVDifferentiability`. -/
theorem BVDecomp.of_bvLoc
    (hf : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → MemBV V f)
    (hμK : ∀ K : Set (E d), IsCompact K → μ K < ⊤)
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hrep : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)
    (hN : MeasurableSet N) (hN0 : volume N = 0) (hac : μ.restrict Nᶜ ≪ volume)
    (hg : LocallyIntegrable g volume)
    (hdec : ∀ K : Set (E d), IsCompact K → ∀ A : Set (E d), MeasurableSet A → A ⊆ K →
      (∫ x in A ∩ Nᶜ, σ x ∂μ) = ∫ x in A, g x) : BVDecomp f μ σ g N :=
  ⟨locallyIntegrable_of_bvLoc hf, hμK, hσm, hσ, hrep, hN, hN0, hac, hg, hdec⟩

end

end AnalysisBase.BoundedVariation

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalIStableVI
import Papers.GomesUcer2026.LimitFour
import Papers.GomesUcer2026.MaximalCrossZeroFinal

/-!
# The four bounds in the limit of `strong-ae-stable`

Gomes and Üçer, Lemma `strong-ae-stable` (`main.tex` 3095-3096): `(u_t)^- ∈ L^{β'}`
(`integrability.further.ut`) and the shift bound `integrability.further.mdu` hold for `u_∞`.

* `nonneg_of_limit_tests`: if `τ_n + N_n dz ≥ 0` as signed measures, `τ_n → σ` and `N_n → N` against
  `C¹` tests, then `σ + N dz ≥ 0` (the paper's "`du_t + g dxdt` is nonnegative").
* `shift_bound_of_truncated`: the passage `N → ∞` of the truncated weights `min(m, N)`.
* `StableLimit.fourBounds`: `FourBounds` for `(m, h, σ)`. For `s ∈ [0,T]` the shift bound is the
  weak lower semicontinuity of the weighted energy (`truncated_energy_le`) applied to the uniform
  bound `mDu_shift_Icc` of the elements `u_n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGluing
open AnalysisBase.Sobolev.CylinderTranslation
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Domination

variable {d : ℕ} {T : ℝ}

/-- **Nonnegativity in the limit of time measures** (generalizes `time_domination_of_limit` to
measures with a singular part). -/
theorem nonneg_of_limit_tests (hT : 0 < T) (σ : SignedMeasure (Q d))
    (hσs : σ.variation (openCylinder d T)ᶜ = 0)
    (hσint : ∀ φ : C1PeriodicTest d, φ.InteriorTime T → σ.Integrable φ.toCylinder)
    (N : Q d → ℝ) (hN : Integrable N (cylinderMeasure d T))
    (τ : ℕ → SignedMeasure (Q d)) (Nn : ℕ → Q d → ℝ)
    (hNn : ∀ n, Integrable (Nn n) (cylinderMeasure d T))
    (hτint : ∀ n, ∀ φ : C1PeriodicTest d, φ.InteriorTime T → (τ n).Integrable φ.toCylinder)
    (hnonneg : ∀ n, 0 ≤ τ n + (cylinderMeasure d T).withDensityᵥ (Nn n))
    (h1 : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      Tendsto (fun n => ∫ᵛ z, φ.toCylinder z ∂•(τ n)) atTop (𝓝 (∫ᵛ z, φ.toCylinder z ∂•σ)))
    (h2 : ∀ φ : C1PeriodicTest d,
      Tendsto (fun n => ∫ z, Nn n z * φ.toCylinder z ∂cylinderMeasure d T) atTop
        (𝓝 (∫ z, N z * φ.toCylinder z ∂cylinderMeasure d T))) :
    0 ≤ σ + (cylinderMeasure d T).withDensityᵥ N := by
  set μ := cylinderMeasure d T with hμ
  have hsupp : (σ + μ.withDensityᵥ N).variation (openCylinder d T)ᶜ = 0 := by
    have h0 : (μ.withDensityᵥ N).variation (openCylinder d T)ᶜ = 0 := by
      have hm : MeasurableSet (openCylinder d T)ᶜ :=
        (measurableSet_Ioo.prod MeasurableSet.univ).compl
      rw [Measure.variation_withDensityᵥ hN, withDensity_apply _ hm,
        Measure.restrict_eq_zero.mpr (cylinderMeasure_compl_openCylinder d T)]
      simp
    have := VectorMeasure.variation_add_le (μ := σ) (ν := μ.withDensityᵥ N)
    have h3 := this (openCylinder d T)ᶜ
    rw [Measure.coe_add, Pi.add_apply, hσs, h0, add_zero] at h3
    exact nonpos_iff_eq_zero.mp h3
  refine AnalysisBase.Sobolev.CylinderPositivity.signedMeasure_nonneg_of_test_nonneg hT _ hsupp
    (fun φ hφ hφ0 => ?_)
  obtain ⟨Cφ, hCφ⟩ := exists_ae_bound_of_memLp_top (φ.toCylinder_memLp_top T)
  have hφm := (φ.toCylinder_memLp_top T).aestronglyMeasurable
  have hNi : (μ.withDensityᵥ N).Integrable φ.toCylinder :=
    integrable_withDensityᵥ_bounded hN hφm hCφ
  rw [VectorMeasure.integral_add_vectorMeasure (hσint φ hφ) hNi,
    integral_withDensityᵥ_bounded hN hφm hCφ]
  have hc : (∫ z, φ.toCylinder z * N z ∂μ) = ∫ z, N z * φ.toCylinder z ∂μ :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [hc]
  have hlim := (h1 φ hφ).add (h2 φ)
  refine ge_of_tendsto' hlim (fun n => ?_)
  have hNni : (μ.withDensityᵥ (Nn n)).Integrable φ.toCylinder :=
    integrable_withDensityᵥ_bounded (hNn n) hφm hCφ
  have hpos := integral_nonneg_of_nonneg_signed _ (hnonneg n) hφ0
  rw [VectorMeasure.integral_add_vectorMeasure (hτint n φ hφ) hNni,
    integral_withDensityᵥ_bounded (hNn n) hφm hCφ] at hpos
  have hc' : (∫ z, φ.toCylinder z * Nn n z ∂μ) = ∫ z, Nn n z * φ.toCylinder z ∂μ :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [hc'] at hpos
  exact hpos

end Domination

section Truncation

variable {d : ℕ} {T α : ℝ} {s : ℝ}

/-- The passage `N → ∞` in the truncated weights `min(m, N)` (monotone convergence). -/
theorem shift_bound_of_truncated (hα0 : 0 < α) (hs0 : 0 ≤ s) (y : UnitAddTorus (Fin d))
    {m : Q d → ℝ} (hmm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {h : Q d → E d}
    (hh : AEStronglyMeasurable h (cylinderMeasure d T)) {C : ℝ} (hC : 0 ≤ C)
    (step2 : ∀ N : ℕ,
      (∫ z, min (m z) N * ‖h (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ C ∧
      Integrable (fun z => min (m z) N * ‖h (z.1 + s, z.2 + y)‖ ^ α)
        (cylinderMeasure d (T - s))) :
    Integrable (fun z => m z * ‖h (z.1 + s, z.2 + y)‖ ^ α) (cylinderMeasure d (T - s)) ∧
      (∫ z, m z * ‖h (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ C := by
  classical
  set μs := cylinderMeasure d (T - s) with hμs
  set Fv : Q d → ℝ := fun z => ‖h (z.1 + s, z.2 + y)‖ ^ α with hFv
  have hFv0 : ∀ z, 0 ≤ Fv z := fun z => by positivity
  have hmeasFv : AEStronglyMeasurable Fv μs :=
    ((aestronglyMeasurable_shifted hs0 y hh).norm.aemeasurable.pow_const α).aestronglyMeasurable
  have hmeasM : AEStronglyMeasurable m μs := hmm.mono_measure (cylinderMeasure_sub_le hs0)
  have hm0' : ∀ᵐ z ∂μs, 0 ≤ m z := (ae_mono (cylinderMeasure_sub_le hs0)) hm0
  have hfin : ∀ N : ℕ, (∫⁻ z, ENNReal.ofReal (min (m z) N * Fv z) ∂μs) ≤ ENNReal.ofReal C := by
    intro N
    obtain ⟨h1, h2⟩ := step2 N
    rw [← ofReal_integral_eq_lintegral_ofReal h2]
    · exact ENNReal.ofReal_le_ofReal h1
    · filter_upwards [hm0'] with z hz
      exact mul_nonneg (le_min hz (Nat.cast_nonneg N)) (hFv0 z)
  have hsup : (∫⁻ z, ENNReal.ofReal (m z * Fv z) ∂μs) ≤ ENNReal.ofReal C := by
    have hae : ∀ᵐ z ∂μs, ENNReal.ofReal (m z * Fv z) =
        ⨆ N : ℕ, ENNReal.ofReal (min (m z) N * Fv z) := by
      filter_upwards [hm0'] with z hz
      refine le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (hFv0 z)))
      obtain ⟨N, hN⟩ := exists_nat_ge (m z)
      refine le_iSup_of_le N (le_of_eq ?_)
      rw [min_eq_left hN]
    rw [lintegral_congr_ae hae, lintegral_iSup']
    · exact iSup_le hfin
    · intro N
      exact (((hmeasM.aemeasurable.min aemeasurable_const).mul
        hmeasFv.aemeasurable).ennreal_ofReal)
    · refine Eventually.of_forall fun z N N' hNN' => ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min le_rfl (Nat.cast_le.2 hNN')) (hFv0 z))
  have hmeas : AEStronglyMeasurable (fun z => m z * Fv z) μs := hmeasM.mul hmeasFv
  have hnn : 0 ≤ᵐ[μs] fun z => m z * Fv z := by
    filter_upwards [hm0'] with z hz
    exact mul_nonneg hz (hFv0 z)
  have hI : Integrable (fun z => m z * Fv z) μs := by
    refine ⟨hmeas, ?_⟩
    have : (∫⁻ z, ‖m z * Fv z‖ₑ ∂μs) = ∫⁻ z, ENNReal.ofReal (m z * Fv z) ∂μs := by
      refine lintegral_congr_ae ?_
      filter_upwards [hnn] with z hz
      rw [Real.enorm_of_nonneg hz]
    rw [hasFiniteIntegral_iff_enorm, this]
    exact lt_of_le_of_lt hsup ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
  rwa [ENNReal.toReal_ofReal hC] at this

end Truncation

section Main

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  {D : Data d T α β b g} {m : Q d → ℝ} {S : StableSeq D m} {w : Q d → ℝ}
  [Fact (1 ≤ ENNReal.ofReal α)]

include S in
/-- `(u_t)^- ∈ L^{β'}` for the limit (`integrability.further.ut`, `main.tex` 3095): `σ + W dz ≥ 0`
by the same inequality for the `τ_n`, then the density of the negative Jordan part. -/
theorem StableLimit.negPart (L : StableLimit S w) :
    ∃ n : Q d → ℝ, (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ n z) ∧
      MemLp n (ENNReal.ofReal (bp β)) (cylinderMeasure d T) ∧
      L.σ.toJordanDecomposition.negPart =
        (cylinderMeasure d T).withDensity (fun z => ENNReal.ofReal (n z)) := by
  set μ := cylinderMeasure d T with hμ
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact (bp_gt_one D.hβ).le
  set W : Q d → ℝ := fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z) with hWdef
  obtain ⟨hWi, hW0⟩ := majorant_integrable D S.hm S.hm0
  have hWL : MemLp W (ENNReal.ofReal (bp β)) μ :=
    ((memLp_pow_of_memLp D.hβ S.hm).add D.potential).const_mul D.C
  have hdom : ∀ n, -(S.τ n) ≤ μ.withDensityᵥ W := fun n => by
    refine neg_le_withDensityᵥ_of_sing (S.τ n) hWi (S.sol n).hj_singular_nonneg ?_
    filter_upwards [neg_rnDeriv_le D S.hm0 (S.sol n).hj_le, S.hm0] with z h1 h2
    have h6 : ‖m z‖ = m z := by rw [Real.norm_eq_abs, abs_of_nonneg h2]
    simp only [hWdef, h6]
    exact h1
  have hnonneg : ∀ n, 0 ≤ S.τ (L.k n) + μ.withDensityᵥ W := fun n => by
    rw [VectorMeasure.le_iff]
    intro A hA
    have := (VectorMeasure.le_iff.1 (hdom (L.k n))) A hA
    simp only [VectorMeasure.coe_zero, Pi.zero_apply, VectorMeasure.coe_add, Pi.add_apply,
      VectorMeasure.coe_neg, Pi.neg_apply] at this ⊢
    linarith
  have hσ0 : 0 ≤ L.σ + μ.withDensityᵥ W :=
    nonneg_of_limit_tests D.hT L.σ L.bv.2.2.2.1
      (fun φ hφ => (L.bv.2.2.2.2.1 φ hφ).1) W hWi (fun n => S.τ (L.k n)) (fun _ => W)
      (fun _ => hWi) (fun n φ hφ => ((S.sol (L.k n)).value_bv.2.2.2.2.1 φ hφ).1) hnonneg
      L.time_tests (fun φ => tendsto_const_nhds)
  have hdomσ : -L.σ ≤ μ.withDensityᵥ W := by
    rw [VectorMeasure.le_iff]
    intro A hA
    have := (VectorMeasure.le_iff.1 hσ0) A hA
    simp only [VectorMeasure.coe_zero, Pi.zero_apply, VectorMeasure.coe_add, Pi.add_apply]
      at this
    simp only [VectorMeasure.coe_neg, Pi.neg_apply]
    linarith
  obtain ⟨h, hh, hmem, hpos⟩ := positive_density_of_domination hq1 (-L.σ) W hWL hW0 hdomσ
  refine ⟨h, hh.mono fun z hz => hz.1, hmem, ?_⟩
  rw [SignedMeasure.toJordanDecomposition_neg] at hpos
  rw [← JordanDecomposition.neg_posPart]
  exact hpos

include S in
/-- **The four bounds for the limit** (`main.tex` 3095-3096). -/
theorem StableLimit.fourBounds (hRem : RemedyBound D) (hF : HighestOrderFree D)
    (L : StableLimit S w) : FourBounds T α β m (L.h : Q d → E d) L.σ := by
  obtain ⟨C₁, hC₁, hmain⟩ := mDu_shift_Icc D hRem hF S.hm
  set μ := cylinderMeasure d T with hμ
  set A0 : ℝ := ∫ x, max (-(S.a 0 x)) 0 ∂torusMeasure d with hA0
  have hA00 : 0 ≤ A0 := integral_nonneg fun x => le_max_right _ _
  set Cs : ℝ := C₁ + C₁ * A0 with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨S.hm, Lp.memLp L.h, L.negPart, Cs, hCs0, fun s hs y => ?_⟩
  have hα0 : 0 < α := by linarith [D.hα]
  have hmm : AEStronglyMeasurable m μ := S.hm.aestronglyMeasurable
  have hhm : AEStronglyMeasurable (L.h : Q d → E d) μ := Lp.aestronglyMeasurable L.h
  -- the truncated bounds for `s ∈ [0,T]`
  have step : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : UnitAddTorus (Fin d), ∀ N : ℕ,
      (∫ z, min (m z) N * ‖L.h (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ Cs ∧
      Integrable (fun z => min (m z) N * ‖L.h (z.1 + s, z.2 + y)‖ ^ α)
        (cylinderMeasure d (T - s)) := by
    intro s hs y N
    have hs0 : 0 ≤ s := hs.1
    refine truncated_energy_le D.hα hs0 y (fun n => S.gL (L.k n)) L.h L.grad_weak hmm S.hm0 N
      (fun n => ?_)
    have hae : ∀ᵐ z ∂cylinderMeasure d (T - s),
        S.gL (L.k n) (z.1 + s, z.2 + y) = S.gr (L.k n) (z.1 + s, z.2 + y) :=
      ae_shifted D hs0 y (S.gL_ae (L.k n))
    have hm0' : ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ m z :=
      (ae_mono (cylinderMeasure_sub_le hs0)) S.hm0
    obtain ⟨hI, -⟩ := ((S.four (L.k n)).2.2.2.choose_spec.2 s hs y)
    have hmain' := hmain _ _ _ _ _ (S.sol (L.k n)) (S.four (L.k n)) (S.fifth (L.k n)) s hs y
    have hneg : (∫ x, max (-(S.a (L.k n) x)) 0 ∂torusMeasure d) ≤ A0 :=
      integral_negPart_mono (S.sol 0).traces (S.sol (L.k n)).traces
        (Eventually.of_forall fun z => S.mono z (Nat.zero_le _))
    calc (∫ z, min (m z) N * ‖S.gL (L.k n) (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s))
        = ∫ z, min (m z) N * ‖S.gr (L.k n) (z.1 + s, z.2 + y)‖ ^ α
          ∂cylinderMeasure d (T - s) := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with z hz
          rw [hz]
      _ ≤ ∫ z, m z * ‖S.gr (L.k n) (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s) := by
          refine integral_mono_of_nonneg ?_ hI ?_
          · filter_upwards [hm0'] with z hz
            exact mul_nonneg (le_min hz (Nat.cast_nonneg N)) (by positivity)
          · filter_upwards [hm0'] with z hz
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ Cs := by
          refine hmain'.trans ?_
          rw [hCs]
          nlinarith [hneg]
  exact shift_bound_of_truncated hα0 hs.1 y hmm S.hm0 hhm hCs0 (step s hs y)

end Main


end

end Papers.GomesUcer2026

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedClosedness
import Papers.AshrafyanGomes2026.RelaxedRepresent
import Papers.AshrafyanGomes2026.RelaxedEnergy
import Papers.AshrafyanGomes2026.RecoveryAux
import Papers.AshrafyanGomes2026.RecoveryDensity

/-!
# Theorem 5.5: the density of `TD²ψ_k` and its `L¹` bound

See `RecoveryDensity`. The statement is `density_of_bound`.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

variable {Ω : Set (ℝ × ℝ)}

theorem chi_mono (E : Exh Ω) {M M' : ℕ} (h : M ≤ M') (x : ℝ × ℝ) : E.χ M x ≤ E.χ M' x := by
  induction M', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (E.mono m x)

/-- **`TD²ψ'` is a density, in `L¹`, with the energy bound.** -/
theorem density_of_bound (hΩ : IsOpen Ω) (E : Exh Ω) {ψ' : ℝ × ℝ → ℝ} (hψ' : MemW11 Ω ψ')
    (loc : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → ∃ W : Set (ℝ × ℝ), IsOpen W ∧ K ⊆ W ∧
      ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ W, ψ' x = F x)
    {B : ℝ} (hB : ∀ Φ₁ Φ₂ : ℝ × ℝ → ℝ, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      (∀ p, Φ₁ p ^ 2 + Φ₂ p ^ 2 ≤ 1) → TD2Pairing Ω ψ' Φ₁ Φ₂ ≤ B) :
    ∃ g₁ g₂ : ℝ × ℝ → ℝ, HasTD2Density Ω ψ' g₁ g₂ ∧
      ∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2) ≤ B := by
  classical
  have hB0 : 0 ≤ B := by
    have := hB (fun _ => 0) (fun _ => 0) isTestFn_zero isTestFn_zero (fun p => by simp)
    simpa [TD2Pairing_zero] using this
  have hvar : TD2Variation Ω ψ' ≤ ENNReal.ofReal B := by
    refine iSup_le fun Φ₁ => iSup_le fun Φ₂ => iSup_le fun h1 => iSup_le fun h2 =>
      iSup_le fun hn => ENNReal.ofReal_le_ofReal (hB Φ₁ Φ₂ h1 h2 hn)
  have hfin : TD2Variation Ω ψ' < ⊤ := hvar.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨μ, hμ⟩ := ((representsTD2_iff hΩ hψ').1.1 hfin)
  have hμv : μ.variation univ = TD2Variation Ω ψ' := (representsTD2_iff hΩ hψ').2.1 μ hμ
  -- the classical density
  set g₁ : ℝ × ℝ → ℝ := fun p => 2 * dx (dy ψ') p with hg₁
  set g₂ : ℝ × ℝ → ℝ := fun p => dx (dx ψ') p - dy (dy ψ') p with hg₂
  have hlocg : ∀ {K : Set (ℝ × ℝ)}, IsCompact K → K ⊆ Ω → ∃ W : Set (ℝ × ℝ), IsOpen W ∧ K ⊆ W ∧
      ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x ∈ W, ψ' x = F x) ∧
        ∀ x ∈ W, g₁ x = 2 * dx (dy F) x ∧ g₂ x = dx (dx F) x - dy (dy F) x := by
    intro K hK hKΩ
    obtain ⟨W, hWo, hKW, F, hF, hψF⟩ := loc K hK hKΩ
    refine ⟨W, hWo, hKW, F, hF, hψF, fun x hx => ?_⟩
    obtain ⟨-, -, a, b, c⟩ := dx_dy_congr_on hWo hψF x hx
    simp [hg₁, hg₂, a, b, c]
  have hcont : ContinuousOn g₁ Ω ∧ ContinuousOn g₂ Ω := by
    have key : ∀ x ∈ Ω, ContinuousAt g₁ x ∧ ContinuousAt g₂ x := by
      intro x hx
      obtain ⟨W, hWo, hKW, F, hF, -, hg⟩ := hlocg (isCompact_singleton (x := x))
        (singleton_subset_iff.mpr hx)
      have hxW : x ∈ W := hKW rfl
      have e1 : g₁ =ᶠ[nhds x] fun y => 2 * dx (dy F) y :=
        Filter.mem_of_superset (hWo.mem_nhds hxW) fun y hy => (hg y hy).1
      have e2 : g₂ =ᶠ[nhds x] fun y => dx (dx F) y - dy (dy F) y :=
        Filter.mem_of_superset (hWo.mem_nhds hxW) fun y hy => (hg y hy).2
      refine ⟨ContinuousAt.congr ?_ e1.symm, ContinuousAt.congr ?_ e2.symm⟩
      · exact (continuous_const.mul (contDiff_dx (contDiff_dy hF)).continuous).continuousAt
      · exact ((contDiff_dx (contDiff_dx hF)).continuous.sub
          (contDiff_dy (contDiff_dy hF)).continuous).continuousAt
    exact ⟨fun x hx => (key x hx).1.continuousWithinAt, fun x hx => (key x hx).2.continuousWithinAt⟩
  -- the pairing is the integral of the classical density
  have hpair : ∀ Φ₁ Φ₂ : ℝ × ℝ → ℝ, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      TD2Pairing Ω ψ' Φ₁ Φ₂ = ∫ p in Ω, (g₁ p * Φ₁ p + g₂ p * Φ₂ p) := by
    intro Φ₁ Φ₂ h1 h2
    have hK : IsCompact (tsupport Φ₁ ∪ tsupport Φ₂) := h1.2.1.union h2.2.1
    have hKΩ : tsupport Φ₁ ∪ tsupport Φ₂ ⊆ Ω := union_subset h1.2.2 h2.2.2
    obtain ⟨W, hWo, hKW, F, hF, hψF, hg⟩ := hlocg hK hKΩ
    have hout : ∀ x, x ∉ W → Φ₁ x = 0 ∧ Φ₂ x = 0 ∧ kern Φ₁ Φ₂ x = 0 := fun x hx => by
      have a1 : x ∉ tsupport Φ₁ := fun h => hx (hKW (Or.inl h))
      have a2 : x ∉ tsupport Φ₂ := fun h => hx (hKW (Or.inr h))
      exact ⟨image_eq_zero_of_notMem_tsupport a1, image_eq_zero_of_notMem_tsupport a2,
        kern_eq_zero_of_notMem a1 a2⟩
    have e1 : TD2Pairing Ω ψ' Φ₁ Φ₂ = TD2Pairing Ω F Φ₁ Φ₂ := by
      rw [TD2Pairing_eq_kern, TD2Pairing_eq_kern]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ W
      · simp only [hψF x hx]
      · simp only [(hout x hx).2.2, mul_zero]
    rw [e1, pairing_smooth hF h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ W
    · simp only [(hg x hx).1, (hg x hx).2]
    · simp only [(hout x hx).1, (hout x hx).2.1, mul_zero, add_zero]
  -- the exhaustion by open sets with compact closure
  set U : ℕ → Set (ℝ × ℝ) := fun M => interior {x | E.χ M x = 1} with hU
  have hUo : ∀ M, IsOpen (U M) := fun M => isOpen_interior
  have hUcl : ∀ M, closure (U M) ⊆ tsupport (E.χ M) := fun M => by
    refine closure_minimal (fun x hx => subset_tsupport _ ?_) (isClosed_tsupport _)
    have : E.χ M x = 1 := interior_subset hx
    simp [Function.mem_support, this]
  have hUΩ : ∀ M, closure (U M) ⊆ Ω := fun M => (hUcl M).trans (E.test M).2.2
  have hUc : ∀ M, IsCompact (closure (U M)) := fun M =>
    (E.test M).2.1.isCompact.of_isClosed_subset isClosed_closure (hUcl M)
  have hUmono : ∀ {M M' : ℕ}, M ≤ M' → U M ⊆ U M' := fun {M M'} h => by
    refine interior_mono fun x hx => ?_
    have : E.χ M x = 1 := hx
    exact le_antisymm (E.le_one M' x) (this ▸ chi_mono E h x)
  have hUcov : ∀ p ∈ Ω, ∃ M, p ∈ U M := by
    intro p hp
    obtain ⟨N, W, hWo, hKW, hW⟩ := E.loc {p} isCompact_singleton (singleton_subset_iff.mpr hp)
    exact ⟨N, interior_maximal (fun x hx => hW N le_rfl x hx) hWo (hKW rfl)⟩
  -- the local bound
  have hlint : ∀ M, ∫⁻ x in U M, ENNReal.ofReal (√(g₁ x ^ 2 + g₂ x ^ 2)) ≤ ENNReal.ofReal B := by
    intro M
    have hint1 : IntegrableOn g₁ (U M) := by
      have := (hcont.1.mono (hUΩ M)).integrableOn_compact (μ := volume) (hUc M)
      exact this.mono_set subset_closure
    have hint2 : IntegrableOn g₂ (U M) := by
      have := (hcont.2.mono (hUΩ M)).integrableOn_compact (μ := volume) (hUc M)
      exact this.mono_set subset_closure
    set ν := densityMeasure (U M) g₁ g₂ with hν
    have hsub : U M ⊆ Ω := subset_closure.trans (hUΩ M)
    have hIT : ∀ Φ : ℝ × ℝ → ℝ, IsTestFn (U M) Φ → IsTestFn Ω Φ := fun Φ h =>
      ⟨h.1, h.2.1, h.2.2.trans hsub⟩
    -- the two representing measures
    have hrep1 : RepresentsTD2 (U M) ψ' (μ.restrict (U M)) := by
      have hmass : (μ.restrict (U M)).variation univ ≤ μ.variation univ := by
        rw [VectorMeasure.variation_restrict (hUo M).measurableSet, Measure.restrict_apply_univ]
        exact measure_mono (subset_univ _)
      refine ⟨hmass.trans_lt hμ.1, ?_, fun Φ₁ Φ₂ h1 h2 => ?_⟩
      · rw [VectorMeasure.variation_restrict (hUo M).measurableSet,
          Measure.restrict_apply (hUo M).measurableSet.compl]
        simp
      · have hz : ∀ x, x ∉ U M → kern Φ₁ Φ₂ x = 0 := fun x hx =>
          kern_eq_zero_of_notMem (fun h => hx (h1.2.2 h)) (fun h => hx (h2.2.2 h))
        have e : TD2Pairing (U M) ψ' Φ₁ Φ₂ = TD2Pairing Ω ψ' Φ₁ Φ₂ := by
          rw [TD2Pairing_eq_kern, TD2Pairing_eq_kern,
            setIntegral_eq_integral_of_forall_compl_eq_zero (s := U M) (fun x hx => by
              simp [hz x hx]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
              simp [hz x (fun h => hx (hsub h))])]
        have hres : ∀ Φ : ℝ × ℝ → ℝ, IsTestFn (U M) Φ →
            (∫ᵛ x, Φ x ∂•(μ.restrict (U M))) = ∫ᵛ x, Φ x ∂•μ := fun Φ hΦ =>
          VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero
            (hUo M).measurableSet (fun x hx => image_eq_zero_of_notMem_tsupport
              fun h => hx (hΦ.2.2 h))
        unfold measurePairing
        rw [hres Φ₁ h1, hres Φ₂ h2, e]
        exact hμ.2.2 Φ₁ Φ₂ (hIT _ h1) (hIT _ h2)
    have hrep2 : RepresentsTD2 (U M) ψ' ν := by
      have hv := integrable_fld hint1 hint2
      refine ⟨?_, ?_, fun Φ₁ Φ₂ h1 h2 => ?_⟩
      · rw [hν, variation_densityMeasure hint1 hint2 _ MeasurableSet.univ, Measure.restrict_univ]
        exact hv.hasFiniteIntegral
      · rw [hν, variation_densityMeasure hint1 hint2 _ (hUo M).measurableSet.compl]
        refine setLIntegral_measure_zero _ _ ?_
        rw [Measure.restrict_apply (hUo M).measurableSet.compl]
        simp
      · have hz : ∀ x, x ∉ U M → kern Φ₁ Φ₂ x = 0 := fun x hx =>
          kern_eq_zero_of_notMem (fun h => hx (h1.2.2 h)) (fun h => hx (h2.2.2 h))
        have e : TD2Pairing (U M) ψ' Φ₁ Φ₂ = TD2Pairing Ω ψ' Φ₁ Φ₂ := by
          rw [TD2Pairing_eq_kern, TD2Pairing_eq_kern,
            setIntegral_eq_integral_of_forall_compl_eq_zero (s := U M) (fun x hx => by
              simp [hz x hx]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
              simp [hz x (fun h => hx (hsub h))])]
        have e' : ∫ p in Ω, (g₁ p * Φ₁ p + g₂ p * Φ₂ p) =
            ∫ p in U M, (g₁ p * Φ₁ p + g₂ p * Φ₂ p) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
              have a1 : Φ₁ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsub (h1.2.2 h)))
              have a2 : Φ₂ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsub (h2.2.2 h)))
              simp [a1, a2]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (s := U M) (fun x hx => by
              have a1 : Φ₁ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (h1.2.2 h))
              have a2 : Φ₂ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (h2.2.2 h))
              simp [a1, a2])]
        rw [e, hpair Φ₁ Φ₂ (hIT _ h1) (hIT _ h2), e', hν,
          measurePairing_densityMeasure hint1 hint2 h1 h2]
    have heq : μ.restrict (U M) = ν := represents_unique (hUo M) hrep1 hrep2
    have hbound : ν.variation univ ≤ ENNReal.ofReal B := by
      rw [← heq]
      calc (μ.restrict (U M)).variation univ ≤ μ.variation univ := by
            rw [VectorMeasure.variation_restrict (hUo M).measurableSet,
              Measure.restrict_apply_univ]
            exact measure_mono (subset_univ _)
        _ ≤ ENNReal.ofReal B := hμv ▸ hvar
    rw [hν, variation_densityMeasure hint1 hint2 _ MeasurableSet.univ,
      Measure.restrict_univ] at hbound
    refine le_trans (le_of_eq ?_) hbound
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm]
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg (fld g₁ g₂ x)), norm_fld_sq]
  -- exhaust `Ω`
  set F : ℝ × ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (√(g₁ x ^ 2 + g₂ x ^ 2)) with hF
  have hFm : AEMeasurable F (volume.restrict Ω) := by
    have : ContinuousOn (fun x => √(g₁ x ^ 2 + g₂ x ^ 2)) Ω :=
      ((hcont.1.pow 2).add (hcont.2.pow 2)).sqrt
    exact ENNReal.measurable_ofReal.comp_aemeasurable (this.aemeasurable hΩ.measurableSet)
  have htot : ∫⁻ x in Ω, F x ≤ ENNReal.ofReal B := by
    have hmeas : ∀ M, AEMeasurable ((U M).indicator F) volume := fun M =>
      (aemeasurable_indicator_iff (hUo M).measurableSet).mpr
        (hFm.mono_measure (Measure.restrict_mono (subset_closure.trans (hUΩ M)) le_rfl))
    have hmono : ∀ᵐ x ∂volume, Monotone fun M => (U M).indicator F x :=
      ae_of_all _ fun x M M' h => by
      by_cases hx : x ∈ U M
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hUmono h hx)]
      · simp [Set.indicator_of_notMem hx]
    have hsup : ∀ x, Ω.indicator F x = ⨆ M, (U M).indicator F x := fun x => by
      by_cases hx : x ∈ Ω
      · obtain ⟨M, hM⟩ := hUcov x hx
        rw [Set.indicator_of_mem hx]
        refine le_antisymm ?_ (iSup_le fun M' => ?_)
        · exact le_iSup_of_le M (by rw [Set.indicator_of_mem hM])
        · exact Set.indicator_le_self _ _ x
      · have : ∀ M, x ∉ U M := fun M h => hx ((subset_closure.trans (hUΩ M)) h)
        simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (this _)]
    calc ∫⁻ x in Ω, F x = ∫⁻ x, Ω.indicator F x := (lintegral_indicator hΩ.measurableSet _).symm
      _ = ∫⁻ x, ⨆ M, (U M).indicator F x := by simp_rw [hsup]
      _ = ⨆ M, ∫⁻ x, (U M).indicator F x := lintegral_iSup' hmeas hmono
      _ ≤ ENNReal.ofReal B := iSup_le fun M => by
          rw [lintegral_indicator (hUo M).measurableSet]
          exact hlint M
  -- conclude
  have hsq : IntegrableOn (fun x => √(g₁ x ^ 2 + g₂ x ^ 2)) Ω := by
    refine ⟨?_, ?_⟩
    · exact (((hcont.1.pow 2).add (hcont.2.pow 2)).sqrt.aemeasurable
        hΩ.measurableSet).aestronglyMeasurable
    · refine lt_of_le_of_lt ?_ (htot.trans_lt ENNReal.ofReal_lt_top)
      refine le_of_eq (lintegral_congr fun x => ?_)
      simp only [hF]
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqle : ∀ a b : ℝ, |a| ≤ √(a ^ 2 + b ^ 2) := fun a b => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
  have hsqle' : ∀ a b : ℝ, |b| ≤ √(a ^ 2 + b ^ 2) := fun a b => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
  have hi1 : IntegrableOn g₁ Ω :=
    hsq.mono' (hcont.1.aemeasurable hΩ.measurableSet).aestronglyMeasurable
    ((ae_restrict_mem hΩ.measurableSet).mono fun x _ => by
      rw [Real.norm_eq_abs]; exact hsqle _ _)
  have hi2 : IntegrableOn g₂ Ω :=
    hsq.mono' (hcont.2.aemeasurable hΩ.measurableSet).aestronglyMeasurable
    ((ae_restrict_mem hΩ.measurableSet).mono fun x _ => by
      rw [Real.norm_eq_abs]; exact hsqle' _ _)
  refine ⟨g₁, g₂, ⟨hi1, hi2, fun Φ₁ Φ₂ h1 h2 => hpair Φ₁ Φ₂ h1 h2⟩, ?_⟩
  have := ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun x => Real.sqrt_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp (this.trans_le htot)

end Relaxed

end CrowdCollision

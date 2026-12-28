/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DomBVClassical
import AnalysisBase.Sobolev.LipschitzMollify

/-!
# Products `η(t) ψ(x)` with `η` Lipschitz as tests for `HasDomBV`

The two Green identities of `HasDomBV` extend to the tests `φ(t, x) = η(t) ψ(x)` with `ψ` of class
`C¹` on `E` and `η : ℝ → ℝ` Lipschitz (globally; the restriction of a Lipschitz function on `[0,T]`
extends to `ℝ`). The time derivative of `η` is `deriv η`, which exists almost everywhere
(Rademacher) and is bounded by the Lipschitz constant, so every term is integrable.

The proof mollifies `η` in time (`Sobolev.exists_lipschitz_mollifiers`): the tests `G_k(t) ψ(x)`
are `C¹`, `G_k → η` uniformly, `G_k' → η'` almost everywhere with `|G_k'| ≤ Lip η`, and dominated
convergence passes to the limit in each term. The pairing with `τ` is handled through the Jordan
decomposition of `τ`.

* `HasDomBV.green_time_lipschitz`, `HasDomBV.green_space_lipschitz`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Mollify

/-- Mollifications of a Lipschitz function of one variable: `C¹`, uniformly within `C/(k+1)`,
with derivatives bounded by `C` and converging almost everywhere to `deriv η`. -/
theorem domBV_lipschitz_mollifiers {C : ℝ≥0} {η : ℝ → ℝ} (hη : LipschitzWith C η) :
    ∃ G : ℕ → ℝ → ℝ, (∀ k, ContDiff ℝ 1 (G k)) ∧
      (∀ k t, |G k t - η t| ≤ C * (1 / ((k : ℝ) + 1))) ∧ (∀ k t, |deriv (G k) t| ≤ C) ∧
      ∀ᵐ t ∂(volume : Measure ℝ), Tendsto (fun k => deriv (G k) t) atTop (𝓝 (deriv η t)) := by
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := AnalysisBase.Sobolev.exists_lipschitz_mollifiers
    (volume : Measure ℝ) hη (fun k => 1 / ((k : ℝ) + 1)) (fun k => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨G, hG1, hG2, fun k t => ?_, ?_⟩
  · simpa using hG3 k t 1
  · filter_upwards [hG4 1] with t ht
    exact ht

theorem domBV_mollifier_tendsto {C : ℝ≥0} {η : ℝ → ℝ} {G : ℕ → ℝ → ℝ}
    (hG : ∀ k t, |G k t - η t| ≤ C * (1 / ((k : ℝ) + 1))) (t : ℝ) :
    Tendsto (fun k => G k t) atTop (𝓝 (η t)) := by
  have hlim : Tendsto (fun k : ℕ => (C : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C : ℝ)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg)
    (g := fun k : ℕ => (C : ℝ) * (1 / ((k : ℝ) + 1))) (fun k => ?_) hlim)
  rw [Real.dist_eq]
  exact hG k t

/-- On `[0,T]` the mollifications are bounded by a constant independent of `k`. -/
theorem domBV_mollifier_bound {C : ℝ≥0} {η : ℝ → ℝ} (hη : LipschitzWith C η) {G : ℕ → ℝ → ℝ}
    (hG : ∀ k t, |G k t - η t| ≤ C * (1 / ((k : ℝ) + 1))) {T : ℝ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (k : ℕ) : |G k t| ≤ |η 0| + C * T + C := by
  have h1 : |η t - η 0| ≤ C * T := by
    have := hη.dist_le_mul t 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    rw [abs_of_nonneg ht.1]; exact ht.2
  have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h3 := hG k t
  have h4 : |G k t - η t| ≤ C := h3.trans (by
    calc (C : ℝ) * (1 / ((k : ℝ) + 1)) ≤ C * 1 := mul_le_mul_of_nonneg_left h2 C.coe_nonneg
      _ = C := mul_one _)
  calc |G k t| = |(G k t - η t) + (η t - η 0) + η 0| := by ring_nf
    _ ≤ |G k t - η t| + |η t - η 0| + |η 0| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ |η 0| + C * T + C := by linarith

private theorem fderiv_time_test {G : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : E → ℝ} (hG : ContDiff ℝ 1 G) (hψ : ContDiff ℝ 1 ψ) (z : ℝ × E) :
    fderiv ℝ (fun y : ℝ × E => G y.1 * ψ y.2) z (1, 0) = deriv G z.1 * ψ z.2 := by
  have h1 := (hG.differentiable one_ne_zero z.1).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ)
    (p := z))
  have h2 := (hψ.differentiable one_ne_zero z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ)
    (p := z))
  have h := h1.mul h2
  rw [show (fun y : ℝ × E => G y.1 * ψ y.2) = (G ∘ Prod.fst) * (ψ ∘ Prod.snd) from rfl,
    h.fderiv]
  simp
  ring

private theorem fderiv_space_test {G : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : E → ℝ} (hG : ContDiff ℝ 1 G) (hψ : ContDiff ℝ 1 ψ) (z : ℝ × E)
    (v : E) :
    fderiv ℝ (fun y : ℝ × E => G y.1 * ψ y.2) z (0, v) = G z.1 * fderiv ℝ ψ z.2 v := by
  have h1 := (hG.differentiable one_ne_zero z.1).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ)
    (p := z))
  have h2 := (hψ.differentiable one_ne_zero z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ)
    (p := z))
  have h := h1.mul h2
  rw [show (fun y : ℝ × E => G y.1 * ψ y.2) = (G ∘ Prod.fst) * (ψ ∘ Prod.snd) from rfl,
    h.fderiv]
  simp

private theorem scalar_bound {G u g c d B M M1 : ℝ} (hB : 0 ≤ B) (_hM : 0 ≤ M) (_hM1 : 0 ≤ M1)
    (hG : |G| ≤ B) (hc : |c| ≤ M1) (hd : |d| ≤ M) :
    |u * (G * c) + g * (G * d)| ≤ |u| * (B * M1) + |g| * (B * M) := by
  calc |u * (G * c) + g * (G * d)| ≤ |u * (G * c)| + |g * (G * d)| := abs_add_le _ _
    _ = |u| * (|G| * |c|) + |g| * (|G| * |d|) := by simp only [abs_mul]
    _ ≤ |u| * (B * M1) + |g| * (B * M) := by gcongr

end Mollify

namespace HasDomBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E} {u : ℝ × E → ℝ}
  {g : ℝ × E → E →L[ℝ] ℝ} {τ : SignedMeasure (ℝ × E)} {u0 uEnd : E → ℝ}
  {uLat : ℝ × E → ℝ}

/-- **The time Green identity for a Lipschitz function of time times a `C¹` function of space.**
For `η` Lipschitz on `ℝ` and `ψ` of class `C¹` on `E`,
`∫∫_Q u η' ψ = -∫ η ψ dτ + η(T) ∫_Ω uEnd ψ - η(0) ∫_Ω u0 ψ`, where `η'` is the almost
everywhere derivative. -/
theorem green_time_lipschitz (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (hT : 0 ≤ T) (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {K : ℝ≥0} {η : ℝ → ℝ}
    (hη : LipschitzWith K η) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ z, u z * (deriv η z.1 * ψ z.2) ∂domCylinderMeasure Ω μ T =
      -(∫ᵛ z, η z.1 * ψ z.2 ∂•τ) + η T * (∫ x, uEnd x * ψ x ∂μ.restrict Ω)
        - η 0 * ∫ x, u0 x * ψ x ∂μ.restrict Ω := by
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := domBV_lipschitz_mollifiers hη
  have hφ : ∀ k, ContDiff ℝ 1 fun z : ℝ × E => G k z.1 * ψ z.2 := fun k =>
    ((hG1 k).comp contDiff_fst).mul (hψ.comp contDiff_snd)
  -- bound on `ψ` over the closure
  obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hM0 : ∀ x ∈ closure Ω, |ψ x| ≤ max M 0 := fun x hx => by
    have := hM x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hQ : ∀ᵐ z ∂domCylinderMeasure Ω μ T, z ∈ domCylinder Ω T :=
    ae_restrict_mem (measurableSet_domCylinder hC.isOpen_domain)
  -- the identity for each `k`
  have e : ∀ k, ∫ z, u z * (deriv (G k) z.1 * ψ z.2) ∂domCylinderMeasure Ω μ T =
      -(∫ᵛ z, G k z.1 * ψ z.2 ∂•τ) + G k T * (∫ x, uEnd x * ψ x ∂μ.restrict Ω)
        - G k 0 * ∫ x, u0 x * ψ x ∂μ.restrict Ω := by
    intro k
    have := h.green_time _ (hφ k)
    simp only [fderiv_time_test (hG1 k) hψ] at this
    rw [this]
    have i1 : ∀ c : ℝ, ∫ x, uEnd x * (c * ψ x) ∂μ.restrict Ω =
        c * ∫ x, uEnd x * ψ x ∂μ.restrict Ω := fun c => by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have i2 : ∀ c : ℝ, ∫ x, u0 x * (c * ψ x) ∂μ.restrict Ω =
        c * ∫ x, u0 x * ψ x ∂μ.restrict Ω := fun c => by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [i1, i2]
  -- limit of the left side
  have L1 : Tendsto (fun k => ∫ z, u z * (deriv (G k) z.1 * ψ z.2) ∂domCylinderMeasure Ω μ T)
      atTop (𝓝 (∫ z, u z * (deriv η z.1 * ψ z.2) ∂domCylinderMeasure Ω μ T)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖u z‖ * (K * max M 0)) ?_
      (h.integrable_u.norm.mul_const _) ?_ ?_
    · intro k
      exact h.integrable_u.aestronglyMeasurable.mul
        ((((hG1 k).continuous_deriv le_rfl).comp continuous_fst).mul
          (hψ.continuous.comp continuous_snd)).aestronglyMeasurable
    · intro k
      filter_upwards [hQ] with z hz
      simp only [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact mul_le_mul (hG3 k z.1) (hM0 z.2 (subset_closure hz.2)) (abs_nonneg _)
        K.coe_nonneg
    · have hae : ∀ᵐ z ∂(volume.prod μ : Measure (ℝ × E)),
          Tendsto (fun k => deriv (G k) z.1) atTop (𝓝 (deriv η z.1)) :=
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := μ)).ae hG4
      filter_upwards [ae_restrict_of_ae hae] with z hz
      exact (hz.mul_const _).const_mul _
  -- limit of the pairing with `τ`
  have L2 : Tendsto (fun k => ∫ᵛ z, G k z.1 * ψ z.2 ∂•τ) atTop
      (𝓝 (∫ᵛ z, η z.1 * ψ z.2 ∂•τ)) := by
    have hcont : ∀ f : ℝ × E → ℝ, Continuous f → Integrable f τ.variation := fun f hf =>
      domBV_integrable_variation_of_continuous hbdd (h.variation_compl_eq_zero hC) hf
    have hηc : Continuous fun z : ℝ × E => η z.1 * ψ z.2 :=
      (hη.continuous.comp continuous_fst).mul (hψ.continuous.comp continuous_snd)
    have hGc : ∀ k, Continuous fun z : ℝ × E => G k z.1 * ψ z.2 := fun k => (hφ k).continuous
    have hfun : (fun k => ∫ᵛ z, G k z.1 * ψ z.2 ∂•τ) = fun k =>
        (∫ z, G k z.1 * ψ z.2 ∂τ.toJordanDecomposition.posPart) -
          ∫ z, G k z.1 * ψ z.2 ∂τ.toJordanDecomposition.negPart :=
      funext fun k => integral_signed_eq_jordan τ (hcont _ (hGc k))
    rw [hfun, integral_signed_eq_jordan τ (hcont _ hηc)]
    have hvar : τ.variation =
        τ.toJordanDecomposition.posPart + τ.toJordanDecomposition.negPart := by
      rw [← SignedMeasure.totalVariation_eq_variation]; rfl
    have hae0 : ∀ᵐ z ∂τ.variation, z ∈ domCylinder Ω T := by
      rw [ae_iff]; exact h.variation_compl_eq_zero hC
    have hae : ∀ ν : Measure (ℝ × E), ν ≤ τ.variation → ∀ᵐ z ∂ν, z ∈ domCylinder Ω T :=
      fun ν hν => (Measure.absolutelyContinuous_of_le hν).ae_le hae0
    have key : ∀ ν : Measure (ℝ × E), IsFiniteMeasure ν → ν ≤ τ.variation →
        Tendsto (fun k => ∫ z, G k z.1 * ψ z.2 ∂ν) atTop (𝓝 (∫ z, η z.1 * ψ z.2 ∂ν)) := by
      intro ν _ hν
      refine tendsto_integral_of_dominated_convergence
        (fun _ => (|η 0| + K * T + K) * max M 0) (fun k => (hGc k).aestronglyMeasurable)
        (integrable_const _) (fun k => ?_)
        (Eventually.of_forall fun z => (domBV_mollifier_tendsto hG2 z.1).mul_const _)
      filter_upwards [hae ν hν] with z hz
      simp only [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (domBV_mollifier_bound hη hG2 ⟨hz.1.1.le, hz.1.2.le⟩ k)
        (hM0 z.2 (subset_closure hz.2)) (abs_nonneg _)
        (add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg K.coe_nonneg hT)) K.coe_nonneg)
    exact (key _ inferInstance (by rw [hvar]; exact Measure.le_add_right le_rfl)).sub
      (key _ inferInstance (by rw [hvar]; exact Measure.le_add_left le_rfl))
  have L3 := ((domBV_mollifier_tendsto hG2 T).mul_const
    (∫ x, uEnd x * ψ x ∂μ.restrict Ω))
  have L4 := ((domBV_mollifier_tendsto hG2 0).mul_const (∫ x, u0 x * ψ x ∂μ.restrict Ω))
  have L5 := ((L2.neg.add L3).sub L4)
  exact tendsto_nhds_unique L1 (Tendsto.congr (fun k => (e k).symm) L5)

/-- **The space Green identity for a Lipschitz function of time times a `C¹` function of space.**
For `η` Lipschitz on `ℝ`, `ψ` of class `C¹` on `E` and a direction `v`,
`∫∫_Q (u η ∂ᵥψ + (g · v) η ψ) = ∫ uLat η ψ ⟪ν, v⟫ d(dt ⊗ σ)`. -/
theorem green_space_lipschitz (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (hT : 0 ≤ T) (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {K : ℝ≥0} {η : ℝ → ℝ}
    (hη : LipschitzWith K η) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (v : E) :
    ∫ z, (u z * (η z.1 * fderiv ℝ ψ z.2 v) + g z v * (η z.1 * ψ z.2))
        ∂domCylinderMeasure Ω μ T =
      ∫ z, uLat z * (η z.1 * ψ z.2) * inner ℝ (outerNormal Ω z.2) v
        ∂domLateralMeasure Ω μ T := by
  obtain ⟨G, hG1, hG2, -, -⟩ := domBV_lipschitz_mollifiers hη
  have hφ : ∀ k, ContDiff ℝ 1 fun z : ℝ × E => G k z.1 * ψ z.2 := fun k =>
    ((hG1 k).comp contDiff_fst).mul (hψ.comp contDiff_snd)
  have hfin := domBV_isFiniteMeasure_lateral (μ := μ) (T := T) hC hbdd
  obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hdψ : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M1, hM1⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hdψ.continuousOn
  have hM0 : ∀ x ∈ closure Ω, |ψ x| ≤ max M 0 := fun x hx => by
    have := hM x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hM10 : ∀ x ∈ closure Ω, |fderiv ℝ ψ x v| ≤ max M1 0 := fun x hx => by
    have := hM1 x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hB : 0 ≤ |η 0| + K * T + K :=
    add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg K.coe_nonneg hT)) K.coe_nonneg
  have hQ : ∀ᵐ z ∂domCylinderMeasure Ω μ T, z ∈ domCylinder Ω T :=
    ae_restrict_mem (measurableSet_domCylinder hC.isOpen_domain)
  have e : ∀ k, ∫ z, (u z * (G k z.1 * fderiv ℝ ψ z.2 v) + g z v * (G k z.1 * ψ z.2))
        ∂domCylinderMeasure Ω μ T =
      ∫ z, uLat z * (G k z.1 * ψ z.2) * inner ℝ (outerNormal Ω z.2) v
        ∂domLateralMeasure Ω μ T := by
    intro k
    have := h.green_space _ (hφ k) v
    simp only [fderiv_space_test (hG1 k) hψ] at this
    exact this
  have L1 : Tendsto (fun k => ∫ z, (u z * (G k z.1 * fderiv ℝ ψ z.2 v) +
      g z v * (G k z.1 * ψ z.2)) ∂domCylinderMeasure Ω μ T) atTop
      (𝓝 (∫ z, (u z * (η z.1 * fderiv ℝ ψ z.2 v) + g z v * (η z.1 * ψ z.2))
        ∂domCylinderMeasure Ω μ T)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ‖u z‖ * ((|η 0| + K * T + K) * max M1 0) +
        ‖g z v‖ * ((|η 0| + K * T + K) * max M 0))
      ?_ ((h.integrable_u.norm.mul_const _).add ((h.integrable_g v).norm.mul_const _)) ?_ ?_
    · intro k
      exact (h.integrable_u.aestronglyMeasurable.mul
        (((hG1 k).continuous.comp continuous_fst).mul
          (hdψ.comp continuous_snd)).aestronglyMeasurable).add
        ((h.integrable_g v).aestronglyMeasurable.mul
          (((hG1 k).continuous.comp continuous_fst).mul
            (hψ.continuous.comp continuous_snd)).aestronglyMeasurable)
    · intro k
      filter_upwards [hQ] with z hz
      have := scalar_bound (u := u z) (g := g z v) hB (le_max_right M 0) (le_max_right M1 0)
        (domBV_mollifier_bound hη hG2 ⟨hz.1.1.le, hz.1.2.le⟩ k)
        (hM10 z.2 (subset_closure hz.2)) (hM0 z.2 (subset_closure hz.2))
      simpa only [Real.norm_eq_abs] using this
    · refine Eventually.of_forall fun z => ?_
      have := domBV_mollifier_tendsto hG2 z.1
      exact ((this.mul_const _).const_mul _).add ((this.mul_const _).const_mul _)
  have L2 : Tendsto (fun k => ∫ z, uLat z * (G k z.1 * ψ z.2) * inner ℝ (outerNormal Ω z.2) v
      ∂domLateralMeasure Ω μ T) atTop
      (𝓝 (∫ z, uLat z * (η z.1 * ψ z.2) * inner ℝ (outerNormal Ω z.2) v
        ∂domLateralMeasure Ω μ T)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ‖uLat z‖ * ((|η 0| + K * T + K) * max M 0 * ‖v‖))
      (fun k => ?_) (h.integrable_uLat.norm.mul_const _) (fun k => ?_) ?_
    · exact (h.integrable_uLat.aestronglyMeasurable.mul
        (((hG1 k).continuous.comp continuous_fst).mul
          (hψ.continuous.comp continuous_snd)).aestronglyMeasurable).mul
        (((measurable_outerNormal Ω).comp measurable_snd).inner
          measurable_const).aestronglyMeasurable
    · filter_upwards [domLateral_ae_mem (μ := μ) (T := T) hC hbdd] with z hz
      have h1 := domBV_mollifier_bound hη hG2 ⟨hz.1.1, hz.1.2⟩ k
      have h2 := hM0 z.2 (frontier_subset_closure hz.2)
      have h3 : |inner ℝ (outerNormal Ω z.2) v| ≤ ‖v‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_outerNormal_eq_one hC hz.2, one_mul]
      simp only [norm_mul, Real.norm_eq_abs]
      calc |uLat z| * (|G k z.1| * |ψ z.2|) * |inner ℝ (outerNormal Ω z.2) v|
          ≤ |uLat z| * ((|η 0| + K * T + K) * max M 0) * ‖v‖ := by gcongr
        _ = |uLat z| * ((|η 0| + K * T + K) * max M 0 * ‖v‖) := by ring
    · refine Eventually.of_forall fun z => ?_
      exact (((domBV_mollifier_tendsto hG2 z.1).mul_const _).const_mul _).mul_const _
  exact tendsto_nhds_unique (Tendsto.congr e L1) L2

end HasDomBV

end

end AnalysisBase.BoundedVariation

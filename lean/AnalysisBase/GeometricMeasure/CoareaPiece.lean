/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaAppend
import AnalysisBase.GeometricMeasure.CoareaClaim
import AnalysisBase.GeometricMeasure.CoareaDensity
import AnalysisBase.GeometricMeasure.SelfMapDecomposition
import AnalysisBase.Lp.LinearCoarea
import AnalysisBase.Interface.GeometricMeasure.LipschitzHausdorff
import AnalysisBase.GeometricMeasure.LipschitzCoareaSlices

/-!
# One piece of Case 1 of the coarea formula

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
proof of Theorem 3.10, Case 1, steps 4 and 5 (pp. 135 to 137), for one piece `G ⊆ D` of the
decomposition of Lemma 3.6 of the self-map `h = h_σ = (f, P_σ) : ℝ^{m+k} → ℝ^{m+k}`.
With `φ = S⁻¹ ∘ h` and `q ∘ S = M`:

* `claim1_at`: Claim #1, `t⁻ᵐ [[M]] ≤ Jf(x) ≤ tᵐ [[M]]` at a density point `x` of `D`;
* `piece_bounds`: the chain of inequalities of step 5, in the form
  `∫ H^k(G ∩ f⁻¹{y}) dy ≤ t^{2N} ∫_G Jf` and `∫_G Jf ≤ t^{2N} ∫ H^k(G ∩ f⁻¹{y}) dy`, `N = m + k`.

The book's exponent `-3n + m` becomes the symmetric `2N` here: Claim 1 is used with the exponent
`m` (see `CoareaClaim`), Lipschitz images of `H^k` and `ℒᴺ` with `k` and `N`.
-/

set_option linter.unusedSectionVars false

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Filter Metric Topology
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- The linear map `M = q ∘ S` of Case 1. -/
noncomputable def qS {m k : ℕ} (S : 𝔼(m + k) ≃L[ℝ] 𝔼(m + k)) : 𝔼(m + k) →ₗ[ℝ] 𝔼 m :=
  fstCoords m k ∘ₗ (S : 𝔼(m + k) →ₗ[ℝ] 𝔼(m + k))

theorem differentiableAt_of_differentiableAt_hmap {m k : ℕ} (σ : Fin k ↪ Fin (m + k))
    {f : 𝔼(m + k) → 𝔼 m} {x : 𝔼(m + k)} (h : DifferentiableAt ℝ (hmap σ f) x) :
    DifferentiableAt ℝ f x := by
  have h2 : DifferentiableAt ℝ (fun y => fstL m k (hmap σ f y)) x :=
    (fstL m k).differentiableAt.comp x h
  have h3 : (fun y => fstL m k (hmap σ f y)) = f := fstCoords_hmap σ f
  rwa [h3] at h2

section Claim1

variable {m k : ℕ} {σ : Fin k ↪ Fin (m + k)} {f : 𝔼(m + k) → 𝔼 m} {t : ℝ≥0}
  {D : Set 𝔼(m + k)} {S : 𝔼(m + k) ≃L[ℝ] 𝔼(m + k)}

/-- **Claim #1** (Evans–Gariepy, p. 135 to 136) at a point `x ∈ D` where `D` has nearby points in
every direction (a density point). -/
theorem claim1_at (hgood : IsGoodSelfPiece (hmap σ f) t D S) (ht : 1 ≤ t) {x : 𝔼(m + k)}
    (hx : x ∈ D)
    (hden : ∀ (v : 𝔼(m + k)) (ε : ℝ), 0 < ε →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ u ∈ D, dist u (x + s • v) ≤ ε * s) :
    jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m) ≤ (t : ℝ) ^ m * jacGE (qS S) ∧
      jacGE (qS S) ≤ (t : ℝ) ^ m * jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m) := by
  obtain ⟨_, hinj, _, hlipφ, hlipψ, hdiff⟩ := hgood
  have hdh : DifferentiableAt ℝ (hmap σ f) x := (hdiff x hx).1
  have hfd : DifferentiableAt ℝ f x := differentiableAt_of_differentiableAt_hmap σ hdh
  have ht0 : (0 : ℝ) < t := by exact_mod_cast lt_of_lt_of_le one_pos ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  -- `φ = S⁻¹ ∘ h`
  have hφd : HasFDerivAt (fun y => S.symm (hmap σ f y))
      ((S.symm : 𝔼(m + k) →L[ℝ] 𝔼(m + k)).comp (fderiv ℝ (hmap σ f) x)) x :=
    (S.symm : 𝔼(m + k) →L[ℝ] 𝔼(m + k)).hasFDerivAt.comp x hdh.hasFDerivAt
  set C := fderiv ℝ (fun y => S.symm (hmap σ f y)) x with hC
  have hCeq : C = (S.symm : 𝔼(m + k) →L[ℝ] 𝔼(m + k)).comp (fderiv ℝ (hmap σ f) x) := hφd.fderiv
  have hDh : ∀ v, fderiv ℝ (hmap σ f) x v = S (C v) := fun v => by
    rw [hCeq]; simp
  have hDf : (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m) = qS S ∘ₗ (C : 𝔼(m + k) →ₗ[ℝ] 𝔼(m + k)) := by
    ext1 v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, qS]
    rw [fderiv_eq_fstL_comp_fderiv_hmap σ hfd, ContinuousLinearMap.comp_apply, hDh]
    rfl
  -- the two bounds of `φ` on `D`
  have hψφ : ∀ u ∈ D, Function.invFunOn (hmap σ f) D (S (S.symm (hmap σ f u))) = u := fun u hu => by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hinj.leftInvOn_invFunOn hu
  have hb : ∀ u ∈ D, (t : ℝ)⁻¹ * ‖u - x‖ ≤ ‖S.symm (hmap σ f u) - S.symm (hmap σ f x)‖ ∧
      ‖S.symm (hmap σ f u) - S.symm (hmap σ f x)‖ ≤ t * ‖u - x‖ := by
    intro u hu
    refine ⟨?_, ?_⟩
    · have hmem : ∀ z ∈ D, S.symm (hmap σ f z) ∈ S ⁻¹' (hmap σ f '' D) := fun z hz => by
        simp only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨z, hz, rfl⟩
      have := hlipψ.dist_le_mul _ (hmem u hu) _ (hmem x hx)
      simp only [Function.comp_apply] at this
      rw [hψφ u hu, hψφ x hx, dist_eq_norm, dist_eq_norm] at this
      rw [inv_mul_le_iff₀ ht0]
      linarith
    · have := hlipφ.dist_le_mul u hu x hx
      simpa [dist_eq_norm] using this
  have hbd := norm_fderiv_apply_bounds_of_density (φ := fun y => S.symm (hmap σ f y)) (D := D)
    (hφ := (hφd.differentiableAt)) (inv_nonneg.2 ht0.le) ht0.le hb hden
  have hC1 : ∀ v, ‖(C : 𝔼(m + k) →ₗ[ℝ] 𝔼(m + k)) v‖ ≤ t * ‖v‖ := fun v => (hbd v).2
  have hC2 : ∀ v, ‖v‖ ≤ t * ‖(C : 𝔼(m + k) →ₗ[ℝ] 𝔼(m + k)) v‖ := fun v => by
    have := (hbd v).1
    rw [inv_mul_le_iff₀ ht0] at this
    exact this
  have key := jacGE_comp_bounds (qS S) (C : 𝔼(m + k) →ₗ[ℝ] 𝔼(m + k)) ht hC1 hC2
  rw [← hDf] at key
  simpa [finrank_euclideanSpace_fin] using key

end Claim1

section Piece

variable {m k : ℕ} {σ : Fin k ↪ Fin (m + k)} {f : 𝔼(m + k) → 𝔼 m} {K : ℝ≥0} {t : ℝ≥0}
  {D : Set 𝔼(m + k)} {S : 𝔼(m + k) ≃L[ℝ] 𝔼(m + k)}

private theorem ofReal_pow_mul_le {a b : ℝ} {t : ℝ≥0} {n : ℕ} (h : a ≤ (t : ℝ) ^ n * b) :
    ENNReal.ofReal a ≤ (t : ℝ≥0∞) ^ n * ENNReal.ofReal b := by
  calc ENNReal.ofReal a ≤ ENNReal.ofReal ((t : ℝ) ^ n * b) := ENNReal.ofReal_le_ofReal h
    _ = (t : ℝ≥0∞) ^ n * ENNReal.ofReal b := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow t.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]

/-- **Step 5 of Case 1** for one piece (Evans–Gariepy, p. 137): for a measurable `G ⊆ D`,
`∫ H^k(G ∩ f⁻¹{y}) dy ≤ t^{2N} ∫_G Jf` and `∫_G Jf ≤ t^{2N} ∫ H^k(G ∩ f⁻¹{y}) dy`,
`N = m + k`. -/
theorem piece_bounds (hf : LipschitzWith K f) (hgood : IsGoodSelfPiece (hmap σ f) t D S)
    (ht : 1 ≤ t) {G : Set 𝔼(m + k)} (hGD : G ⊆ D) (hGm : MeasurableSet G) :
    ∫⁻ y : 𝔼 m, μHE[k] (G ∩ f ⁻¹' {y}) ≤
        (t : ℝ≥0∞) ^ (2 * (m + k)) *
          ∫⁻ x in G, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) ∧
      ∫⁻ x in G, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) ≤
        (t : ℝ≥0∞) ^ (2 * (m + k)) * ∫⁻ y : 𝔼 m, μHE[k] (G ∩ f ⁻¹' {y}) := by
  have hgood' := hgood
  obtain ⟨_, hinj, _, hlipφ, hlipψ, _⟩ := hgood
  set h := hmap σ f with hh
  set T : ℝ≥0∞ := (t : ℝ≥0∞) with hT
  have hTtop : ∀ n : ℕ, T ^ n ≠ ⊤ := fun n => ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hhc : Continuous h := (lipschitzWith_hmap σ hf).continuous
  set φ : 𝔼(m + k) → 𝔼(m + k) := fun x => S.symm (h x) with hφdef
  set ψ : 𝔼(m + k) → 𝔼(m + k) := Function.invFunOn h D ∘ S with hψdef
  set X := φ '' G with hX
  have hφc : Continuous φ := S.symm.continuous.comp hhc
  have hφinj : InjOn φ G := fun a ha b hb hab => hinj (hGD ha) (hGD hb) (S.symm.injective hab)
  have hXm : MeasurableSet X := hGm.image_of_continuousOn_injOn hφc.continuousOn hφinj
  have hq : ∀ g, fstCoords m k (h g) = f g := fun g => congrFun (fstCoords_hmap σ f) g
  have hqφ : ∀ g, qS S (φ g) = f g := fun g => by
    simp only [qS, LinearMap.comp_apply, hφdef]
    simpa using hq g
  have hψφ : ∀ g ∈ D, ψ (φ g) = g := fun g hg => by
    simp only [hψdef, Function.comp_apply, hφdef, ContinuousLinearEquiv.apply_symm_apply]
    exact hinj.leftInvOn_invFunOn hg
  have hXsub : ∀ z ∈ X, z ∈ S ⁻¹' (h '' D) := by
    rintro _ ⟨g, hg, rfl⟩
    simp only [mem_preimage, hφdef, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨g, hGD hg, rfl⟩
  -- slices
  have hs1 : ∀ y, φ '' (G ∩ f ⁻¹' {y}) = X ∩ (qS S) ⁻¹' {y} := fun y => by
    ext z
    constructor
    · rintro ⟨g, ⟨hg, hgy⟩, rfl⟩
      exact ⟨⟨g, hg, rfl⟩, by simpa [hqφ] using hgy⟩
    · rintro ⟨⟨g, hg, rfl⟩, hz⟩
      exact ⟨g, ⟨hg, by simpa [hqφ] using hz⟩, rfl⟩
  have hs2 : ∀ y, G ∩ f ⁻¹' {y} = ψ '' (X ∩ (qS S) ⁻¹' {y}) := fun y => by
    rw [← hs1, ← image_comp]
    ext g
    constructor
    · intro hg
      exact ⟨g, hg, hψφ g (hGD hg.1)⟩
    · rintro ⟨g', hg', rfl⟩
      rw [Function.comp_apply, hψφ g' (hGD hg'.1)]
      exact hg'
  have hGψ : G = ψ '' X := by
    rw [hX, ← image_comp]
    ext g
    constructor
    · intro hg; exact ⟨g, hg, hψφ g (hGD hg)⟩
    · rintro ⟨g', hg', rfl⟩
      rw [Function.comp_apply, hψφ g' (hGD hg')]; exact hg'
  -- Lipschitz images
  have hHφ : ∀ (d : ℕ) (W : Set 𝔼(m + k)), W ⊆ D →
      (μHE[d] : Measure 𝔼(m + k)) (φ '' W) ≤ T ^ d * (μHE[d] : Measure 𝔼(m + k)) W :=
    fun d W hW => euclideanHausdorffMeasure_image_le_of_lipschitzOnWith (hlipφ.mono hW) d
  have hHψ : ∀ (d : ℕ) (W : Set 𝔼(m + k)), W ⊆ S ⁻¹' (h '' D) →
      (μHE[d] : Measure 𝔼(m + k)) (ψ '' W) ≤ T ^ d * (μHE[d] : Measure 𝔼(m + k)) W :=
    fun d W hW => euclideanHausdorffMeasure_image_le_of_lipschitzOnWith (hlipψ.mono hW) d
  have hI1 : ∀ y : 𝔼 m, μHE[k] (G ∩ f ⁻¹' {y}) ≤ T ^ k * μHE[k] (X ∩ (qS S) ⁻¹' {y}) :=
    fun y => by
      rw [hs2 y]
      exact hHψ k _ (fun z hz => hXsub z hz.1)
  have hI2 : ∀ y : 𝔼 m, μHE[k] (X ∩ (qS S) ⁻¹' {y}) ≤ T ^ k * μHE[k] (G ∩ f ⁻¹' {y}) :=
    fun y => by
      rw [← hs1 y]
      exact hHφ k _ (fun g hg => hGD hg.1)
  have hV1 : volume G ≤ T ^ (m + k) * volume X := by
    have := hHψ (m + k) X hXsub
    rw [← hGψ, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at this
    simpa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using this
  have hV2 : volume X ≤ T ^ (m + k) * volume G := by
    have := hHφ (m + k) G hGD
    simpa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using this
  -- the linear coarea formula for `X`
  have hcoarea : ∫⁻ y : 𝔼 m, μHE[k] (X ∩ (qS S) ⁻¹' {y}) =
      ENNReal.ofReal (jacGE (qS S)) * volume X := by
    have :=
        AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace
      (n := m + k) (m := m) (by omega) (qS S) hXm.nullMeasurableSet
    simpa [Nat.add_sub_cancel_left, jacGE] using this
  -- Claim 1, almost everywhere on `G`
  have hae : ∀ᵐ x ∂(volume : Measure 𝔼(m + k)).restrict G,
      jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m) ≤ (t : ℝ) ^ m * jacGE (qS S) ∧
        jacGE (qS S) ≤ (t : ℝ) ^ m * jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m) := by
    have hden := ae_restrict_of_ae_restrict_of_subset hGD (ae_exists_mem_near_of_density D)
    filter_upwards [hden, ae_restrict_mem hGm] with x hx hxG
    exact claim1_at hgood' ht (hGD hxG) hx
  set c : ℝ≥0∞ := ENNReal.ofReal (jacGE (qS S)) with hc
  set Ψ := ∫⁻ x in G, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) with hΨ
  set I := ∫⁻ y : 𝔼 m, μHE[k] (G ∩ f ⁻¹' {y}) with hI
  have hΨ1 : Ψ ≤ T ^ m * (c * volume G) := by
    calc Ψ ≤ ∫⁻ _ in G, T ^ m * c := lintegral_mono_ae (hae.mono fun x hx => ofReal_pow_mul_le hx.1)
      _ = T ^ m * (c * volume G) := by rw [setLIntegral_const, mul_assoc]
  have hΨ2 : c * volume G ≤ T ^ m * Ψ := by
    calc c * volume G = ∫⁻ _ in G, c := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in G, T ^ m * ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) :=
          lintegral_mono_ae (hae.mono fun x hx => ofReal_pow_mul_le hx.2)
      _ = T ^ m * Ψ := lintegral_const_mul' _ _ (hTtop m)
  have hIa : I ≤ T ^ k * (c * volume X) := by
    calc I ≤ ∫⁻ y : 𝔼 m, T ^ k * μHE[k] (X ∩ (qS S) ⁻¹' {y}) := lintegral_mono hI1
      _ = T ^ k * ∫⁻ y : 𝔼 m, μHE[k] (X ∩ (qS S) ⁻¹' {y}) := lintegral_const_mul' _ _ (hTtop k)
      _ = T ^ k * (c * volume X) := by rw [hcoarea]
  have hIb : c * volume X ≤ T ^ k * I := by
    rw [← hcoarea]
    calc ∫⁻ y : 𝔼 m, μHE[k] (X ∩ (qS S) ⁻¹' {y}) ≤ ∫⁻ y : 𝔼 m, T ^ k * μHE[k] (G ∩ f ⁻¹' {y}) :=
          lintegral_mono hI2
      _ = T ^ k * I := lintegral_const_mul' _ _ (hTtop k)
  have e : 2 * (m + k) = k + (m + k) + m := by ring
  constructor
  · calc I ≤ T ^ k * (c * volume X) := hIa
      _ ≤ T ^ k * (c * (T ^ (m + k) * volume G)) := by gcongr
      _ = T ^ k * T ^ (m + k) * (c * volume G) := by ring
      _ ≤ T ^ k * T ^ (m + k) * (T ^ m * Ψ) := by gcongr
      _ = T ^ (2 * (m + k)) * Ψ := by rw [e, pow_add, pow_add]; ring
  · calc Ψ ≤ T ^ m * (c * volume G) := hΨ1
      _ ≤ T ^ m * (c * (T ^ (m + k) * volume X)) := by gcongr
      _ = T ^ m * T ^ (m + k) * (c * volume X) := by ring
      _ ≤ T ^ m * T ^ (m + k) * (T ^ k * I) := by gcongr
      _ = T ^ (2 * (m + k)) * I := by rw [e, pow_add, pow_add]; ring

end Piece

end AnalysisBase.GeometricMeasure

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.LinearJacobian

/-!
# The coarea formula for linear maps

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Section 3.4.1, Lemma 3.4 (printed p. 126): for a linear map `L : ℝ^n → ℝ^m` with `m ≤ n` and an
`ℒⁿ`-measurable subset `A ⊆ ℝ^n`,

* (i) `y ↦ H^{n-m}(A ∩ L⁻¹{y})` is `ℒᵐ`-measurable, and
* (ii) `∫_{ℝ^m} H^{n-m}(A ∩ L⁻¹{y}) dy = [[L]] ℒⁿ(A)`.

## Mathematical fidelity

* **Euclidean Hausdorff measure `μHE[d]`:** Mathlib's `MeasureTheory.Measure.hausdorffMeasure d`
  (`μH[d]`) omits the book's normalization factor `α(d) / 2^d`, so for `d ≥ 2` it differs from
  Lebesgue measure on `ℝ^d` by `2^d / α(d) ≠ 1`. Mathlib's Euclidean Hausdorff measure
  `MeasureTheory.Measure.euclideanHausdorffMeasure d` (`μHE[d]`) rescales `μH[d]` by
  `addHaarScalarFactor volume μH[d]` so that `μHE[d] = volume` on `EuclideanSpace ℝ (Fin d)` for
  every `d : ℕ`. Since the book's `H^d` also equals `ℒ^d` on `ℝ^d` (Theorem 2.5, p. 91) and is a
  constant multiple of `μH[d]`, uniqueness of Haar measure implies `μHE[d]` equals the book's
  `H^d` on every subset of every Euclidean space.
* **Lebesgue measurability (`NullMeasurableSet` and `AEMeasurable`):** In Evans–Gariepy,
  "`ℒⁿ`-measurable" and "`ℒᵐ`-measurable" refer to the Lebesgue-completed `σ`-algebras. On Borel
  spaces equipped with `volume`, these are `NullMeasurableSet A volume` for sets and
  `AEMeasurable … volume` for `[0, ∞]`-valued functions. Even for Borel `A`, when
  `0 < rank L < m` the slice map `y ↦ H^{n-m}(A ∩ L⁻¹{y})` need not be Borel `Measurable`
  (the projection of a Borel set can be analytic non-Borel inside `range L`), whereas
  `volume (range L) = 0` makes the slice map `volume`-a.e. zero and hence `AEMeasurable`.
* **Coarea Jacobian `[[L]]`:** By Definition 3.4(ii) and Theorem 3.6(ii) (p. 111; see
  `AnalysisBase.Lp.LinearJacobian`), for `dim F ≤ dim E` any polar decomposition `L = S ∘ O*` has
  `|det S|² = det(L ∘ L*)`, so `[[L]] = |det S| = √(det(L ∘ L*))`. No new definition is introduced:
  the primary theorem writes `[[L]]` intrinsically as `Real.sqrt (LinearMap.det (L ∘ₗ adjoint L))`,
  and `lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_of_polar` gives the `|det S|`
  form directly for any polar factorization.
* **Extended Lebesgue integral:** Both sides take values in `ℝ≥0∞` via `∫⁻`, handling finite and
  infinite `volume A` uniformly (including `0 * ⊤ = 0` when `rank L < m`, as well as `m = 0` and
  `m = n`).
-/

namespace AnalysisBase.Lp

open MeasureTheory Measure Set Module LinearMap
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-- Orthogonal coisometry case of the linear coarea formula: if `O : F →ₗ[ℝ] E` satisfies
`O* ∘ O = id` and `A ⊆ E` is `volume`-null-measurable, then `y ↦ μHE[dim E - dim F](A ∩ (O*)⁻¹{y})`
is `volume`-a.e. measurable and its Lebesgue integral equals `volume A`. -/
private theorem coarea_adjoint_isometry
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {O : F →ₗ[ℝ] E} (hO : adjoint O ∘ₗ O = LinearMap.id)
    {A : Set E} (hA : NullMeasurableSet A volume) :
    AEMeasurable
      (fun y : F => μHE[finrank ℝ E - finrank ℝ F] (A ∩ adjoint O ⁻¹' {y})) volume ∧
    ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (A ∩ adjoint O ⁻¹' {y}) ∂volume = volume A := by
  let K : Submodule ℝ E := LinearMap.ker (adjoint O)
  have hO_apply : ∀ y : F, adjoint O (O y) = y := fun y => by
    change (adjoint O ∘ₗ O) y = y
    rw [hO, LinearMap.id_apply]
  have hO_norm : ∀ y : F, ‖O y‖ = ‖y‖ := fun y => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← adjoint_inner_left, hO_apply]
  have hmemK : ∀ x : E, x - O (adjoint O x) ∈ K := fun x => by
    rw [LinearMap.mem_ker, map_sub, hO_apply, sub_self]
  have horth : ∀ (y : F) (w : K), ⟪O y, (w : E)⟫ = 0 := fun y w => by
    rw [← adjoint_inner_right, LinearMap.mem_ker.mp w.2, inner_zero_right]
  let φLin : WithLp 2 (F × K) ≃ₗ[ℝ] E :=
    { toFun := fun p => O (WithLp.ofLp p).1 + ((WithLp.ofLp p).2 : E)
      map_add' := fun p q => by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        abel
      map_smul' := fun c p => by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul,
          RingHom.id_apply, smul_add]
      invFun := fun x => WithLp.toLp 2 (adjoint O x, ⟨x - O (adjoint O x), hmemK x⟩)
      left_inv := fun p => by
        apply WithLp.ofLp_injective
        ext
        · simp [hO_apply]
        · simp [hO_apply]
      right_inv := fun x => by
        simp }
  let φ : WithLp 2 (F × K) ≃ₗᵢ[ℝ] E :=
    { φLin with
      norm_map' := fun p => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        change ‖O (WithLp.ofLp p).1 + ((WithLp.ofLp p).2 : E)‖ ^ 2 = ‖p‖ ^ 2
        rw [WithLp.prod_norm_sq_eq_of_L2, norm_add_sq_real, horth, mul_zero, add_zero, hO_norm,
          Submodule.norm_coe]
        rfl }
  have hdimK : finrank ℝ K = finrank ℝ E - finrank ℝ F := by
    have h1 : finrank ℝ (F × K) = finrank ℝ E :=
      (WithLp.linearEquiv 2 ℝ (F × K)).symm.finrank_eq.trans φ.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod] at h1
    omega
  let e : F × K ≃ᵐ E := (MeasurableEquiv.toLp 2 (F × K)).trans φ.toMeasurableEquiv
  have he_apply : ∀ (y : F) (w : K), e (y, w) = O y + (w : E) := fun _ _ => rfl
  have he_mp : MeasurePreserving e ((volume : Measure F).prod (volume : Measure K)) volume :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod F K).symm.trans φ.measurePreserving
  have hslice_eq : ∀ y : F,
      μHE[finrank ℝ E - finrank ℝ F] (A ∩ adjoint O ⁻¹' {y}) =
        (volume : Measure K) (Prod.mk y ⁻¹' (e ⁻¹' A)) := by
    intro y
    have hι : Isometry (fun w : K => O y + (w : E)) :=
      Isometry.of_dist_eq fun w₁ w₂ => by simp [dist_eq_norm, add_sub_add_left_eq_sub]
    have himg : (fun w : K => O y + (w : E)) '' (Prod.mk y ⁻¹' (e ⁻¹' A)) =
        A ∩ adjoint O ⁻¹' {y} := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨?_, ?_⟩
        · simpa [he_apply] using hw
        · simp [map_add, hO_apply, LinearMap.mem_ker.mp w.2]
      · rintro ⟨hxA, hxy⟩
        have hxO : adjoint O x = y := by simpa using hxy
        refine ⟨⟨x - O y, hxO ▸ hmemK x⟩, ?_, by simp⟩
        change e (y, ⟨x - O y, hxO ▸ hmemK x⟩) ∈ A
        simpa [he_apply] using hxA
    rw [← hdimK, ← himg, hι.euclideanHausdorffMeasure_image,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have heA : NullMeasurableSet (e ⁻¹' A) ((volume : Measure F).prod (volume : Measure K)) :=
    hA.preimage he_mp.quasiMeasurePreserving
  have hmeas : AEMeasurable (fun y : F => (volume : Measure K) (Prod.mk y ⁻¹' (e ⁻¹' A)))
      volume := by
    obtain ⟨B, hBm, hAB⟩ := heA
    refine (measurable_measure_prodMk_left (ν := (volume : Measure K)) hBm).aemeasurable.congr ?_
    filter_upwards [ae_ae_of_ae_prod hAB.symm] with y hy
    exact measure_congr (Filter.eventuallyEqSet_iff.mpr (by simpa using hy))
  refine ⟨?_, ?_⟩
  · simpa only [hslice_eq] using hmeas
  · simp_rw [hslice_eq]
    rw [← Measure.prod_apply₀ heA, he_mp.measure_preimage_equiv A]

/-- Polar-factorization core for Lemma 3.4: proves both `AEMeasurable` and the integral formula
with factor `|det S|` whenever `L = S ∘ O*` with `O* ∘ O = id`. -/
private theorem coarea_of_polar_aux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) {O : F →ₗ[ℝ] E} {S : F →ₗ[ℝ] F}
    (hO : adjoint O ∘ₗ O = LinearMap.id) (hL : L = S ∘ₗ adjoint O)
    {A : Set E} (hA : NullMeasurableSet A volume) :
    AEMeasurable
      (fun y : F => μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y})) volume ∧
    ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y}) ∂volume =
      ENNReal.ofReal |LinearMap.det S| * volume A := by
  by_cases hdet : LinearMap.det S = 0
  · have hrangeS : (volume : Measure F) (LinearMap.range S : Set F) = 0 :=
      Measure.addHaar_submodule volume (LinearMap.range S)
        (LinearMap.range_lt_top_of_det_eq_zero hdet).ne
    have hsub : {y : F | μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y}) ≠ 0} ⊆
        (LinearMap.range S : Set F) := by
      intro y hy
      by_contra hyS
      apply hy
      have hemp : A ∩ L ⁻¹' {y} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
          not_and]
        intro _ hxL
        apply hyS
        rw [hL, LinearMap.comp_apply] at hxL
        exact ⟨adjoint O x, hxL⟩
      simp [hemp]
    have hae : (fun y : F => μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y})) =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null hsub hrangeS
    refine ⟨measurable_const.aemeasurable.congr hae.symm, ?_⟩
    rw [lintegral_congr_ae hae]
    simp [hdet]
  · obtain ⟨hg_meas, hg_int⟩ := coarea_adjoint_isometry hO hA
    let eSlin : F ≃ₗ[ℝ] F := S.equivOfDetNeZero hdet
    let eS : F ≃L[ℝ] F := eSlin.toContinuousLinearEquiv
    have heS_apply : ∀ y : F, eS y = S y := fun _ => rfl
    have hpre : ∀ z : F, L ⁻¹' {z} = adjoint O ⁻¹' {eS.symm z} := by
      intro z
      ext x
      simp only [mem_preimage, mem_singleton_iff, hL, LinearMap.comp_apply, ← heS_apply]
      exact ⟨fun h => by rw [← h, eS.symm_apply_apply], fun h => by rw [h, eS.apply_symm_apply]⟩
    have hdet_eS : LinearMap.det (eSlin : F →ₗ[ℝ] F) = LinearMap.det S := rfl
    have hdet_symm : LinearMap.det (eSlin.symm : F →ₗ[ℝ] F) ≠ 0 := by
      rw [LinearEquiv.det_coe_symm, hdet_eS]
      exact inv_ne_zero hdet
    have hqmp : QuasiMeasurePreserving eS.symm volume volume :=
      LinearMap.quasiMeasurePreserving volume (eSlin.symm : F →ₗ[ℝ] F) hdet_symm
    simp_rw [hpre]
    refine ⟨hg_meas.comp_quasiMeasurePreserving hqmp, ?_⟩
    set g : F → ℝ≥0∞ := fun y => μHE[finrank ℝ E - finrank ℝ F] (A ∩ adjoint O ⁻¹' {y})
    calc ∫⁻ z : F, g (eS.symm z) ∂volume
        = ∫⁻ y : F, g y ∂(Measure.map (eSlin.symm : F →ₗ[ℝ] F) volume) :=
          (eS.symm.toHomeomorph.measurableEmbedding.lintegral_map g).symm
      _ = ∫⁻ y : F, g y
            ∂(ENNReal.ofReal |(LinearMap.det (eSlin.symm : F →ₗ[ℝ] F))⁻¹| • volume) := by
          rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_symm]
      _ = ENNReal.ofReal |LinearMap.det S| * ∫⁻ y : F, g y ∂volume := by
          rw [lintegral_smul_measure, smul_eq_mul, LinearEquiv.det_coe_symm, hdet_eS, inv_inv]
      _ = ENNReal.ofReal |LinearMap.det S| * volume A := by
          rw [hg_int]

/-- **Measurability of linear coarea slices** (Evans–Gariepy, Lemma 3.4(i), p. 126).
For a linear map `L : E →ₗ[ℝ] F` between finite-dimensional real inner product spaces with
`dim F ≤ dim E` and a Lebesgue (`volume`) null-measurable set `A ⊆ E`, the slice-measure map
`y ↦ μHE[dim E - dim F](A ∩ L⁻¹{y})` is `volume`-a.e. measurable on `F`. -/
theorem aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) (hmn : finrank ℝ F ≤ finrank ℝ E)
    {A : Set E} (hA : NullMeasurableSet A volume) :
    AEMeasurable (fun y : F => μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y})) volume := by
  obtain ⟨S, O, _hS, hO, hL⟩ := exists_polar_decomposition_of_finrank_ge L hmn
  exact (coarea_of_polar_aux L hO hL hA).1

/-- **Coarea formula for linear maps, polar-decomposition form** (Evans–Gariepy, Lemma 3.4(ii),
p. 126). If `L : E →ₗ[ℝ] F` factors as `L = S ∘ O*` with `O* ∘ O = id` and `S` symmetric, and
`A ⊆ E` is `volume`-null-measurable, then
`∫⁻ y, μHE[dim E - dim F](A ∩ L⁻¹{y}) ∂volume = |det S| · volume A`. -/
theorem lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_of_polar
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) {O : F →ₗ[ℝ] E} {S : F →ₗ[ℝ] F}
    (hO : adjoint O ∘ₗ O = LinearMap.id) (_hS : S.IsSymmetric) (hL : L = S ∘ₗ adjoint O)
    {A : Set E} (hA : NullMeasurableSet A volume) :
    ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y}) ∂volume =
      ENNReal.ofReal |LinearMap.det S| * volume A :=
  (coarea_of_polar_aux L hO hL hA).2

/-- **Coarea formula for linear maps** (Evans–Gariepy, Lemma 3.4(ii), p. 126).
For a linear map `L : E →ₗ[ℝ] F` between finite-dimensional real inner product spaces with
`dim F ≤ dim E` and a Lebesgue (`volume`) null-measurable set `A ⊆ E`,
`∫⁻ y, μHE[dim E - dim F](A ∩ L⁻¹{y}) ∂volume = √(det(L ∘ L*)) · volume A`. -/
theorem lintegral_euclideanHausdorffMeasure_inter_preimage_singleton
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) (hmn : finrank ℝ F ≤ finrank ℝ E)
    {A : Set E} (hA : NullMeasurableSet A volume) :
    ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y}) ∂volume =
      ENNReal.ofReal (Real.sqrt (LinearMap.det (L ∘ₗ adjoint L))) * volume A := by
  obtain ⟨S, O, hS, hO, hL⟩ := exists_polar_decomposition_of_finrank_ge L hmn
  rw [(coarea_of_polar_aux L hO hL hA).2, ← abs_det_sq_eq_det_comp_adjoint L O S hO hS hL,
    Real.sqrt_sq (abs_nonneg _)]

/-- **Measurability of linear coarea slices on `ℝ^n → ℝ^m`** (Evans–Gariepy, Lemma 3.4(i), p. 126).
For `m ≤ n`, a linear map `L : ℝ^n →ₗ[ℝ] ℝ^m`, and an `ℒⁿ`-measurable set `A ⊆ ℝ^n`, the map
`y ↦ μHE[n - m](A ∩ L⁻¹{y})` is `ℒᵐ`-measurable. -/
theorem aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace
    {n m : ℕ} (hmn : m ≤ n) (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : NullMeasurableSet A volume) :
    AEMeasurable (fun y => μHE[n - m] (A ∩ L ⁻¹' {y})) volume := by
  simpa [finrank_euclideanSpace_fin] using
    aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton L
      (by simpa [finrank_euclideanSpace_fin] using hmn) hA

/-- **Coarea formula for linear maps on `ℝ^n → ℝ^m`** (Evans–Gariepy, Lemma 3.4(ii), p. 126).
For `m ≤ n`, a linear map `L : ℝ^n →ₗ[ℝ] ℝ^m`, and an `ℒⁿ`-measurable set `A ⊆ ℝ^n`,
`∫⁻ y, μHE[n - m](A ∩ L⁻¹{y}) ∂volume = √(det(L ∘ L*)) · volume A`. -/
theorem lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace
    {n m : ℕ} (hmn : m ≤ n) (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : NullMeasurableSet A volume) :
    ∫⁻ y, μHE[n - m] (A ∩ L ⁻¹' {y}) ∂volume =
      ENNReal.ofReal (Real.sqrt (LinearMap.det (L ∘ₗ adjoint L))) * volume A := by
  simpa [finrank_euclideanSpace_fin] using
    lintegral_euclideanHausdorffMeasure_inter_preimage_singleton L
      (by simpa [finrank_euclideanSpace_fin] using hmn) hA

end AnalysisBase.Lp

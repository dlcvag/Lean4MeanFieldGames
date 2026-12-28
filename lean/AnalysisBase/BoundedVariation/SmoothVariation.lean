/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.TestFieldCalculus
import AnalysisBase.BoundedVariation.SmoothVariationLemmas

/-! # Variation and smooth approximation

The variation of a C¹ function is its integrated gradient norm, including infinite mass.
The proof extends the divergence bound to continuous compactly supported vector fields
and recovers the norm on compact subsets before exhausting the open domain. Normalized
mollification and lower semicontinuity also give strict approximation on the whole space.
For arbitrary open domains, compactly supported smooth partitions give a locally finite
assembly. The finite adjoint pairing identity and summable cutoff errors control its variation.
Taking the errors to zero proves strict approximation on every open set. The source is
Evans–Gariepy, revised edition, §5.1 (the C¹ identity) and §5.2.2, Theorem 5.3 (approximation).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

open SmoothVariationLemmas

noncomputable section

private theorem smooth_pairing_bound {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (hV : variation Ω u ≠ ⊤)
    {φ : E d → E d} (hr : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) {C : ℝ} (hC : 0 < C) (hb : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x in Ω, fderiv ℝ u x (φ x)) ≤ C * (variation Ω u).toReal := by
  let ψ : UnitField d Ω :=
    { val := fun x => -(C⁻¹ • φ x)
      regular := (hr.const_smul C⁻¹).neg
      compact := (hc.smul_left (f := fun _ => C⁻¹)).neg
      inside := (tsupport_neg _).trans_subset ((tsupport_smul_subset_right _ _).trans hs)
      bound := fun x => by
        simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hC]
        exact (mul_le_mul_of_nonneg_left (hb x) (inv_nonneg.mpr hC.le)).trans_eq
          (inv_mul_cancel₀ hC.ne') }
  have hv : (∫ x in Ω, u x * div ψ.val x) ≤ (variation Ω u).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hV).mp
      (le_iSup (fun θ : UnitField d Ω =>
        ENNReal.ofReal (∫ x in Ω, u x * div θ.val x)) ψ)
  rw [mollify_integral_mul_div hΩ hu ψ] at hv
  simp only [ψ, map_neg, map_smul, smul_eq_mul, integral_neg,
    integral_const_mul, neg_neg] at hv
  exact (inv_mul_le_iff₀ hC).mp hv

private theorem smooth_integrable_pairing {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) {φ : E d → E d}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Integrable (fun x => fderiv ℝ u x (φ x)) := by
  have hsupport : tsupport (fun x => fderiv ℝ u x (φ x)) ⊆ tsupport φ := by
    apply closure_mono
    intro x hx hzero
    exact hx (by simp [hzero])
  have hcont := (hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply hφ.continuousOn
  have hglobal := hcont.continuous_of_tsupport_subset hΩ (hsupport.trans hs)
  exact hglobal.integrable_of_hasCompactSupport
    (hc.mono' (fun x hx => hsupport (subset_tsupport _ hx)))

private theorem continuous_pairing_bound {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (hV : variation Ω u ≠ ⊤)
    {φ : E d → E d} (hr : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ x in Ω, fderiv ℝ u x (φ x)) ≤ (variation Ω u).toReal := by
  obtain ⟨ζ, hζ, hζc, hζs, hζb, hζone⟩ := smooth_compact_cutoff_one hc hΩ hs
  have hζφ (x : E d) : ζ x • φ x = φ x := by
    by_cases hx : x ∈ tsupport φ
    · rw [hζone x hx, one_smul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hnorm : IntegrableOn (fun x => ‖fderiv ℝ u x‖) (tsupport ζ) :=
    ((hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).norm.mono hζs).integrableOn_compact hζc
  let A := ∫ x in tsupport ζ, ‖fderiv ℝ u x‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  let M := (variation Ω u).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε / (A + M + 1)
  have hden : 0 < A + M + 1 := by linarith
  have hη : 0 < η := div_pos hε hden
  obtain ⟨g, hg, hclose⟩ :=
    (hc.uniformContinuous_of_continuous hr).exists_contDiff_dist_le hη
  let ψ := fun x => ζ x • g x
  have hψr : ContDiff ℝ 1 ψ := hζ.smul (hg.of_le (by simp))
  have hψc : HasCompactSupport ψ := hζc.smul_right
  have hψs : tsupport ψ ⊆ Ω := (tsupport_smul_subset_left _ _).trans hζs
  have hψb (x : E d) : ‖ψ x‖ ≤ 1 + η := by
    have hgx : ‖g x‖ ≤ 1 + η := by
      have := norm_le_norm_add_const_of_dist_le (hclose x).le
      linarith [hb x]
    calc
      ‖ψ x‖ = ζ x * ‖g x‖ := by simp [ψ, norm_smul, abs_of_nonneg (hζb x).1]
      _ ≤ 1 * (1 + η) := mul_le_mul (hζb x).2 hgx (norm_nonneg _) zero_le_one
      _ = 1 + η := one_mul _
  have herror (x : E d) : ‖φ x - ψ x‖ ≤ η := by
    calc
      ‖φ x - ψ x‖ = ‖ζ x • (φ x - g x)‖ := by rw [smul_sub, hζφ]
      _ = ζ x * ‖φ x - g x‖ := by rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hζb x).1]
      _ ≤ 1 * η := mul_le_mul (hζb x).2 (by simpa [dist_eq_norm, norm_sub_rev]
        using (hclose x).le) (norm_nonneg _) zero_le_one
      _ = η := one_mul _
  have hiφ := smooth_integrable_pairing hΩ hu hr hc hs
  have hiψ := smooth_integrable_pairing hΩ hu hψr.continuous hψc hψs
  have herr : (∫ x in Ω, fderiv ℝ u x (φ x)) -
      (∫ x in Ω, fderiv ℝ u x (ψ x)) ≤ η * A := by
    rw [← integral_sub hiφ.restrict hiψ.restrict]
    have heq : (∫ x in Ω, fderiv ℝ u x (φ x) - fderiv ℝ u x (ψ x)) =
        ∫ x in tsupport ζ, fderiv ℝ u x (φ x) - fderiv ℝ u x (ψ x) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · intro x hx
        have hz : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hf : φ x = 0 := by simpa [hz] using (hζφ x).symm
        simp [ψ, hz, hf]
      · intro x hx
        have hz : ζ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hζs h)
        have hf : φ x = 0 := by simpa [hz] using (hζφ x).symm
        simp [ψ, hz, hf]
    rw [heq]
    calc
      _ ≤ ∫ x in tsupport ζ, η * ‖fderiv ℝ u x‖ := by
        apply integral_mono (hiφ.restrict.sub hiψ.restrict) (hnorm.const_mul η)
        intro x
        dsimp only [Pi.sub_apply]
        rw [← map_sub]
        calc
          _ ≤ ‖fderiv ℝ u x (φ x - ψ x)‖ := le_abs_self _
          _ ≤ ‖fderiv ℝ u x‖ * ‖φ x - ψ x‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ η * ‖fderiv ℝ u x‖ := by
            nlinarith [norm_nonneg (fderiv ℝ u x), herror x]
      _ = η * A := integral_const_mul _ _
  have hψbound := smooth_pairing_bound hΩ hu hV hψr hψc hψs
    (by linarith : 0 < 1 + η) hψb
  have hηbound : η * (A + M) ≤ ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  change (∫ x in Ω, fderiv ℝ u x (φ x)) ≤ M + ε
  change (∫ x in Ω, fderiv ℝ u x (ψ x)) ≤ (1 + η) * M at hψbound
  nlinarith

private theorem smooth_gradient_compact_bound {d : ℕ} {Ω K : Set (E d)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    (∫⁻ x in K, ENNReal.ofReal ‖fderiv ℝ u x‖) ≤ variation Ω u := by
  by_cases hV : variation Ω u = ⊤
  · simp [hV]
  have hd := hu.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hKi : IntegrableOn (fun x => ‖fderiv ℝ u x‖) K :=
    (hd.norm.mono hKΩ).integrableOn_compact hK
  rw [← ofReal_integral_eq_lintegral_ofReal hKi
    (Eventually.of_forall fun x => norm_nonneg _), ENNReal.ofReal_le_iff_le_toReal hV]
  obtain ⟨ζ, hζ, hζc, hζs, hζb, hζone⟩ := smooth_compact_cutoff_one hK hΩ hKΩ
  let G : E d → E d := fun x => (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ u x)
  have hG : ContinuousOn G Ω :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp_continuousOn hd
  have hGn (x : E d) : ‖G x‖ = ‖fderiv ℝ u x‖ :=
    (InnerProductSpace.toDual ℝ (E d)).symm.norm_map _
  have hGa (x : E d) : fderiv ℝ u x (G x) = ‖G x‖ ^ 2 := by
    rw [← InnerProductSpace.toDual_symm_apply]
    exact real_inner_self_eq_norm_sq _
  have hζi : IntegrableOn ζ Ω :=
    (hζ.continuous.integrable_of_hasCompactSupport hζc).restrict
  let V := ∫ x in Ω, ζ x
  have hVn : 0 ≤ V := integral_nonneg fun x => (hζb x).1
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (V + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let φ : E d → E d := fun x => ζ x • ((‖G x‖ + δ)⁻¹ • G x)
  have hden (x : E d) : 0 < ‖G x‖ + δ := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ
  have hφs : tsupport φ ⊆ Ω := (tsupport_smul_subset_left _ _).trans hζs
  have hφc : HasCompactSupport φ := hζc.smul_right
  have hφr : Continuous φ :=
    (hζ.continuous.continuousOn.smul
      (((hG.norm.add continuousOn_const).inv₀ fun x _ => (hden x).ne').smul hG))
      |>.continuous_of_tsupport_subset hΩ hφs
  have hφb (x : E d) : ‖φ x‖ ≤ 1 := by
    have hi : (‖G x‖ + δ)⁻¹ * ‖G x‖ ≤ 1 := by
      rw [inv_mul_le_iff₀ (hden x), mul_one]
      linarith
    calc
      ‖φ x‖ = ζ x * ((‖G x‖ + δ)⁻¹ * ‖G x‖) := by
        simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hζb x).1,
          abs_inv, abs_of_pos (hden x)]
      _ ≤ 1 * 1 := mul_le_mul (hζb x).2 hi (by positivity) zero_le_one
      _ = 1 := one_mul _
  have hp (x : E d) : fderiv ℝ u x (φ x) = ζ x * (‖G x‖ ^ 2 / (‖G x‖ + δ)) := by
    simp only [φ, map_smul, smul_eq_mul, hGa]
    ring
  have hpoint (x : E d) : ζ x * ‖fderiv ℝ u x‖ ≤
      fderiv ℝ u x (φ x) + δ * ζ x := by
    have ht : ‖G x‖ ≤ ‖G x‖ ^ 2 / (‖G x‖ + δ) + δ := by
      rw [← sub_le_iff_le_add, le_div_iff₀ (hden x)]
      nlinarith [sq_nonneg δ]
    rw [hp, ← hGn]
    nlinarith [mul_le_mul_of_nonneg_left ht (hζb x).1]
  have hζdi : IntegrableOn (fun x => ζ x * ‖fderiv ℝ u x‖) Ω := by
    have := mollify_integrable_mul_test hΩ hd.norm hζ.continuous hζc hζs
    change Integrable (fun x => ζ x * ‖fderiv ℝ u x‖) (volume.restrict Ω)
    simpa only [mul_comm] using this.restrict (s := Ω)
  have hφi := (smooth_integrable_pairing hΩ hu hφr hφc hφs).restrict (s := Ω)
  have hKle : (∫ x in K, ‖fderiv ℝ u x‖) ≤ ∫ x in Ω, ζ x * ‖fderiv ℝ u x‖ := by
    calc
      _ = ∫ x in K, ζ x * ‖fderiv ℝ u x‖ :=
        setIntegral_congr_fun hK.measurableSet fun x hx => by rw [hζone x hx, one_mul]
      _ ≤ _ := setIntegral_mono_set hζdi
        (Eventually.of_forall fun x => mul_nonneg (hζb x).1 (norm_nonneg _)) hKΩ.eventuallyLE
  have hΩle : (∫ x in Ω, ζ x * ‖fderiv ℝ u x‖) ≤
      (∫ x in Ω, fderiv ℝ u x (φ x)) + δ * V := by
    calc
      _ ≤ ∫ x in Ω, fderiv ℝ u x (φ x) + δ * ζ x :=
        integral_mono hζdi (hφi.add (hζi.const_mul δ)) hpoint
      _ = _ := by rw [integral_add hφi (hζi.const_mul δ), integral_const_mul]
  have hbound := continuous_pairing_bound hΩ hu hV hφr hφc hφs hφb
  have hδV : δ * V ≤ ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < V + 1)]
    linarith
  linarith

/-- The variation of a C¹ function on an open set is its integrated gradient norm. -/
theorem variation_eq_lintegral_fderiv {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    variation Ω u = ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖ := by
  apply le_antisymm (mollify_variation_le_lintegral_fderiv_norm hΩ hu)
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let K : ℕ → Set (E d) := fun n => Subtype.val '' compactCovering Ω n
  have hKc (n : ℕ) : IsCompact (K n) :=
    (isCompact_compactCovering Ω n).image continuous_subtype_val
  have hKΩ (n : ℕ) : K n ⊆ Ω := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hKm : Monotone K := fun _ _ hmn => image_mono (compactCovering_subset Ω hmn)
  have hKU : ⋃ n, K n = Ω := by
    simp only [K, ← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
  conv_lhs => rw [← hKU, setLIntegral_iUnion_of_directed _ hKm.directed_le]
  exact iSup_le fun n => smooth_gradient_compact_bound hΩ (hKc n) (hKΩ n) hu

/-- On the whole Euclidean space, normalized mollifiers give smooth strict BV approximation.
The open-domain construction below extends this to domains with arbitrary boundaries. -/
theorem smooth_strict_approximation_univ {d : ℕ} {u : E d → ℝ} (hu : MemBV univ u) :
    ∃ v : ℕ → E d → ℝ,
      (∀ n, MemBV univ (v n) ∧ ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (v n)) ∧
      Tendsto (fun n => eLpNorm (v n - u) 1 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => variation univ (v n)) atTop (𝓝 (variation univ u)) := by
  have hui : Integrable u volume := by simpa using hu.1
  have happ (n : ℕ) := mollify_small_l1 hui
    (show (0 : ℝ) < 1 by positivity)
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  choose η hηr hηerr using happ
  let v : ℕ → E d → ℝ := fun n =>
    (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hvint (n : ℕ) : Integrable (v n) volume :=
    (η n).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hui
  have hvsmooth (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (v n) :=
    (η n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((η n).contDiff_normed (n := (⊤ : ℕ∞))) hui.locallyIntegrable
  have hvvar (n : ℕ) : variation univ (v n) ≤ variation univ u := by
    simpa [v, Set.indicator_univ] using
      mollify_variation_le (ω := univ) MeasurableSet.univ (subset_refl univ)
        hu.1 (η n) (fun _ _ _ _ => mem_univ _)
  have hvBV (n : ℕ) : MemBV univ (v n) :=
    ⟨by simpa using hvint n, (hvvar n).trans_lt hu.2⟩
  have herror (n : ℕ) : eLpNorm (v n - u) 1 volume ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [eLpNorm_one_eq_lintegral_enorm
      ((hvint n).aestronglyMeasurable.sub hui.aestronglyMeasurable)]
    exact hηerr n
  have hL1 : Tendsto (fun n => eLpNorm (v n - u) 1 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ?_ (fun _ => bot_le) herror
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨v, fun n => ⟨hvBV n, hvsmooth n⟩, hL1, ?_⟩
  have hlocal (K : Set (E d)) :
      Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict K)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun _ => bot_le) (fun n => eLpNorm_restrict_le (v n - u) 1 volume K)
  exact tendsto_of_le_liminf_of_limsup_le
    (mollify_variation_lsc isOpen_univ hvBV (IntegrableOn.locallyIntegrableOn hu.1)
      (fun K _ _ => hlocal K))
    (limsup_le_of_le (h := Eventually.of_forall hvvar))


/-! ## Finite pairing for the open-domain construction -/

private theorem partition_div_compact {d : ℕ} {ψ : E d → E d}
    (hψ : HasCompactSupport ψ) : HasCompactSupport (div ψ) :=
  HasCompactSupport.of_support_subset_isCompact hψ fun _ hx =>
    by_contra fun h => hx (div_eq_zero_of_notMem_tsupport_field h)

private theorem partition_div_sum {d N : ℕ} {ψ : ℕ → E d → E d}
    (hψ : ∀ i, ContDiff ℝ 1 (ψ i)) (x : E d) :
    div (fun y => ∑ i ∈ Finset.range N, ψ i y) x =
      ∑ i ∈ Finset.range N, div (ψ i) x := by
  have hp (i : ℕ) (j : Fin d) : DifferentiableAt ℝ (fun y => ψ i y j) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hψ i)).differentiable (by simp) x
  simp only [div, coordDeriv]
  have he (j : Fin d) : (fun y => (∑ i ∈ Finset.range N, ψ i y) j) =
      fun y => ∑ i ∈ Finset.range N, ψ i y j := by
    funext y
    exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) _ _
  simp_rw [he, fderiv_fun_sum (fun i _ => hp i _), sum_apply]
  exact Finset.sum_comm

private theorem partition_integrable_mul {d : ℕ} {u f : E d → ℝ}
    (hu : Integrable u volume) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun x => u x * f x) := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  exact hu.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hM)

/-- A single weighted convolution transfers to the divergence of an averaged test field. -/
private theorem partition_single_pairing {d : ℕ} {u ζ : E d → ℝ}
    (hu : Integrable u volume) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    {Ω : Set (E d)} (φ : UnitField d Ω) (η : ContDiffBump (0 : E d)) :
    (∫ x, ζ x * (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x *
      div φ.val x) =
      (∫ x, u x * div (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => ζ y • φ.val y)) x) -
      ∫ x, (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x *
        fderiv ℝ ζ x (φ.val x) := by
  let w := η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hw : Integrable w volume :=
    η.integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hu
  have hD : Continuous (fun x => fderiv ℝ ζ x (φ.val x)) :=
    (hζ.continuous_fderiv (by simp)).clm_apply φ.regular.continuous
  have hDc : HasCompactSupport (fun x => fderiv ℝ ζ x (φ.val x)) :=
    HasCompactSupport.of_support_subset_isCompact φ.compact fun x hx => by
      by_contra h
      exact hx (by simp [image_eq_zero_of_notMem_tsupport h])
  have hA : Integrable (fun x => w x * (ζ x * div φ.val x)) :=
    partition_integrable_mul hw (hζ.continuous.mul (mollify_continuous_div φ)) hζc.mul_right
  have hB : Integrable (fun x => w x * fderiv ℝ ζ x (φ.val x)) :=
    partition_integrable_mul hw hD hDc
  have hadj := mollify_adjoint hu (continuous_div_of_contDiff (hζ.smul φ.regular))
    (partition_div_compact hζc.smul_right) η
  simp_rw [← mollify_div_convolution (hζ.smul φ.regular) hζc.smul_right η] at hadj
  change (∫ x, w x * div (fun y => ζ y • φ.val y) x) = _ at hadj
  simp_rw [mollify_div_mul hζ φ.regular, mul_add] at hadj
  change (∫ x, w x * (ζ x * div φ.val x) +
    w x * fderiv ℝ ζ x (φ.val x)) = _ at hadj
  rw [integral_add hA hB] at hadj
  change (∫ x, w x * (ζ x * div φ.val x)) +
    (∫ x, w x * fderiv ℝ ζ x (φ.val x)) =
    (∫ x, u x * div (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun y => ζ y • φ.val y)) x) at hadj
  rw [← hadj, add_sub_cancel_right]
  apply integral_congr_ae
  filter_upwards with x
  change ζ x * w x * div φ.val x = w x * (ζ x * div φ.val x)
  ring

/-- The finite pairing identity, including the cancellation of the cutoff derivatives. -/
private theorem partition_finite_pairing {d N : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} (hu : Integrable u volume) {ζ : ℕ → E d → ℝ}
    (hζ : ∀ i, ContDiff ℝ 1 (ζ i)) (hζc : ∀ i, HasCompactSupport (ζ i))
    (φ : UnitField d Ω) (η : ℕ → ContDiffBump (0 : E d))
    (hN : ∀ᶠ y in 𝓝ˢ (tsupport φ.val),
      (∀ i, N ≤ i → ζ i y = 0) ∧ (∑ i ∈ Finset.range N, ζ i y) = 1) :
    let w := fun i => (η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    let Ψ := fun x => ∑ i ∈ Finset.range N,
      ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => ζ i y • φ.val y)) x
    (∫ x in Ω, (∑ᶠ i, ζ i x * w i x) * div φ.val x) =
      (∫ x, u x * div Ψ x) -
      ∑ i ∈ Finset.range N, ∫ x, (w i x - u x) * fderiv ℝ (ζ i) x (φ.val x) := by
  classical
  dsimp only
  let w := fun i => (η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  let F := fun i => (η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (fun y => ζ i y • φ.val y)
  let D := fun i x => fderiv ℝ (ζ i) x (φ.val x)
  have hw (i : ℕ) : Integrable (w i) volume :=
    (η i).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hu
  have hF (i : ℕ) : ContDiff ℝ 1 (F i) :=
    (hζc i).smul_right.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (η i).integrable_normed.locallyIntegrable ((hζ i).smul φ.regular)
  have hFc (i : ℕ) : HasCompactSupport (F i) :=
    (η i).hasCompactSupport_normed.convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) (hζc i).smul_right
  have hD (i : ℕ) : Continuous (D i) :=
    ((hζ i).continuous_fderiv (by simp)).clm_apply φ.regular.continuous
  have hDc (i : ℕ) : HasCompactSupport (D i) :=
    HasCompactSupport.of_support_subset_isCompact φ.compact fun x hx => by
      by_contra h
      exact hx (by simp [D, image_eq_zero_of_notMem_tsupport h])
  have hA (i : ℕ) : Integrable (fun x => ζ i x * w i x * div φ.val x) :=
    (partition_integrable_mul (hw i)
      ((hζ i).continuous.mul (mollify_continuous_div φ)) (hζc i).mul_right).congr
        (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; ring)
  have hB (i : ℕ) : Integrable (fun x => u x * div (F i) x) :=
    partition_integrable_mul hu (continuous_div_of_contDiff (hF i)) (partition_div_compact (hFc i))
  have hWD (i : ℕ) : Integrable (fun x => w i x * D i x) :=
    partition_integrable_mul (hw i) (hD i) (hDc i)
  have hUD (i : ℕ) : Integrable (fun x => u x * D i x) :=
    partition_integrable_mul hu (hD i) (hDc i)
  have hcancel : (∑ i ∈ Finset.range N, ∫ x, u x * D i x) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => hUD i)]
    have hz (x : E d) : (∑ i ∈ Finset.range N, u x * D i x) = 0 := by
      rw [← Finset.mul_sum]
      have he := partition_derivative_cancellation hζ (hN.mono fun _ hy => hy.2) x
      change (∑ i ∈ Finset.range N, D i x) = 0 at he
      rw [he, mul_zero]
    simp_rw [hz, integral_zero]
  have herr : (∑ i ∈ Finset.range N, ∫ x, (w i x - u x) * D i x) =
      ∑ i ∈ Finset.range N, ∫ x, w i x * D i x := by
    simp_rw [sub_mul, integral_sub (hWD _) (hUD _)]
    rw [Finset.sum_sub_distrib, hcancel, sub_zero]
  change (∫ x in Ω, (∑ᶠ i, ζ i x * w i x) * div φ.val x) =
    (∫ x, u x * div (fun y => ∑ i ∈ Finset.range N, F i y) x) -
      ∑ i ∈ Finset.range N, ∫ x, (w i x - u x) * D i x
  rw [herr, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · calc
      (∫ x, (∑ᶠ i, ζ i x * w i x) * div φ.val x) =
          ∫ x, ∑ i ∈ Finset.range N, ζ i x * w i x * div φ.val x := by
            apply integral_congr_ae
            filter_upwards with x
            rw [← Finset.sum_mul]
            by_cases hx : x ∈ tsupport φ.val
            · have hy := (eventually_nhdsSet_iff_forall.mp hN x hx).self_of_nhds
              congr 1
              apply finsum_eq_sum_of_support_subset
              intro i hi
              by_contra hn
              have hiN : N ≤ i := Nat.le_of_not_gt (by simpa using hn)
              exact hi (by simp [hy.1 i hiN])
            · simp [mollify_div_vanishes φ hx]
      _ = ∑ i ∈ Finset.range N,
          ((∫ x, u x * div (F i) x) - ∫ x, w i x * D i x) := by
            rw [integral_finsetSum _ (fun i _ => hA i)]
            exact Finset.sum_congr rfl fun i _ =>
              partition_single_pairing hu (hζ i) (hζc i) φ (η i)
      _ = (∫ x, u x * div (fun y => ∑ i ∈ Finset.range N, F i y) x) -
          ∑ i ∈ Finset.range N, ∫ x, w i x * D i x := by
            rw [Finset.sum_sub_distrib, ← integral_finsetSum _ (fun i _ => hB i)]
            simp_rw [partition_div_sum hF, Finset.mul_sum]
  · intro x hx
    simp [mollify_div_vanishes φ (fun h => hx (φ.inside h))]

/-! ## Global L¹ estimate for the locally finite assembly -/

private theorem partition_error_le_tsum {d : ℕ} {ζ w : ℕ → E d → ℝ}
    {u : E d → ℝ} {x : E d}
    (hζ : ∀ i, 0 ≤ ζ i x ∧ ζ i x ≤ 1)
    (hloc : ∃ N, (∀ i, N ≤ i → ζ i x = 0) ∧
      (∑ i ∈ Finset.range N, ζ i x) = 1) :
    ‖(∑ᶠ i, ζ i x * w i x) - u x‖ₑ ≤ ∑' i, ‖w i x - u x‖ₑ := by
  classical
  obtain ⟨N, hz, hs⟩ := hloc
  have hv : (∑ᶠ i, ζ i x * w i x) = ∑ i ∈ Finset.range N, ζ i x * w i x := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra hn
    have hiN : N ≤ i := Nat.le_of_not_gt (by simpa using hn)
    exact hi (by simp [hz i hiN])
  have he : (∑ i ∈ Finset.range N, ζ i x * w i x) - u x =
      ∑ i ∈ Finset.range N, ζ i x * (w i x - u x) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [hv, he]
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (ENNReal.sum_le_tsum _))
  rw [enorm_mul]
  have hi : ‖ζ i x‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal (hζ i).1]
    simpa using ENNReal.ofReal_le_ofReal (hζ i).2
  simpa only [one_mul] using mul_le_mul' hi (le_refl ‖w i x - u x‖ₑ)

/-- Summable global smoothing errors control the assembled approximation in L¹. -/
private theorem partition_l1_bound {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {ζ w : ℕ → E d → ℝ} {u : E d → ℝ}
    (hζs : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (ζ i))
    (hws : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (w i))
    (hζnn : ∀ i x, 0 ≤ ζ i x)
    (hsum : ∀ N x, (∑ i ∈ Finset.range N, ζ i x) ≤ 1)
    (hloc : ∀ x ∈ Ω, ∃ N, ∀ᶠ y in 𝓝 x,
      (∀ i, N ≤ i → ζ i y = 0) ∧ (∑ i ∈ Finset.range N, ζ i y) = 1)
    (hu : Integrable u volume) {ε : ℕ → ℝ≥0∞}
    (herr : ∀ i, (∫⁻ x, ‖w i x - u x‖ₑ) ≤ ε i)
    (hε : (∑' i, ε i) < ⊤) :
    IntegrableOn (fun x => ∑ᶠ i, ζ i x * w i x) Ω ∧
      eLpNorm ((fun x => ∑ᶠ i, ζ i x * w i x) - u) 1 (volume.restrict Ω)
        ≤ ∑' i, ε i := by
  classical
  let v : E d → ℝ := fun x => ∑ᶠ i, ζ i x * w i x
  change IntegrableOn v Ω ∧ eLpNorm (v - u) 1 (volume.restrict Ω) ≤ ∑' i, ε i
  have hv : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v Ω := by
    apply partition_smooth_sum hζs hws
    intro x hx
    obtain ⟨N, hN⟩ := hloc x hx
    exact ⟨N, hN.mono (fun _ hy => hy.1)⟩
  have hm : AEStronglyMeasurable (v - u) (volume.restrict Ω) :=
    (hv.continuousOn.aestronglyMeasurable hΩ.measurableSet).sub
      hu.aestronglyMeasurable.restrict
  have hp (x : E d) (hx : x ∈ Ω) :
      ‖v x - u x‖ₑ ≤ ∑' i, ‖w i x - u x‖ₑ := by
    apply partition_error_le_tsum
    · intro i
      refine ⟨hζnn i x, ?_⟩
      exact (Finset.single_le_sum (fun j _ => hζnn j x)
        (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (hsum (i + 1) x)
    · obtain ⟨N, hN⟩ := hloc x hx
      exact ⟨N, hN.self_of_nhds⟩
  have hb : (∫⁻ x in Ω, ‖v x - u x‖ₑ) ≤ ∑' i, ε i := by
    calc
      (∫⁻ x in Ω, ‖v x - u x‖ₑ) ≤ ∫⁻ x in Ω, ∑' i, ‖w i x - u x‖ₑ :=
        setLIntegral_mono' hΩ.measurableSet hp
      _ = ∑' i, ∫⁻ x in Ω, ‖w i x - u x‖ₑ :=
        lintegral_tsum (fun i =>
          ((hws i).continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable).restrict.enorm)
      _ ≤ ∑' i, ε i := ENNReal.tsum_le_tsum (fun i =>
        (setLIntegral_le_lintegral Ω (fun x => ‖w i x - u x‖ₑ)).trans (herr i))
  have hi : Integrable (v - u) (volume.restrict Ω) :=
    ⟨hm, hasFiniteIntegral_iff_enorm.mpr (hb.trans_lt hε)⟩
  refine ⟨?_, ?_⟩
  · change Integrable v (volume.restrict Ω)
    convert hi.add (hu.restrict (s := Ω)) using 1
    ext x
    simp
  · rw [eLpNorm_one_eq_lintegral_enorm hm]
    exact hb

/-! ## Summable cutoff errors and the variation estimate -/

private theorem partition_pairing_bound {d : ℕ} {Ω : Set (E d)} {u : E d → ℝ}
    (hV : variation Ω u ≠ ⊤) {ψ : E d → E d} (hr : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) {C : ℝ}
    (hC : 0 < C) (hb : ∀ x, ‖ψ x‖ ≤ C) :
    (∫ x in Ω, u x * div ψ x) ≤ C * (variation Ω u).toReal := by
  let φ : UnitField d Ω :=
    { val := fun x => C⁻¹ • ψ x
      regular := hr.const_smul C⁻¹
      compact := hc.smul_left (f := fun _ => C⁻¹)
      inside := (tsupport_smul_subset_right _ _).trans hs
      bound := fun x => by
        simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hC]
        exact (mul_le_mul_of_nonneg_left (hb x) (inv_nonneg.mpr hC.le)).trans_eq
          (inv_mul_cancel₀ hC.ne') }
  have hv : (∫ x in Ω, u x * div φ.val x) ≤ (variation Ω u).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hV).mp
      (le_iSup (fun θ : UnitField d Ω =>
        ENNReal.ofReal (∫ x in Ω, u x * div θ.val x)) φ)
  have he : (∫ x in Ω, u x * div φ.val x) =
      C⁻¹ * (∫ x in Ω, u x * div ψ x) := by
    change (∫ x in Ω, u x * div (fun y => C⁻¹ • ψ y) x) = _
    simp_rw [mollify_div_mul (ζ := fun _ => C⁻¹) contDiff_const hr]
    simp only [fderiv_const_apply, zero_apply, add_zero]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [he] at hv
  exact (inv_mul_le_iff₀ hC).mp hv

/-- A small L¹ error absorbs the derivative of its cutoff. -/
private theorem partition_cutoff_error {d : ℕ} {Ω : Set (E d)}
    {ζ w u : E d → ℝ} {M q : ℝ} (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hζ : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (φ : UnitField d Ω)
    (herr : (∫⁻ x, ‖w x - u x‖ₑ) ≤ ENNReal.ofReal (q / (M + 1))) :
    ‖∫ x, (w x - u x) * fderiv ℝ ζ x (φ.val x)‖ ≤ q := by
  have hpoint (x : E d) : ‖fderiv ℝ ζ x (φ.val x)‖ ≤ M :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul (hζ x) (φ.bound x) (norm_nonneg _) hM).trans_eq (mul_one M))
  have hprod : M * (q / (M + 1)) ≤ q := by
    have hden : 0 < M + 1 := by positivity
    have hfrac : 0 ≤ q / (M + 1) := div_nonneg hq hden.le
    have he : (M + 1) * (q / (M + 1)) = q := by field_simp
    nlinarith
  have hb : ‖∫ x, (w x - u x) * fderiv ℝ ζ x (φ.val x)‖ₑ ≤ ENNReal.ofReal q := by
    calc
      ‖∫ x, (w x - u x) * fderiv ℝ ζ x (φ.val x)‖ₑ ≤
          ∫⁻ x, ‖(w x - u x) * fderiv ℝ ζ x (φ.val x)‖ₑ :=
            enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ x, ENNReal.ofReal M * ‖w x - u x‖ₑ := by
            apply lintegral_mono
            intro x
            dsimp only
            rw [enorm_mul, mul_comm]
            exact mul_le_mul' (by simpa only [← ofReal_norm] using
              ENNReal.ofReal_le_ofReal (hpoint x)) le_rfl
      _ = ENNReal.ofReal M * (∫⁻ x, ‖w x - u x‖ₑ) :=
            lintegral_const_mul' _ _ (by simp)
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (q / (M + 1)) := mul_le_mul' le_rfl herr
      _ ≤ ENNReal.ofReal q := by
            rw [← ENNReal.ofReal_mul hM]
            exact ENNReal.ofReal_le_ofReal hprod
  exact (ENNReal.ofReal_le_ofReal_iff hq).mp (by simpa only [ofReal_norm] using hb)

/-- One smooth approximant with a prescribed L¹ error and variation excess. -/
private theorem smooth_approximation_estimate {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E d → ℝ,
      MemBV Ω v ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v Ω ∧
      eLpNorm (v - u) 1 (volume.restrict Ω) ≤ ENNReal.ofReal ε ∧
      variation Ω v ≤ ENNReal.ofReal ((1 + ε) * (variation Ω u).toReal + ε) := by
  classical
  let u₀ := Ω.indicator u
  have hu₀ : Integrable u₀ volume := (integrable_indicator_iff hΩ.measurableSet).mpr hu.1
  obtain ⟨ζ, hζ, hsum, hloc⟩ := smooth_open_partition hΩ
  have hζs (i : ℕ) := (hζ i).1
  have hζ1 (i : ℕ) : ContDiff ℝ 1 (ζ i) := (hζs i).of_le (by simp)
  have hζc (i : ℕ) := (hζ i).2.1
  have hζin (i : ℕ) := (hζ i).2.2.1
  have hζnn (i : ℕ) := (hζ i).2.2.2
  obtain ⟨η, q, M, hq, hqsum, hqsumE, hM, hηin, hηunif, hηerr⟩ :=
    mollify_partition_choice hΩ hu₀ hζ1 hζc hζin hε
  let w := fun i => (η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₀
  let v : E d → ℝ := fun x => ∑ᶠ i, ζ i x * w i x
  have hw (i : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (w i) :=
    (η i).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((η i).contDiff_normed (n := (⊤ : ℕ∞))) hu₀.locallyIntegrable
  have hvs : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v Ω := by
    apply partition_smooth_sum hζs hw
    intro x hx
    obtain ⟨N, hN⟩ := hloc x hx
    exact ⟨N, hN.mono fun _ hy => hy.1⟩
  have hL1 := partition_l1_bound hΩ hζs hw hζnn hsum hloc hu₀
    (fun i => (hηerr i).2) (by rw [hqsumE]; exact ENNReal.ofReal_lt_top)
  have hL1u : eLpNorm (v - u) 1 (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
    have heq : v - u =ᵐ[volume.restrict Ω] v - u₀ := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      simp [u₀, hx]
    rw [eLpNorm_congr_ae heq]
    exact hL1.2.trans_eq hqsumE
  have hqfinite (N : ℕ) : (∑ i ∈ Finset.range N, q i) ≤ ε := by
    simpa only [hqsum.tsum_eq] using
      hqsum.summable.sum_le_tsum (Finset.range N) (fun i _ => (hq i).le)
  have hvar : variation Ω v ≤
      ENNReal.ofReal ((1 + ε) * (variation Ω u).toReal + ε) := by
    refine iSup_le fun φ => ?_
    obtain ⟨N, hN⟩ := partition_compact_range φ.compact φ.inside hloc
    let Ψ := fun x => ∑ i ∈ Finset.range N,
      ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => ζ i y • φ.val y)) x
    obtain ⟨hΨr, hΨc, hΨin⟩ :=
      mollify_partition_field_regular (N := N) hζ1 hζc φ η (fun i => hηin i φ.val)
    have hΨbound (x : E d) : ‖Ψ x‖ ≤ 1 + ε :=
      (mollify_partition_field_bound (fun i => (hζ1 i).continuous) hζc hζnn
        (hsum N) φ.regular.continuous φ.bound η hηunif x).trans
          (add_le_add le_rfl (hqfinite N))
    have hp := partition_pairing_bound hu.2.ne hΨr hΨc hΨin
      (show 0 < 1 + ε by positivity) hΨbound
    have he := partition_finite_pairing hu₀ hζ1 hζc φ η hN
    have hglobal : (∫ x, u₀ x * div Ψ x) = ∫ x in Ω, u x * div Ψ x := by
      rw [← integral_indicator hΩ.measurableSet]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ Ω <;> simp [u₀, hx]
    have herr (i : ℕ) :
        -(∫ x, (w i x - u₀ x) * fderiv ℝ (ζ i) x (φ.val x)) ≤ q i :=
      (neg_le_abs _).trans (partition_cutoff_error (hM i).1 (hq i).le
        (hM i).2 φ (hηerr i).1)
    have herrsum :
        -(∑ i ∈ Finset.range N, ∫ x, (w i x - u₀ x) *
          fderiv ℝ (ζ i) x (φ.val x)) ≤ ε := by
      rw [← Finset.sum_neg_distrib]
      exact (Finset.sum_le_sum fun i _ => herr i).trans (hqfinite N)
    change (∫ x in Ω, v x * div φ.val x) = (∫ x, u₀ x * div Ψ x) -
      ∑ i ∈ Finset.range N, ∫ x, (w i x - u₀ x) *
        fderiv ℝ (ζ i) x (φ.val x) at he
    rw [hglobal] at he
    apply ENNReal.ofReal_le_ofReal
    change (∫ x in Ω, u x * div Ψ x) ≤ (1 + ε) * (variation Ω u).toReal at hp
    rw [he]
    linarith
  exact ⟨v, ⟨hL1.1, hvar.trans_lt ENNReal.ofReal_lt_top⟩, hvs, hL1u, hvar⟩

/-- Every BV function on an open set is a strict limit of BV functions smooth on that set:
L¹ convergence together with convergence of the variations. -/
theorem smooth_strict_approximation {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) :
    ∃ v : ℕ → E d → ℝ,
      (∀ n, MemBV Ω (v n) ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (v n) Ω) ∧
      Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => variation Ω (v n)) atTop (𝓝 (variation Ω u)) := by
  have happ (n : ℕ) := smooth_approximation_estimate hΩ hu
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  choose v hvBV hvs hL1err hvvar using happ
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hL1 : Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ?_ (fun _ => bot_le) hL1err
    simpa using ENNReal.tendsto_ofReal hε
  have hlocal (K : Set (E d)) (hKΩ : K ⊆ Ω) :
      Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict K)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun _ => bot_le) (fun n =>
        eLpNorm_mono_measure (v n - u) (Measure.restrict_mono hKΩ le_rfl))
  have hupper : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((1 + 1 / ((n : ℝ) + 1)) * (variation Ω u).toReal + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (variation Ω u)) := by
    have hr : Tendsto (fun n : ℕ =>
        (1 + 1 / ((n : ℝ) + 1)) * (variation Ω u).toReal + 1 / ((n : ℝ) + 1))
        atTop (𝓝 ((1 + (0 : ℝ)) * (variation Ω u).toReal + 0)) :=
      ((tendsto_const_nhds.add hε).mul_const _).add hε
    simpa only [add_zero, one_mul, ENNReal.ofReal_toReal hu.2.ne] using
      ENNReal.tendsto_ofReal hr
  refine ⟨v, fun n => ⟨hvBV n, hvs n⟩, hL1, ?_⟩
  exact tendsto_of_le_liminf_of_limsup_le
    (mollify_variation_lsc hΩ hvBV (IntegrableOn.locallyIntegrableOn hu.1)
      (fun K _ hKΩ => hlocal K hKΩ))
    ((limsup_le_limsup (Eventually.of_forall hvvar)).trans_eq hupper.limsup_eq)

end

end AnalysisBase.BoundedVariation

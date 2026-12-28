/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.StructureFields
import AnalysisBase.BoundedVariation.TestFieldCalculus
import AnalysisBase.FunctionalAnalysis.LocalExtension
import AnalysisBase.FunctionalAnalysis.VectorRieszOpen

/-!
# The functional `φ ↦ -∫_U f div φ` on `C¹_c(U; ℝⁿ)`

Evans–Gariepy, revised edition, Theorem 5.1, proof, printed p. 195. For `f ∈ BV_loc(U)` the
functional `Λ φ = -∫_U f div φ` is linear on the `C¹` fields with compact support in `U` and
bounded on the fields supported in a fixed compact set. Here `U` is read as the locally compact
space `↥U`, the `C¹` fields are the subspace `fieldSub U` of `C_c(↥U, ℝⁿ)`, and the local bound
and the density of `fieldSub U` give the extension of `Λ` to `C_c(↥U, ℝⁿ)`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal ContDiff CompactlySupported

namespace AnalysisBase.BoundedVariation

section Functional

variable {d : ℕ} {U : Set (E d)}

theorem extZero_add (g h : C_c(↥U, E d)) : extZero (g + h) = extZero g + extZero h := by
  funext x
  by_cases hx : x ∈ U
  · simp [extZero_of_mem _ hx]
  · simp [extZero_of_notMem _ hx]

theorem extZero_smul (c : ℝ) (g : C_c(↥U, E d)) : extZero (c • g) = c • extZero g := by
  funext x
  by_cases hx : x ∈ U
  · simp [extZero_of_mem _ hx]
  · simp [extZero_of_notMem _ hx]

theorem extZero_zero : extZero (0 : C_c(↥U, E d)) = 0 := by
  funext x
  by_cases hx : x ∈ U
  · simp [extZero_of_mem _ hx]
  · simp [extZero_of_notMem _ hx]

variable (U) in
/-- The `C¹` fields with compact support in `U`, as a subspace of `C_c(↥U, ℝⁿ)`. -/
def fieldSub : Submodule ℝ C_c(↥U, E d) where
  carrier := {g | ContDiff ℝ 1 (extZero g)}
  zero_mem' := by
    show ContDiff ℝ 1 (extZero (0 : C_c(↥U, E d)))
    rw [extZero_zero]; exact contDiff_const
  add_mem' := fun {g h} hg hh => by
    show ContDiff ℝ 1 (extZero (g + h))
    rw [extZero_add]; exact ContDiff.add hg hh
  smul_mem' := fun c g hg => by
    show ContDiff ℝ 1 (extZero (c • g))
    rw [extZero_smul]; exact ContDiff.const_smul c hg

theorem div_add' {φ ψ : E d → E d} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) :
    div (φ + ψ) = div φ + div ψ := by
  funext x
  have hfc (i : Fin d) : DifferentiableAt ℝ (fun y => φ y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ).differentiable (by simp) x
  have hgc (i : Fin d) : DifferentiableAt ℝ (fun y => ψ y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hψ).differentiable (by simp) x
  change (∑ i, (fderiv ℝ (fun y => φ y i + ψ y i) x) _) = _
  simp_rw [fun i => fderiv_fun_add (hfc i) (hgc i)]
  simp [div, coordDeriv, Finset.sum_add_distrib]

theorem div_smul' {φ : E d → E d} (hφ : ContDiff ℝ 1 φ) (c : ℝ) :
    div (c • φ) = c • div φ := by
  funext x
  have hfc (i : Fin d) : DifferentiableAt ℝ (fun y => φ y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ).differentiable (by simp) x
  change (∑ i, (fderiv ℝ (fun y => c * φ y i) x) _) = _
  simp_rw [fderiv_const_mul (hfc _)]
  simp [div, coordDeriv, Finset.mul_sum]

/-- `f * div φ` is integrable on `U` when `f` is locally integrable on `U` and `φ` is a `C¹` field
with compact support in `U`. -/
theorem integrable_mul_div_of_locallyIntegrableOn {f : E d → ℝ}
    (hfloc : LocallyIntegrableOn f U volume) {φ : E d → E d} (hφ : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun x => f x * div φ x) (volume.restrict U) := by
  have hfK : IntegrableOn f (tsupport φ) volume := hfloc.integrableOn_compact_subset hs hk
  have hdc : Continuous (div φ) := continuous_div_of_contDiff hφ
  have hdk : HasCompactSupport (div φ) :=
    HasCompactSupport.intro hk (fun x hx => div_eq_zero_of_notMem_tsupport_field hx)
  obtain ⟨C, hC⟩ := hdc.bounded_above_of_compact_support hdk
  have h1 : IntegrableOn (fun x => f x * div φ x) (tsupport φ) volume :=
    hfK.mul_bdd hdc.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have h2 : Integrable (fun x => f x * div φ x) volume :=
    (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) (fun x hx => by
      by_contra hxs
      exact hx (by simp [div_eq_zero_of_notMem_tsupport_field hxs]))).1 h1
  exact h2.restrict

variable {f : E d → ℝ}

/-- The functional `Λ φ = -∫_U f div φ` on the `C¹` fields with compact support in `U`. -/
noncomputable def Lam (hfloc : LocallyIntegrableOn f U volume) : fieldSub U →ₗ[ℝ] ℝ where
  toFun g := -∫ x in U, f x * div (extZero (g : C_c(↥U, E d))) x
  map_add' g h := by
    have hg := integrable_mul_div_of_locallyIntegrableOn hfloc g.2
      (hasCompactSupport_extZero _) (tsupport_extZero_subset _)
    have hh := integrable_mul_div_of_locallyIntegrableOn hfloc h.2
      (hasCompactSupport_extZero _) (tsupport_extZero_subset _)
    have e : ∀ x, f x * div (extZero ((g + h : fieldSub U) : C_c(↥U, E d))) x =
        f x * div (extZero (g : C_c(↥U, E d))) x + f x * div (extZero (h : C_c(↥U, E d))) x := by
      intro x
      rw [Submodule.coe_add, extZero_add, div_add' g.2 h.2, Pi.add_apply, mul_add]
    simp_rw [e]
    rw [integral_add hg hh]
    ring
  map_smul' c g := by
    have e : ∀ x, f x * div (extZero ((c • g : fieldSub U) : C_c(↥U, E d))) x =
        c * (f x * div (extZero (g : C_c(↥U, E d))) x) := by
      intro x
      rw [Submodule.coe_smul, extZero_smul, div_smul' g.2, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [e]
    rw [integral_const_mul]
    simp

theorem lam_apply (hfloc : LocallyIntegrableOn f U volume) (g : fieldSub U) :
    Lam hfloc g = -∫ x in U, f x * div (extZero (g : C_c(↥U, E d))) x := rfl

/-- The local bound of `Λ`: finite variation on each open `V ⊂⊂ U` bounds `Λ` on the fields
supported in `V`. -/
theorem lam_localBound (hU : IsOpen U) (hfloc : LocallyIntegrableOn f U volume)
    (hvar : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      variation V f < ⊤) :
    FunctionalAnalysis.LocalBound (fieldSub U) (Lam hfloc) := by
  intro K hK
  have hK' : IsCompact (Subtype.val '' K : Set (E d)) := hK.image continuous_subtype_val
  obtain ⟨V, hV, hKV, hVcl, hVc⟩ := exists_open_between_and_isCompact_closure hK' hU
    (Subtype.coe_image_subset _ _)
  refine ⟨(variation V f).toReal, ENNReal.toReal_nonneg, fun g M hM hgM hgK => ?_⟩
  set φ := extZero (g : C_c(↥U, E d)) with hφ
  have hφd : ContDiff ℝ 1 φ := g.2
  have hφs : tsupport φ ⊆ V :=
    ((g : C_c(↥U, E d)).hasCompactSupport.tsupport_extend_zero_subset
      continuous_subtype_val).trans ((image_mono hgK).trans hKV)
  have hoff : ∀ x, x ∉ V → f x * div φ x = 0 := fun x hx => by
    rw [div_eq_zero_of_notMem_tsupport_field (fun h => hx (hφs h)), mul_zero]
  have hVU : V ⊆ U := subset_closure.trans hVcl
  have hint : ∫ x in U, f x * div φ x = ∫ x in V, f x * div φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => hoff x
      (fun h => hx (hVU h))), setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) hoff]
  have hvarV := hvar V hV hVc hVcl
  have hpair : ∀ c : ℝ, |c| * M ≤ 1 →
      c * ∫ x in V, f x * div φ x ≤ (variation V f).toReal := by
    intro c hc
    let ψ : UnitField d V :=
      { val := c • φ
        regular := hφd.const_smul c
        compact := ((g : C_c(↥U, E d)).hasCompactSupport.extend_zero
          continuous_subtype_val).smul_left
        inside := (tsupport_smul_subset_right (fun _ => c) φ).trans hφs
        bound := fun x => by
          rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
          have : ‖φ x‖ ≤ M := by
            have := norm_extZero_le (g : C_c(↥U, E d)) hM hgM x
            exact this
          calc |c| * ‖φ x‖ ≤ |c| * M := mul_le_mul_of_nonneg_left this (abs_nonneg c)
            _ ≤ 1 := hc }
    have h1 : ENNReal.ofReal (∫ x in V, f x * div ψ.val x) ≤ variation V f :=
      le_iSup (fun ψ : UnitField d V => ENNReal.ofReal (∫ x in V, f x * div ψ.val x)) ψ
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hvarV.ne).1 h1
    have h3 : ∫ x in V, f x * div ψ.val x = c * ∫ x in V, f x * div φ x := by
      show ∫ x in V, f x * div (c • φ) x = _
      rw [div_smul' hφd, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rwa [h3] at h2
  rw [lam_apply, hint]
  by_cases hM0 : M = 0
  · subst hM0
    have hg0 : (g : C_c(↥U, E d)) = 0 := by
      apply DFunLike.ext
      intro x
      have := hgM x
      simpa using this
    have : φ = 0 := by rw [hφ, hg0, extZero_zero]
    rw [this]
    simp [div, coordDeriv]
  · have hMp : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    have hp := hpair (1 / M) (by rw [abs_of_pos (by positivity)]; field_simp; exact le_rfl)
    have hn := hpair (-(1 / M)) (by
      rw [abs_neg, abs_of_pos (by positivity)]; field_simp; exact le_rfl)
    set I := ∫ x in V, f x * div φ x with hI
    set C := (variation V f).toReal with hC
    have hp' : I ≤ C * M := by
      have : I / M ≤ C := by simpa [div_eq_mul_inv, mul_comm] using hp
      exact (div_le_iff₀ hMp).1 this |>.trans_eq (by ring)
    have hn' : -(C * M) ≤ I := by
      have : -I / M ≤ C := by
        have := hn; rw [neg_mul, one_div, ← div_eq_inv_mul] at this
        simpa [neg_div] using this
      have := (div_le_iff₀ hMp).1 this
      linarith
    rw [abs_neg, abs_le]
    exact ⟨hn', hp'⟩

/-- The `C¹` fields are dense in `C_c(↥U, ℝⁿ)`, with supports in a given compact neighbourhood. -/
theorem fieldSub_dense (hU : IsOpen U) (g : C_c(↥U, E d)) (K : Set ↥U) (hK : IsCompact K)
    (hgK : tsupport (g : ↥U → E d) ⊆ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g' : fieldSub U, tsupport (⇑(g' : C_c(↥U, E d))) ⊆ K ∧
      ∀ x, ‖(g' : C_c(↥U, E d)) x - g x‖ ≤ ε := by
  have hΦc := continuous_extZero hU g
  have hΦk := hasCompactSupport_extZero g
  have hW : IsOpen (Subtype.val '' interior K : Set (E d)) :=
    hU.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
  have hΦW : tsupport (extZero g) ⊆ Subtype.val '' interior K :=
    (g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans
      (image_mono hgK)
  obtain ⟨Ψ, hΨd, hΨk, hΨs, hΨe⟩ :=
    FunctionalAnalysis.exists_contDiff_approx (F := E d) hW hΦc hΦk hΦW hε
  have hΨU : tsupport Ψ ⊆ U := hΨs.trans (Subtype.coe_image_subset _ _)
  have hΨ1 : ContDiff ℝ 1 Ψ := hΨd.of_le (by exact_mod_cast le_top)
  refine ⟨⟨restrictCc Ψ hΨd.continuous hΨk hΨU, ?_⟩, ?_, fun x => ?_⟩
  · show ContDiff ℝ 1 (extZero (restrictCc Ψ hΨd.continuous hΨk hΨU))
    rw [extZero_restrictCc]; exact hΨ1
  · refine tsupport_comp_val_subset.trans ?_
    intro x hx
    have := hΨs hx
    obtain ⟨y, hy, hyx⟩ := this
    have : y = x := Subtype.val_injective hyx
    subst this
    exact interior_subset hy
  · have := hΨe x.1
    rw [extZero_of_mem g x.2] at this
    exact this

/-- The extension of `Λ` from the `C¹` fields to `C_c(↥U, ℝⁿ)`, with its local bounds. -/
theorem exists_lam_extension (hU : IsOpen U) (hfloc : LocallyIntegrableOn f U volume)
    (hvar : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      variation V f < ⊤) :
    ∃ L : C_c(↥U, E d) →ₗ[ℝ] ℝ, (∀ g : fieldSub U, L g = Lam hfloc g) ∧
      ∀ K : Set ↥U, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C_c(↥U, E d)) (M : ℝ), 0 ≤ M →
        (∀ x, ‖g x‖ ≤ M) → tsupport (g : ↥U → E d) ⊆ K → |L g| ≤ C * M := by
  haveI : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  exact FunctionalAnalysis.exists_local_extension (lam_localBound hU hfloc hvar)
    (fun K hK => exists_compact_superset hK)
    (fun g K hK hgK ε hε => fieldSub_dense hU g K hK hgK hε)

end Functional


end AnalysisBase.BoundedVariation

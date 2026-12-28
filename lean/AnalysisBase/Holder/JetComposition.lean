/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.JetBounds

/-!
# Quantitative `C^{j,κ}` jet bounds for compositions and coefficient fields

Building on `AnalysisBase.Holder.HolderJetBound` (`AnalysisBase.Holder.JetBounds`), this module
proves uniform `C^{j,κ}` jet bounds for:

* **Compositions `Φ ∘ H`** (`HolderJetBound.comp_zero`, `HolderJetBound.comp`,
  `exists_holderJetBound_comp`): if `Φ : E' → W` is `C^{j+1}` on a convex open set `V ⊆ E'` with
  `‖DⁱΦ‖ ≤ C` on `V` for `i ≤ j + 1`, and `H : E → E'` maps a convex open set `U ⊆ E` of diameter
  at most `d` into `V` with `HolderJetBound j κ D H U` (`κ ≤ 1`), then `Φ ∘ H` has a `C^{j,κ}`
  bound `holderJetCompBound j κ C D d` on `U` depending only on `j`, `κ`, `C`, `D`, and `d`.
* **Gradient coefficient fields `Φ ∘ ∇v`** (`HolderJetBound.comp_gradient_zero`,
  `HolderJetBound.comp_gradient`, `exists_holderJetBound_comp_gradient`): on a real Hilbert space
  `H`, a `C^{j+1,κ}` bound `D` for `v : H → ℝ` on `U` transfers via `HolderJetBound.gradient` to
  the same `C^{j,κ}` bound for `Φ ∘ gradient v`.

All results hold without finite-dimensionality (`[FiniteDimensional ℝ E]` is never needed; the
gradient corollaries need only `[InnerProductSpace ℝ H] [CompleteSpace H]`), and only `κ ≤ 1` is
used (the zero-order results require neither `κ ≤ 1` nor convexity or bounded diameter of `U`).

Sources: D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*
(2001), Chapter 4, Section 4.1 (`GilTru`); R. de la Llave and R. Obaya, *Regularity of the
composition operator in spaces of Hölder functions*, Discrete Contin. Dyn. Syst. 5 (1999)
(proposed in `bibliography/proposed.bib`).

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

set_option autoImplicit false

open Filter Set Topology
open scoped NNReal ENNReal ContDiff

namespace AnalysisBase.Holder

section Helpers

private lemma norm_iteratedFDeriv_zero_sub {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : E → Z) (x y : E) :
    ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y‖ = ‖f x - f y‖ := by
  let e : (E [×0]→L[ℝ] Z) ≃ₗᵢ[ℝ] Z := continuousMultilinearCurryFin0 ℝ E Z
  have hfun : iteratedFDeriv ℝ 0 f = e.symm ∘ f := iteratedFDeriv_zero_eq_comp
  rw [hfun]
  change ‖e.symm (f x) - e.symm (f y)‖ = ‖f x - f y‖
  rw [← map_sub]
  exact e.symm.norm_map (f x - f y)

private lemma nnnorm_compL_le_one (E E' W : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ‖ContinuousLinearMap.compL ℝ E E' W‖₊ ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ 1 * ‖L‖) fun M => ?_
  rw [one_mul, ContinuousLinearMap.compL_apply]
  exact ContinuousLinearMap.opNorm_comp_le L M

/-- Congruence for `HolderJetBound` on an open set `U`. -/
theorem HolderJetBound.congr_of_isOpen {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m : ℕ} {κ K : ℝ≥0} {f g : E → Z} {U : Set E}
    (hU : IsOpen U) (hf : HolderJetBound m κ K f U) (hfg : Set.EqOn g f U) :
    HolderJetBound m κ K g U := by
  have heq : ∀ i : ℕ, ∀ x ∈ U, iteratedFDeriv ℝ i g x = iteratedFDeriv ℝ i f x := fun i x hx => by
    have hev : g =ᶠ[𝓝 x] f := Filter.Eventually.mono (hU.mem_nhds hx) hfg
    exact (hev.iteratedFDeriv ℝ i).self_of_nhds
  refine HolderJetBound.of_norm_le (hf.contDiffOn.congr hfg) ?_ ?_
  · intro i hi x hx
    rw [heq i x hx]
    exact hf.norm_iteratedFDeriv_le i hi x hx
  · intro x hx y hy
    rw [heq m x hx, heq m y hy]
    exact hf.norm_iteratedFDeriv_sub_le hx hy

/-- Lifting a `HolderJetBound` from `fderiv ℝ f` back to `f` on an open set `U`. -/
theorem HolderJetBound.of_fderiv {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m : ℕ} {κ K : ℝ≥0} {f : E → Z} {U : Set E}
    (hU : IsOpen U) (hdiff : DifferentiableOn ℝ f U) (h0 : ∀ x ∈ U, ‖f x‖ ≤ K)
    (hdf : HolderJetBound m κ K (_root_.fderiv ℝ f) U) : HolderJetBound (m + 1) κ K f U := by
  have hcd : ContDiffOn ℝ (m + 1 : ℕ) f U := by
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hdiff, by simp, hdf.contDiffOn⟩
  refine HolderJetBound.of_norm_le hcd ?_ ?_
  · intro i hi x hx
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact h0 x hx
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv]
      exact hdf.norm_iteratedFDeriv_le k (Nat.succ_le_succ_iff.mp hi) x hx
  · intro x hx y hy
    rw [← norm_iteratedFDeriv_fderiv_sub]
    exact hdf.norm_iteratedFDeriv_sub_le hx hy

end Helpers

section Composition

/-- Zero-order composition bound: if `Φ` is `C¹` on a convex open set `V` with `‖Φ‖, ‖DΦ‖ ≤ C`,
and `H` maps `U` into `V` with `HolderJetBound 0 κ D H U`, then `Φ ∘ H` satisfies
`HolderJetBound 0 κ (max C (C * D)) (Φ ∘ H) U` (without convexity, bounded diameter, or `κ ≤ 1`). -/
theorem HolderJetBound.comp_zero {E E' W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {κ C D : ℝ≥0} {U : Set E} {V : Set E'} {Φ : E' → W} {H : E → E'}
    (hV : IsOpen V) (hVconv : Convex ℝ V) (hmaps : Set.MapsTo H U V)
    (hΦ : ContDiffOn ℝ (1 : ℕ) Φ V)
    (hΦ_bound : ∀ i ≤ 1, ∀ z ∈ V, ‖iteratedFDeriv ℝ i Φ z‖ ≤ C)
    (hH : HolderJetBound 0 κ D H U) :
    HolderJetBound 0 κ (max C (C * D)) (Φ ∘ H) U := by
  refine HolderJetBound.of_norm_le ((hΦ.of_le (by simp)).comp hH.contDiffOn hmaps) ?_ ?_
  · intro i hi x hx
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    rw [norm_iteratedFDeriv_zero, Function.comp_apply]
    have h0 := hΦ_bound 0 (Nat.zero_le 1) (H x) (hmaps hx)
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (NNReal.coe_le_coe.2 (le_max_left _ _))
  · intro x hx y hy
    rw [norm_iteratedFDeriv_zero_sub, Function.comp_apply, Function.comp_apply]
    have hdiffV : ∀ z ∈ V, DifferentiableAt ℝ Φ z := fun z hz =>
      (hΦ.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
    have hderivV : ∀ z ∈ V, ‖_root_.fderiv ℝ Φ z‖ ≤ C := fun z hz => by
      rw [← norm_iteratedFDeriv_one Φ]
      exact hΦ_bound 1 le_rfl z hz
    have hmvt := hVconv.norm_image_sub_le_of_norm_fderiv_le hdiffV hderivV (hmaps hy) (hmaps hx)
    have hHx := hH.norm_iteratedFDeriv_sub_le hx hy
    rw [norm_iteratedFDeriv_zero_sub] at hHx
    calc ‖Φ (H x) - Φ (H y)‖
        ≤ (C : ℝ) * ‖H x - H y‖ := hmvt
      _ ≤ (C : ℝ) * ((D : ℝ) * ‖x - y‖ ^ (κ : ℝ)) :=
          mul_le_mul_of_nonneg_left hHx C.coe_nonneg
      _ = ((C * D : ℝ≥0) : ℝ) * ‖x - y‖ ^ (κ : ℝ) := by push_cast; ring
      _ ≤ ((max C (C * D) : ℝ≥0) : ℝ) * ‖x - y‖ ^ (κ : ℝ) :=
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_right _ _)) (by positivity)

/-- Explicit `C^{j,κ}` constant for composing a `C^{j+1}` map bounded by `C` with a `C^{j,κ}`
map bounded by `D` on a convex open domain of diameter at most `d`. -/
noncomputable def holderJetCompBound : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ → ℝ≥0
  | 0, _, C, D, _ => max C (C * D)
  | j + 1, κ, C, D, d =>
      let δ : ℝ≥0 := Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ))))
      max C (2 ^ (j + 1) * δ * holderJetCompBound j κ C (D * δ) d * D)

private theorem holderJetBound_comp_aux.{uE, u}
    {j : ℕ} :
    ∀ {E : Type uE} {E' W : Type u}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      {κ C D : ℝ≥0} {d : ℝ} {U : Set E} {V : Set E'} {Φ : E' → W} {H : E → E'},
      κ ≤ 1 → IsOpen U → Convex ℝ U → (∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ d) →
      IsOpen V → Convex ℝ V → Set.MapsTo H U V →
      ContDiffOn ℝ (j + 1 : ℕ) Φ V →
      (∀ i ≤ j + 1, ∀ z ∈ V, ‖iteratedFDeriv ℝ i Φ z‖ ≤ C) →
      HolderJetBound j κ D H U →
      HolderJetBound j κ (holderJetCompBound j κ C D d) (Φ ∘ H) U := by
  induction j with
  | zero =>
    intro E E' W _ _ _ _ _ _ κ C D d U V Φ H _ _ _ _ hV hVconv hmaps hΦ hΦ_bound hH
    simpa [holderJetCompBound] using HolderJetBound.comp_zero hV hVconv hmaps hΦ hΦ_bound hH
  | succ j ih =>
    intro E E' W _ _ _ _ _ _ κ C D d U V Φ H hκ hU hUconv hd hV hVconv hmaps hΦ hΦ_bound hH
    let δ : ℝ≥0 := Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ))))
    have hΦ_fderiv_cd : ContDiffOn ℝ (j + 1 : ℕ) (fderiv ℝ Φ) V :=
      hΦ.fderiv_of_isOpen hV (by norm_cast)
    have hΦ_fderiv_bound : ∀ i ≤ j + 1, ∀ z ∈ V, ‖iteratedFDeriv ℝ i (fderiv ℝ Φ) z‖ ≤ C := by
      intro i hi z hz
      rw [norm_iteratedFDeriv_fderiv]
      exact hΦ_bound (i + 1) (Nat.succ_le_succ hi) z hz
    have hH_succ : HolderJetBound j κ (D * δ) H U := hH.of_succ hU hUconv hd hκ
    have hcomp_deriv :
        HolderJetBound j κ (holderJetCompBound j κ C (D * δ) d) ((fderiv ℝ Φ) ∘ H) U :=
      ih hκ hU hUconv hd hV hVconv hmaps hΦ_fderiv_cd hΦ_fderiv_bound hH_succ
    have hg : HolderJetBound j κ D (fderiv ℝ H) U := hH.fderiv hU
    let B : (E' →L[ℝ] W) →L[ℝ] (E →L[ℝ] E') →L[ℝ] (E →L[ℝ] W) :=
      ContinuousLinearMap.compL ℝ E E' W
    have hbil_raw := HolderJetBound.bilinear B hκ hU hUconv hd hcomp_deriv hg
    have hB_le :
        2 ^ (j + 1) * δ * ‖B‖₊ * holderJetCompBound j κ C (D * δ) d * D ≤
          holderJetCompBound (j + 1) κ C D d := by
      have hB1 : ‖B‖₊ ≤ 1 := nnnorm_compL_le_one E E' W
      calc 2 ^ (j + 1) * δ * ‖B‖₊ * holderJetCompBound j κ C (D * δ) d * D
          ≤ 2 ^ (j + 1) * δ * 1 * holderJetCompBound j κ C (D * δ) d * D := by
            gcongr
        _ = 2 ^ (j + 1) * δ * holderJetCompBound j κ C (D * δ) d * D := by simp [mul_assoc]
        _ ≤ holderJetCompBound (j + 1) κ C D d := le_max_right _ _
    have hbil := hbil_raw.mono_const hB_le
    have heq_fderiv : Set.EqOn (fderiv ℝ (Φ ∘ H)) (fun x => B (fderiv ℝ Φ (H x)) (fderiv ℝ H x)) U
        := by
      intro x hx
      have hΦx : DifferentiableAt ℝ Φ (H x) :=
        (hΦ.contDiffAt (hV.mem_nhds (hmaps hx))).differentiableAt (by simp)
      have hHx : DifferentiableAt ℝ H x :=
        (hH.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      exact fderiv_comp x hΦx hHx
    have hfderiv :
        HolderJetBound j κ (holderJetCompBound (j + 1) κ C D d) (fderiv ℝ (Φ ∘ H)) U :=
      hbil.congr_of_isOpen hU heq_fderiv
    have hdiff : DifferentiableOn ℝ (Φ ∘ H) U := fun x hx => by
      have hΦx : DifferentiableAt ℝ Φ (H x) :=
        (hΦ.contDiffAt (hV.mem_nhds (hmaps hx))).differentiableAt (by simp)
      have hHx : DifferentiableAt ℝ H x :=
        (hH.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      exact (hΦx.comp x hHx).differentiableWithinAt
    have h0 : ∀ x ∈ U, ‖(Φ ∘ H) x‖ ≤ holderJetCompBound (j + 1) κ C D d := fun x hx => by
      have hC := hΦ_bound 0 (Nat.zero_le _) (H x) (hmaps hx)
      rw [norm_iteratedFDeriv_zero] at hC
      exact hC.trans (NNReal.coe_le_coe.2 (le_max_left _ _))
    exact HolderJetBound.of_fderiv hU hdiff h0 hfderiv

/-- **Composition of `C^{j+1}` outer map with `C^{j,κ}` inner map.** On convex open domains `U ⊆ E`
(of diameter at most `d`) and `V ⊆ E'`, for `κ ≤ 1`, if `Φ : E' → W` is `C^{j+1}` on `V` with
`‖DⁱΦ‖ ≤ C` for `i ≤ j + 1`, and `H : E → E'` maps `U` into `V` with `HolderJetBound j κ D H U`,
then `Φ ∘ H` satisfies `HolderJetBound j κ (holderJetCompBound j κ C D d) (Φ ∘ H) U` across
arbitrary normed spaces and universes. -/
theorem HolderJetBound.comp.{uE, uE', uW}
    {E : Type uE} {E' : Type uE'} {W : Type uW}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : ℕ} {κ C D : ℝ≥0} {d : ℝ} {U : Set E} {V : Set E'} {Φ : E' → W} {H : E → E'}
    (hκ : κ ≤ 1) (hU : IsOpen U) (hUconv : Convex ℝ U) (hd : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ d)
    (hV : IsOpen V) (hVconv : Convex ℝ V) (hmaps : Set.MapsTo H U V)
    (hΦ : ContDiffOn ℝ (j + 1 : ℕ) Φ V)
    (hΦ_bound : ∀ i ≤ j + 1, ∀ z ∈ V, ‖iteratedFDeriv ℝ i Φ z‖ ≤ C)
    (hH : HolderJetBound j κ D H U) :
    HolderJetBound j κ (holderJetCompBound j κ C D d) (Φ ∘ H) U := by
  let E'u : Type max uE' uW := ULift.{uW, uE'} E'
  let Wu : Type max uE' uW := ULift.{uE', uW} W
  let isoE' : E'u ≃ₗᵢ[ℝ] E' := LinearIsometryEquiv.ulift ℝ E'
  let isoW : Wu ≃ₗᵢ[ℝ] W := LinearIsometryEquiv.ulift ℝ W
  let Φu : E'u → Wu := isoW.symm ∘ Φ ∘ isoE'
  let Hu : E → E'u := isoE'.symm ∘ H
  let Vu : Set E'u := isoE' ⁻¹' V
  have hVu : IsOpen Vu := hV.preimage isoE'.continuous
  have hVu_conv : Convex ℝ Vu := hVconv.linear_preimage isoE'.toLinearEquiv.toLinearMap
  have hmaps_u : Set.MapsTo Hu U Vu := fun x hx => by
    change isoE' (isoE'.symm (H x)) ∈ V
    rw [isoE'.apply_symm_apply]
    exact hmaps hx
  have hΦu : ContDiffOn ℝ (j + 1 : ℕ) Φu Vu := by
    have hcomp1 : ContDiffOn ℝ (j + 1 : ℕ) (Φ ∘ isoE') Vu :=
      hΦ.comp isoE'.contDiff.contDiffOn fun _ hz => hz
    exact isoW.symm.contDiff.comp_contDiffOn hcomp1
  have hΦu_bound : ∀ i ≤ j + 1, ∀ z ∈ Vu, ‖iteratedFDeriv ℝ i Φu z‖ ≤ C := by
    intro i hi z hz
    change ‖iteratedFDeriv ℝ i (isoW.symm ∘ (Φ ∘ isoE')) z‖ ≤ C
    rw [isoW.symm.norm_iteratedFDeriv_comp_left, isoE'.norm_iteratedFDeriv_comp_right]
    exact hΦ_bound i hi (isoE' z) hz
  have hHu : HolderJetBound j κ D Hu U := hH.comp_linearIsometry isoE'.symm.toLinearIsometry hU
  have haux :=
    holderJetBound_comp_aux hκ hU hUconv hd hVu hVu_conv hmaps_u hΦu hΦu_bound hHu
  have hEq : Φ ∘ H = (isoW : Wu → W) ∘ (Φu ∘ Hu) := by
    ext x
    simp [Φu, Hu]
  rw [hEq]
  exact haux.comp_linearIsometry isoW.toLinearIsometry hU

/-- Quantified uniform `C^{j,κ}` composition bound: `M` depends only on `j`, `κ`, `C`, `D`, and
`d`, not on the spaces `E`, `E'`, `W`, domains `U`, `V`, or maps `Φ`, `H`. -/
theorem exists_holderJetBound_comp.{uE, uE', uW}
    (j : ℕ) (κ C D : ℝ≥0) (d : ℝ) (hκ : κ ≤ 1) :
    ∃ M : ℝ≥0, ∀ {E : Type uE} {E' : Type uE'} {W : Type uW}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      {U : Set E} {V : Set E'} {Φ : E' → W} {H : E → E'},
      IsOpen U → Convex ℝ U → (∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ d) →
      IsOpen V → Convex ℝ V → Set.MapsTo H U V →
      ContDiffOn ℝ (j + 1 : ℕ) Φ V →
      (∀ i ≤ j + 1, ∀ z ∈ V, ‖iteratedFDeriv ℝ i Φ z‖ ≤ C) →
      HolderJetBound j κ D H U →
      HolderJetBound j κ M (Φ ∘ H) U :=
  ⟨holderJetCompBound j κ C D d,
    fun hU hUconv hd hV hVconv hmaps hΦ hΦ_bound hH =>
      HolderJetBound.comp hκ hU hUconv hd hV hVconv hmaps hΦ hΦ_bound hH⟩

end Composition

section GradientCoefficients

/-- Zero-order coefficient-field bound for `Φ ∘ ∇v`: a `C^{1,κ}` bound `D` for `v` on an open
set `U` transfers directly via `HolderJetBound.gradient` to `Φ ∘ gradient v`. -/
theorem HolderJetBound.comp_gradient_zero {H W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {κ C D : ℝ≥0} {U V : Set H} {Φ : H → W} {v : H → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hVconv : Convex ℝ V)
    (hmaps : Set.MapsTo (_root_.gradient v) U V)
    (hΦ : ContDiffOn ℝ (1 : ℕ) Φ V)
    (hΦ_bound : ∀ i ≤ 1, ∀ z ∈ V, ‖iteratedFDeriv ℝ i Φ z‖ ≤ C)
    (hv : HolderJetBound 1 κ D v U) :
    HolderJetBound 0 κ (max C (C * D)) (Φ ∘ _root_.gradient v) U :=
  HolderJetBound.comp_zero hV hVconv hmaps hΦ hΦ_bound (hv.gradient hU)

/-- **Coefficient fields `Φ ∘ ∇v`:** on a real Hilbert space `H`, if `v : H → ℝ` satisfies
`HolderJetBound (j + 1) κ D v U` on a convex open set `U` of diameter at most `d`, `gradient v`
maps `U` into a convex open `V`, and `Φ : H → W` is `C^{j+1}` on `V` with `‖DⁱΦ‖ ≤ C` for
`i ≤ j + 1`, then `Φ ∘ gradient v` satisfies `HolderJetBound j κ (holderJetCompBound j κ C D d)` on
`U`. -/
theorem HolderJetBound.comp_gradient {H W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : ℕ} {κ C D : ℝ≥0} {d : ℝ} {U V : Set H} {Φ : H → W} {v : H → ℝ}
    (hκ : κ ≤ 1) (hU : IsOpen U) (hUconv : Convex ℝ U) (hd : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ d)
    (hV : IsOpen V) (hVconv : Convex ℝ V) (hmaps : Set.MapsTo (_root_.gradient v) U V)
    (hΦ : ContDiffOn ℝ (j + 1 : ℕ) Φ V)
    (hΦ_bound : ∀ i ≤ j + 1, ∀ z ∈ V, ‖iteratedFDeriv ℝ i Φ z‖ ≤ C)
    (hv : HolderJetBound (j + 1) κ D v U) :
    HolderJetBound j κ (holderJetCompBound j κ C D d) (Φ ∘ _root_.gradient v) U :=
  HolderJetBound.comp hκ hU hUconv hd hV hVconv hmaps hΦ hΦ_bound (hv.gradient hU)

/-- Quantified uniform `C^{j,κ}` bound for gradient coefficient fields `Φ ∘ ∇v`: `M` depends only
on `j`, `κ`, `C`, `D`, and `d`. -/
theorem exists_holderJetBound_comp_gradient.{uH, uW}
    (j : ℕ) (κ C D : ℝ≥0) (d : ℝ) (hκ : κ ≤ 1) :
    ∃ M : ℝ≥0, ∀ {H : Type uH} {W : Type uW}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      {U V : Set H} {Φ : H → W} {v : H → ℝ},
      IsOpen U → Convex ℝ U → (∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ d) →
      IsOpen V → Convex ℝ V → Set.MapsTo (gradient v) U V →
      ContDiffOn ℝ (j + 1 : ℕ) Φ V →
      (∀ i ≤ j + 1, ∀ z ∈ V, ‖iteratedFDeriv ℝ i Φ z‖ ≤ C) →
      HolderJetBound (j + 1) κ D v U →
      HolderJetBound j κ M (Φ ∘ gradient v) U :=
  ⟨holderJetCompBound j κ C D d,
    fun hU hUconv hd hV hVconv hmaps hΦ hΦ_bound hv =>
      HolderJetBound.comp_gradient hκ hU hUconv hd hV hVconv hmaps hΦ hΦ_bound hv⟩

end GradientCoefficients

end AnalysisBase.Holder

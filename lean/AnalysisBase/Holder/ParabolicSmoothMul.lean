/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.ParabolicSpace
import AnalysisBase.Holder.ParabolicInterpolation

/-! # Multiplication by separable cutoffs in `ParabolicC2HolderSpace`

Defines multiplication `ParabolicC2HolderSpace.mulSeparable` of an element
`u : ParabolicC2HolderSpace α E t₀ t₁ ℝ` (`α ≤ 1`) by a separable cutoff `(x, t) ↦ φ x * ψ t`,
where `φ : E → ℝ` is `C³` with derivatives up to order `3` bounded by `M` and `ψ : ℝ → ℝ` is `C²`
with derivatives up to order `2` bounded by `M`, together with product-rule formulas, trace
compatibility, an interval-uniform norm estimate `‖ζu‖ ≤ 552 * M^2 * ‖u‖`, and rescaled
`ContDiffBump` cutoffs with scaling-invariant derivative bounds.

Sources: D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second
Order* (`GilTru`), Chapter 6; O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva,
*Linear and Quasilinear Equations of Parabolic Type* (`Lad`), Chapter IV (no local PDF in
`literature/`). -/

open Filter Metric Set Topology

open scoped BoundedContinuousFunction ENNReal NNReal

namespace AnalysisBase.Holder

noncomputable section

section Helpers

private def e2Equiv (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E →L[ℝ] E →L[ℝ] F) ≃ₗᵢ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F :=
  (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).symm.trans
    (continuousMultilinearCurryRightEquiv' ℝ 1 E F).symm

private lemma iteratedFDeriv_two_eq_e2Equiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (x : E) :
    iteratedFDeriv ℝ 2 g x = e2Equiv E F (fderiv ℝ (fderiv ℝ g) x) := by
  have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := g) (n := 1) (x := x)
  have h2 : iteratedFDeriv ℝ 1 (fderiv ℝ g) x =
      (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).symm (fderiv ℝ (fderiv ℝ g) x) := by
    ext v; rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
  rw [h1, Function.comp_apply, h2]; rfl

private lemma norm_phi_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {M : ℝ} (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M) (x : E) :
    |φ x| ≤ M := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := φ) (x := x)]
  exact hφ_bd 0 (by norm_num) x

private lemma norm_fderiv_phi_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {M : ℝ} (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M) (x : E) :
    ‖fderiv ℝ φ x‖ ≤ M := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := φ) (x := x)]
  exact hφ_bd 1 (by norm_num) x

private lemma norm_fderiv2_phi_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {M : ℝ} (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M) (x : E) :
    ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M := by
  rw [← (e2Equiv E ℝ).norm_map, ← iteratedFDeriv_two_eq_e2Equiv]
  exact hφ_bd 2 (by norm_num) x

private lemma norm_fderiv3_phi_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {M : ℝ} (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x‖ ≤ M := by
  have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := φ) (n := 2) (x := x)
  have h3 := hφ_bd 3 (le_refl 3) x
  rw [show (3 : ℕ) = 2 + 1 from rfl, h1, Function.comp_apply,
    LinearIsometryEquiv.norm_map, iteratedFDeriv_two_eq_e2Equiv,
    (e2Equiv E (E →L[ℝ] ℝ)).norm_map] at h3
  exact h3

private lemma norm_psi_le {ψ : ℝ → ℝ} {M : ℝ}
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M) (t : ℝ) : |ψ t| ≤ M := by
  simpa only [iteratedDeriv_zero] using hψ_bd 0 (by norm_num) t

private lemma norm_deriv_psi_le {ψ : ℝ → ℝ} {M : ℝ}
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M) (t : ℝ) : |deriv ψ t| ≤ M := by
  simpa only [iteratedDeriv_one] using hψ_bd 1 (by norm_num) t

private lemma norm_deriv2_psi_le {ψ : ℝ → ℝ} {M : ℝ}
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M) (t : ℝ) :
    |deriv (deriv ψ) t| ≤ M := by
  have h := hψ_bd 2 (le_refl 2) t
  rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h

private lemma norm_valueHolderL_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    ‖ParabolicC2HolderSpace.valueHolderL hα u‖ ≤ 5 * ‖u‖ :=
  ((ParabolicC2HolderSpace.valueHolderL (E := E) (F := F) hα).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by norm_num) _)
      (norm_nonneg u))

private lemma norm_spaceDerivHolderL_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    ‖ParabolicC2HolderSpace.spaceDerivHolderL hα u‖ ≤ 5 * ‖u‖ :=
  ((ParabolicC2HolderSpace.spaceDerivHolderL (E := E) (F := F) hα).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by norm_num) _)
      (norm_nonneg u))

private def parabolicHolderOfLipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : α ≤ 1) (t₀ t₁ : ℝ)
    {M Mx Mt : ℝ} (hM : 0 ≤ M) (hMx : 0 ≤ Mx) (hMt : 0 ≤ Mt) (g : E × ℝ → F)
    (hbound : ∀ x t, ‖g (x, t)‖ ≤ M)
    (hlip_x : ∀ x y t, ‖g (x, t) - g (y, t)‖ ≤ Mx * ‖x - y‖)
    (hlip_t : ∀ x t s, ‖g (x, t) - g (x, s)‖ ≤ Mt * |t - s|) :
    ParabolicHolderSpace α E t₀ t₁ F :=
  have hcont_xy : Continuous g := by
    rw [Metric.continuous_iff]
    intro p ε hε
    let L : ℝ := Mx + Mt + 1
    have hL : 0 < L := by dsimp [L]; positivity
    refine ⟨ε / (2 * L), by positivity, fun q hq => ?_⟩
    have hq1 : ‖q.1 - p.1‖ < ε / (2 * L) := by
      rw [← dist_eq_norm]; exact (le_max_left _ _).trans_lt hq
    have hq2 : |q.2 - p.2| < ε / (2 * L) := by
      rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt hq
    rw [dist_eq_norm]
    have htri : ‖g q - g p‖ ≤ ‖g (q.1, q.2) - g (p.1, q.2)‖ + ‖g (p.1, q.2) - g (p.1, p.2)‖ := by
      calc ‖g q - g p‖ = ‖(g (q.1, q.2) - g (p.1, q.2)) + (g (p.1, q.2) - g (p.1, p.2))‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hm1 : Mx * ‖q.1 - p.1‖ ≤ Mx * (ε / (2 * L)) := mul_le_mul_of_nonneg_left hq1.le hMx
    have hm2 : Mt * |q.2 - p.2| ≤ Mt * (ε / (2 * L)) := mul_le_mul_of_nonneg_left hq2.le hMt
    have hsum : Mx * (ε / (2 * L)) + Mt * (ε / (2 * L)) < ε := by
      calc Mx * (ε / (2 * L)) + Mt * (ε / (2 * L))
          = ((Mx + Mt) / (2 * L)) * ε := by ring
        _ < 1 * ε := by
            refine mul_lt_mul_of_pos_right ?_ hε
            rw [div_lt_one (by positivity)]; dsimp [L]; linarith
        _ = ε := one_mul ε
    linarith [hlip_x q.1 p.1 q.2, hlip_t p.1 q.2 p.2]
  have hcont : Continuous (fun p : ParabolicSlab E t₀ t₁ => g (p.space, p.time.1)) :=
    hcont_xy.comp (ParabolicSlab.continuous_space.prodMk
      (continuous_subtype_val.comp ParabolicSlab.continuous_time))
  have hmin_rpow : ∀ {d β L : ℝ}, 0 ≤ M → 0 ≤ L → 0 ≤ d → 0 ≤ β → β ≤ 1 →
      min (2 * M) (L * d) ≤ max (2 * M) L * d ^ β := fun {d β L} hM' hL' hd hβ0 hβ1 => by
    by_cases hd1 : d ≤ 1
    · have hpow : d ≤ d ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hd hd1 hβ0 hβ1
      exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hpow hL').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd _)))
    · have hd1' : 1 ≤ d := (not_le.mp hd1).le
      have hpow : 1 ≤ d ^ β := Real.one_le_rpow hd1' hβ0
      exact (min_le_left _ _).trans (by
        calc 2 * M = (2 * M) * 1 := (mul_one _).symm
          _ ≤ max (2 * M) L * d ^ β :=
              mul_le_mul (le_max_left _ _) hpow zero_le_one (by positivity))
  have hx : ∀ (t : Set.Icc t₀ t₁) (x y : E),
      dist (g (x, t.1)) (g (y, t.1)) ≤ (Real.toNNReal (max (2 * M) Mx) : ℝ) * dist x y ^ (α : ℝ) :=
    fun t x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      have h2 : ‖g (x, t.1) - g (y, t.1)‖ ≤ 2 * M := (norm_sub_le _ _).trans (by
        linarith [hbound x t.1, hbound y t.1])
      exact (le_min h2 (hlip_x x y t.1)).trans
        (hmin_rpow hM hMx (norm_nonneg _) α.coe_nonneg (by exact_mod_cast hα))
  have ht : ∀ (x : E) (t s : Set.Icc t₀ t₁),
      dist (g (x, t.1)) (g (x, s.1)) ≤
        (Real.toNNReal (max (2 * M) Mt) : ℝ) * dist t.1 s.1 ^ ((α : ℝ) / 2) := fun x t s => by
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      have h2 : ‖g (x, t.1) - g (x, s.1)‖ ≤ 2 * M := (norm_sub_le _ _).trans (by
        linarith [hbound x t.1, hbound x s.1])
      have hα2 : (α : ℝ) / 2 ≤ 1 := by have : (α : ℝ) ≤ 1 := hα; linarith
      exact (le_min h2 (hlip_t x t.1 s.1)).trans
        (hmin_rpow hM hMt (abs_nonneg _) (by positivity) hα2)
  ParabolicHolderSpace.ofSpatialTemporalHolder
    (Cx := Real.toNNReal (max (2 * M) Mx)) (Ct := Real.toNNReal (max (2 * M) Mt))
    (fun p => g (p.space, p.time.1)) hcont (fun p => hbound p.space p.time.1) hx ht

@[simp] private lemma parabolicHolderOfLipschitz_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : α ≤ 1)
    (t₀ t₁ : ℝ) {M Mx Mt : ℝ} (hM : 0 ≤ M) (hMx : 0 ≤ Mx) (hMt : 0 ≤ Mt) (g : E × ℝ → F)
    (hbound : ∀ x t, ‖g (x, t)‖ ≤ M)
    (hlip_x : ∀ x y t, ‖g (x, t) - g (y, t)‖ ≤ Mx * ‖x - y‖)
    (hlip_t : ∀ x t s, ‖g (x, t) - g (x, s)‖ ≤ Mt * |t - s|)
    (p : ParabolicSlab E t₀ t₁) :
    parabolicHolderOfLipschitz hα t₀ t₁ hM hMx hMt g hbound hlip_x hlip_t p =
      g (p.space, p.time.1) :=
  rfl

private lemma holderSpace_add_apply {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : HolderSpace α X Y) (x : X) :
    (f + g) x = f x + g x :=
  rfl

private lemma norm_parabolicHolderOfLipschitz_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : α ≤ 1)
    (t₀ t₁ : ℝ) {M Mx Mt : ℝ} (hM : 0 ≤ M) (hMx : 0 ≤ Mx) (hMt : 0 ≤ Mt) (g : E × ℝ → F)
    (hbound : ∀ x t, ‖g (x, t)‖ ≤ M)
    (hlip_x : ∀ x y t, ‖g (x, t) - g (y, t)‖ ≤ Mx * ‖x - y‖)
    (hlip_t : ∀ x t s, ‖g (x, t) - g (x, s)‖ ≤ Mt * |t - s|) :
    ‖parabolicHolderOfLipschitz (E := E) (F := F) hα t₀ t₁ hM hMx hMt g hbound hlip_x
        hlip_t‖ ≤
      M + max (2 * M) Mx + max (2 * M) Mt := by
  dsimp only [parabolicHolderOfLipschitz]
  refine (ParabolicHolderSpace.norm_ofSpatialTemporalHolder_le hM _ _ _ _ _).trans ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]

private def spatialScalarHolder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M) :
    ParabolicHolderSpace α E t₀ t₁ ℝ :=
  have hM : 0 ≤ M := (abs_nonneg (φ 0)).trans (norm_phi_le hφ_bd 0)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  parabolicHolderOfLipschitz hα t₀ t₁ hM hM le_rfl (fun p => φ p.1)
    (fun x _ => by rw [Real.norm_eq_abs]; exact norm_phi_le hφ_bd x)
    (fun x y _ => convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hφ_diff z) (fun z _ => norm_fderiv_phi_le hφ_bd z)
      (Set.mem_univ y) (Set.mem_univ x))
    (fun x t s => by simp)

private def spatialGradHolder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M) :
    ParabolicHolderSpace α E t₀ t₁ (E →L[ℝ] ℝ) :=
  have hM : 0 ≤ M := (abs_nonneg (φ 0)).trans (norm_phi_le hφ_bd 0)
  have hφ_d1 : ContDiff ℝ 2 (fderiv ℝ φ) := hφ.fderiv_right (m := 2) (by norm_num)
  have hφ_d1_diff : Differentiable ℝ (fderiv ℝ φ) := hφ_d1.differentiable (by norm_num)
  parabolicHolderOfLipschitz hα t₀ t₁ hM hM le_rfl (fun p => fderiv ℝ φ p.1)
    (fun x _ => norm_fderiv_phi_le hφ_bd x)
    (fun x y _ => convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hφ_d1_diff z) (fun z _ => norm_fderiv2_phi_le hφ_bd z)
      (Set.mem_univ y) (Set.mem_univ x))
    (fun x t s => by simp)

private def spatialHessHolder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M) :
    ParabolicHolderSpace α E t₀ t₁ (E →L[ℝ] E →L[ℝ] ℝ) :=
  have hM : 0 ≤ M := (abs_nonneg (φ 0)).trans (norm_phi_le hφ_bd 0)
  have hφ_d1 : ContDiff ℝ 2 (fderiv ℝ φ) := hφ.fderiv_right (m := 2) (by norm_num)
  have hφ_d2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ φ)) := hφ_d1.fderiv_right (m := 1) (by norm_num)
  have hφ_d2_diff : Differentiable ℝ (fderiv ℝ (fderiv ℝ φ)) := hφ_d2.differentiable (by norm_num)
  parabolicHolderOfLipschitz hα t₀ t₁ hM hM le_rfl (fun p => fderiv ℝ (fderiv ℝ φ) p.1)
    (fun x _ => norm_fderiv2_phi_le hφ_bd x)
    (fun x y _ => convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hφ_d2_diff z) (fun z _ => norm_fderiv3_phi_le hφ_bd z)
      (Set.mem_univ y) (Set.mem_univ x))
    (fun x t s => by simp)

private def timeScalarHolder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M) :
    ParabolicHolderSpace α E t₀ t₁ ℝ :=
  have hM : 0 ≤ M := (abs_nonneg (ψ 0)).trans (norm_psi_le hψ_bd 0)
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  parabolicHolderOfLipschitz hα t₀ t₁ hM le_rfl hM (fun p => ψ p.2)
    (fun _ t => by rw [Real.norm_eq_abs]; exact norm_psi_le hψ_bd t)
    (fun x y t => by simp)
    (fun _ t s => convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ => (hψ_diff τ).hasDerivAt.hasDerivWithinAt)
      (fun τ _ => by rw [Real.norm_eq_abs]; exact norm_deriv_psi_le hψ_bd τ)
      (Set.mem_univ s) (Set.mem_univ t))

private def timeDerivHolder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M) :
    ParabolicHolderSpace α E t₀ t₁ ℝ :=
  have hM : 0 ≤ M := (abs_nonneg (ψ 0)).trans (norm_psi_le hψ_bd 0)
  have hψ2 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) ψ := by simpa using hψ
  have hψ_d1 : ContDiff ℝ (1 : ℕ) (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ2).2.2
  have hψ_d1_diff : Differentiable ℝ (deriv ψ) := hψ_d1.differentiable (by norm_num)
  parabolicHolderOfLipschitz hα t₀ t₁ hM le_rfl hM (fun p => deriv ψ p.2)
    (fun _ t => by rw [Real.norm_eq_abs]; exact norm_deriv_psi_le hψ_bd t)
    (fun x y t => by simp)
    (fun _ t s => convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ => (hψ_d1_diff τ).hasDerivAt.hasDerivWithinAt)
      (fun τ _ => by rw [Real.norm_eq_abs]; exact norm_deriv2_psi_le hψ_bd τ)
      (Set.mem_univ s) (Set.mem_univ t))

private lemma norm_spatial_holder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ} (hM : 0 ≤ M)
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M) :
    ‖spatialScalarHolder (t₀ := t₀) (t₁ := t₁) hα hφ hφ_bd‖ ≤ 5 * M ∧
      ‖spatialGradHolder (t₀ := t₀) (t₁ := t₁) hα hφ hφ_bd‖ ≤ 5 * M ∧
      ‖spatialHessHolder (t₀ := t₀) (t₁ := t₁) hα hφ hφ_bd‖ ≤ 5 * M := by
  have hmax : M + max (2 * M) M + max (2 * M) 0 ≤ 5 * M := by
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
  exact ⟨(norm_parabolicHolderOfLipschitz_le hα t₀ t₁ _ _ _ _ _ _ _).trans hmax,
    (norm_parabolicHolderOfLipschitz_le hα t₀ t₁ _ _ _ _ _ _ _).trans hmax,
    (norm_parabolicHolderOfLipschitz_le hα t₀ t₁ _ _ _ _ _ _ _).trans hmax⟩

private lemma norm_temporal_holder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ} (hM : 0 ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M) :
    ‖timeScalarHolder (E := E) (t₀ := t₀) (t₁ := t₁) hα hψ hψ_bd‖ ≤ 5 * M ∧
      ‖timeDerivHolder (E := E) (t₀ := t₀) (t₁ := t₁) hα hψ hψ_bd‖ ≤ 5 * M := by
  have hmax : M + max (2 * M) 0 + max (2 * M) M ≤ 5 * M := by
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
  exact ⟨(norm_parabolicHolderOfLipschitz_le (E := E) hα t₀ t₁ _ _ _ _ _ _ _).trans hmax,
    (norm_parabolicHolderOfLipschitz_le (E := E) hα t₀ t₁ _ _ _ _ _ _ _).trans hmax⟩

end Helpers

section SeparableCutoff

/-- Multiplication of `u : ParabolicC2HolderSpace α E t₀ t₁ ℝ` (`α ≤ 1`) by a separable smooth
cutoff `(x, t) ↦ φ x * ψ t`, where `φ` is `C³` with derivatives up to order `3` bounded by `M`
and `ψ` is `C²` with derivatives up to order `2` bounded by `M` (`GilTru`, Ch. 6). -/
def ParabolicC2HolderSpace.mulSeparable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M)
    (u : ParabolicC2HolderSpace α E t₀ t₁ ℝ) :
    ParabolicC2HolderSpace α E t₀ t₁ ℝ :=
  have hM : 0 ≤ M := (abs_nonneg (φ 0)).trans (norm_phi_le hφ_bd 0)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ_d1 : ContDiff ℝ 2 (fderiv ℝ φ) := hφ.fderiv_right (m := 2) (by norm_num)
  have hφ_d1_diff : Differentiable ℝ (fderiv ℝ φ) := hφ_d1.differentiable (by norm_num)
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  let hφ_cont : Continuous (fun p : ParabolicSlab E t₀ t₁ => φ p.space) :=
    hφ.continuous.comp ParabolicSlab.continuous_space
  let hψ_cont : Continuous (fun p : ParabolicSlab E t₀ t₁ => ψ p.time.1) :=
    hψ.continuous.comp (continuous_subtype_val.comp ParabolicSlab.continuous_time)
  let val_bcf : ParabolicSlab E t₀ t₁ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => φ p.space * ψ p.time.1 * u.val p)
      ((hφ_cont.mul hψ_cont).mul u.val.continuous) (M ^ 2 * ‖u.val‖) fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |φ p.space| * |ψ p.time.1| * |u.val p|
            ≤ M * M * ‖u.val‖ :=
              mul_le_mul (mul_le_mul (norm_phi_le hφ_bd p.space) (norm_psi_le hψ_bd p.time.1)
                (abs_nonneg _) hM) (u.val.norm_coe_le_norm p) (abs_nonneg _) (by positivity)
          _ = M ^ 2 * ‖u.val‖ := by ring
  let grad_bcf : ParabolicSlab E t₀ t₁ →ᵇ (E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => ψ p.time.1 • (φ p.space • u.grad p + u.val p • fderiv ℝ φ p.space))
      (hψ_cont.smul ((hφ_cont.smul u.grad.continuous).add
        (u.val.continuous.smul (hφ_d1.continuous.comp ParabolicSlab.continuous_space))))
      (M ^ 2 * (‖u.grad‖ + ‖u.val‖)) fun p => by
        rw [norm_smul, Real.norm_eq_abs]
        have hin : ‖φ p.space • u.grad p + u.val p • fderiv ℝ φ p.space‖ ≤
            M * (‖u.grad‖ + ‖u.val‖) := by
          calc ‖φ p.space • u.grad p + u.val p • fderiv ℝ φ p.space‖
              ≤ ‖φ p.space • u.grad p‖ + ‖u.val p • fderiv ℝ φ p.space‖ := norm_add_le _ _
            _ = |φ p.space| * ‖u.grad p‖ + |u.val p| * ‖fderiv ℝ φ p.space‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ M * ‖u.grad‖ + ‖u.val‖ * M :=
                add_le_add
                  (mul_le_mul (norm_phi_le hφ_bd p.space) (u.grad.norm_coe_le_norm p)
                    (norm_nonneg _) hM)
                  (mul_le_mul (u.val.norm_coe_le_norm p) (norm_fderiv_phi_le hφ_bd p.space)
                    (norm_nonneg _) (norm_nonneg _))
            _ = M * (‖u.grad‖ + ‖u.val‖) := by ring
        calc |ψ p.time.1| * ‖φ p.space • u.grad p + u.val p • fderiv ℝ φ p.space‖
            ≤ M * (M * (‖u.grad‖ + ‖u.val‖)) :=
              mul_le_mul (norm_psi_le hψ_bd p.time.1) hin (norm_nonneg _) hM
          _ = M ^ 2 * (‖u.grad‖ + ‖u.val‖) := by ring
  let B_smulRight : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)
  let hess_H : ParabolicHolderSpace α E t₀ t₁ (E →L[ℝ] E →L[ℝ] ℝ) :=
    ParabolicHolderSpace.mulLeftL (timeScalarHolder hα hψ hψ_bd)
      (ParabolicHolderSpace.mulLeftL (spatialScalarHolder hα hφ hφ_bd) u.hess +
        holderSpace_compBilinear B_smulRight (spatialGradHolder hα hφ hφ_bd)
          (ParabolicC2HolderSpace.spaceDerivHolderL hα u) +
        holderSpace_compBilinear B_smulRight (ParabolicC2HolderSpace.spaceDerivHolderL hα u)
          (spatialGradHolder hα hφ hφ_bd) +
        ParabolicHolderSpace.mulLeftL (ParabolicC2HolderSpace.valueHolderL hα u)
          (spatialHessHolder hα hφ hφ_bd))
  let dt_H : ParabolicHolderSpace α E t₀ t₁ ℝ :=
    ParabolicHolderSpace.mulLeftL (spatialScalarHolder hα hφ hφ_bd)
      (ParabolicHolderSpace.mulLeftL (timeDerivHolder hα hψ hψ_bd)
          (ParabolicC2HolderSpace.valueHolderL hα u) +
        ParabolicHolderSpace.mulLeftL (timeScalarHolder hα hψ hψ_bd) u.dt)
  { val := val_bcf
    grad := grad_bcf
    hess := hess_H
    dt := dt_H
    hasFDeriv_val := fun t x => by
      have hprod := (hφ_diff x).hasFDerivAt.mul (u.hasFDeriv_val t x)
      have hsc := hprod.const_smul (ψ t.1)
      have hfun : (fun y => ψ t.1 * (φ y * u.val ⟨y, t⟩)) = fun y => val_bcf ⟨y, t⟩ := by
        ext y; change ψ t.1 * (φ y * u.val ⟨y, t⟩) = φ y * ψ t.1 * u.val ⟨y, t⟩; ring
      rw [← hfun]
      exact hsc
    hasFDeriv_grad := fun t x => by
      have h1 := (hφ_diff x).hasFDerivAt.smul (u.hasFDeriv_grad t x)
      have h2 := (u.hasFDeriv_val t x).smul (hφ_d1_diff x).hasFDerivAt
      have hsc := (h1.add h2).const_smul (ψ t.1)
      have hhess_pt : hess_H ⟨x, t⟩ =
          ψ t.1 • ((φ x • u.hess ⟨x, t⟩ + (fderiv ℝ φ x).smulRight (u.grad ⟨x, t⟩)) +
            (u.val ⟨x, t⟩ • fderiv ℝ (fderiv ℝ φ) x +
              (u.grad ⟨x, t⟩).smulRight (fderiv ℝ φ x))) := by
        dsimp only [hess_H]
        rw [ParabolicHolderSpace.mulLeftL_apply]
        simp only [holderSpace_add_apply, ParabolicHolderSpace.mulLeftL_apply,
          holderSpace_compBilinear_apply, ParabolicC2HolderSpace.spaceDerivHolderL_apply,
          ParabolicC2HolderSpace.valueHolderL_apply]
        have hψv : timeScalarHolder (E := E) (t₀ := t₀) (t₁ := t₁) hα hψ hψ_bd ⟨x, t⟩ =
            ψ t.1 :=
          rfl
        have hφv : spatialScalarHolder (t₀ := t₀) (t₁ := t₁) hα hφ hφ_bd ⟨x, t⟩ = φ x := rfl
        have hDφv : spatialGradHolder (t₀ := t₀) (t₁ := t₁) hα hφ hφ_bd ⟨x, t⟩ =
            fderiv ℝ φ x :=
          rfl
        have hD2φv : spatialHessHolder (t₀ := t₀) (t₁ := t₁) hα hφ hφ_bd ⟨x, t⟩ =
            fderiv ℝ (fderiv ℝ φ) x :=
          rfl
        rw [hψv, hφv, hDφv, hD2φv]
        congr 1
        dsimp only [B_smulRight]
        simp only [ContinuousLinearMap.smulRightL_apply_apply]
        abel
      rw [hhess_pt]
      exact hsc
    hasDeriv_time := fun x t => by
      have hψt : HasDerivWithinAt ψ (deriv ψ t.1) (Set.Icc t₀ t₁) t.1 :=
        (hψ_diff t.1).hasDerivAt.hasDerivWithinAt
      have hmul := (hψt.mul (u.hasDeriv_time x t)).const_mul (φ x)
      refine (hmul.congr (fun s hs => ?_) (by
        change (if hs : t.1 ∈ Set.Icc t₀ t₁ then val_bcf ⟨x, ⟨t.1, hs⟩⟩ else 0) =
          φ x * (ψ t.1 * if hs : t.1 ∈ Set.Icc t₀ t₁ then u.val ⟨x, ⟨t.1, hs⟩⟩ else 0)
        rw [dite_eq_left t.2, dite_eq_left t.2]
        change φ x * ψ t.1 * u.val ⟨x, ⟨t.1, t.2⟩⟩ = φ x * (ψ t.1 * u.val ⟨x, ⟨t.1, t.2⟩⟩)
        ring)).congr_deriv ?_
      · change (if hs' : s ∈ Set.Icc t₀ t₁ then val_bcf ⟨x, ⟨s, hs'⟩⟩ else 0) =
          φ x * (ψ s * if hs' : s ∈ Set.Icc t₀ t₁ then u.val ⟨x, ⟨s, hs'⟩⟩ else 0)
        rw [dite_eq_left hs, dite_eq_left hs]
        change φ x * ψ s * u.val ⟨x, ⟨s, hs⟩⟩ = φ x * (ψ s * u.val ⟨x, ⟨s, hs⟩⟩)
        ring
      · dsimp only [dt_H]
        rw [ParabolicHolderSpace.mulLeftL_apply, holderSpace_add_apply,
          ParabolicHolderSpace.mulLeftL_apply, ParabolicHolderSpace.mulLeftL_apply,
          ParabolicC2HolderSpace.valueHolderL_apply, dite_eq_left t.2]
        have hφv : spatialScalarHolder (t₀ := t₀) (t₁ := t₁) hα hφ hφ_bd ⟨x, t⟩ = φ x := rfl
        have hψv : timeScalarHolder (E := E) (t₀ := t₀) (t₁ := t₁) hα hψ hψ_bd ⟨x, t⟩ = ψ t.1 :=
          rfl
        have hψ'v : timeDerivHolder (E := E) (t₀ := t₀) (t₁ := t₁) hα hψ hψ_bd ⟨x, t⟩ =
            deriv ψ t.1 :=
          rfl
        rw [hφv, hψv, hψ'v]
        simp only [smul_eq_mul] }

@[simp] theorem ParabolicC2HolderSpace.mulSeparable_val
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M)
    (u : ParabolicC2HolderSpace α E t₀ t₁ ℝ) (p : ParabolicSlab E t₀ t₁) :
    (ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd u).val p =
      φ p.space * ψ p.time.1 * u.val p :=
  rfl

@[simp] theorem ParabolicC2HolderSpace.mulSeparable_grad
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M)
    (u : ParabolicC2HolderSpace α E t₀ t₁ ℝ) (p : ParabolicSlab E t₀ t₁) :
    (ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd u).grad p =
      ψ p.time.1 • (φ p.space • u.grad p + u.val p • fderiv ℝ φ p.space) :=
  rfl

@[simp] theorem ParabolicC2HolderSpace.mulSeparable_hess
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M)
    (u : ParabolicC2HolderSpace α E t₀ t₁ ℝ) (p : ParabolicSlab E t₀ t₁) (v w : E) :
    (ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd u).hess p v w =
      ψ p.time.1 * (φ p.space * u.hess p v w + fderiv ℝ φ p.space v * u.grad p w +
        u.grad p v * fderiv ℝ φ p.space w + u.val p * fderiv ℝ (fderiv ℝ φ) p.space v w) := by
  dsimp only [ParabolicC2HolderSpace.mulSeparable]
  simp only [ParabolicHolderSpace.mulLeftL_apply, holderSpace_add_apply,
    holderSpace_compBilinear_apply, ParabolicC2HolderSpace.spaceDerivHolderL_apply,
    ParabolicC2HolderSpace.valueHolderL_apply, add_apply, smul_apply, smul_eq_mul]
  have h1 : spatialScalarHolder (t₀ := t₀) (t₁ := t₁) hα hφ hφ_bd p = φ p.space := rfl
  have h2 : spatialGradHolder (t₀ := t₀) (t₁ := t₁) hα hφ hφ_bd p = fderiv ℝ φ p.space := rfl
  have h3 : spatialHessHolder (t₀ := t₀) (t₁ := t₁) hα hφ hφ_bd p =
      fderiv ℝ (fderiv ℝ φ) p.space := rfl
  have h4 : timeScalarHolder (E := E) (t₀ := t₀) (t₁ := t₁) hα hψ hψ_bd p = ψ p.time.1 := rfl
  simp only [ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, h1, h2, h3, h4, smul_apply, smul_eq_mul]

@[simp] theorem ParabolicC2HolderSpace.mulSeparable_dt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M)
    (u : ParabolicC2HolderSpace α E t₀ t₁ ℝ) (p : ParabolicSlab E t₀ t₁) :
    (ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd u).dt p =
      φ p.space * (deriv ψ p.time.1 * u.val p + ψ p.time.1 * u.dt p) := by
  dsimp only [ParabolicC2HolderSpace.mulSeparable]
  simp only [ParabolicHolderSpace.mulLeftL_apply, holderSpace_add_apply,
    ParabolicC2HolderSpace.valueHolderL_apply, smul_eq_mul]
  rfl

@[simp] theorem ParabolicC2HolderSpace.mulSeparable_traceAt_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M)
    (t : Set.Icc t₀ t₁) (u : ParabolicC2HolderSpace α E t₀ t₁ ℝ) (x : E) :
    ParabolicC2HolderSpace.traceAt t
        (ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd u) x =
      φ x * ψ t.1 * u.val ⟨x, t⟩ :=
  rfl

/-- Multiplying by a separable cutoff preserves zero initial (fixed-time) trace. -/
theorem ParabolicC2HolderSpace.mulSeparable_traceAt_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M)
    (t : Set.Icc t₀ t₁) {u : ParabolicC2HolderSpace α E t₀ t₁ ℝ}
    (hu : ParabolicC2HolderSpace.traceAt t u = 0) :
    ParabolicC2HolderSpace.traceAt t
        (ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd u) = 0 := by
  refine CkHolderSpace.ext fun x => ?_
  rw [ParabolicC2HolderSpace.mulSeparable_traceAt_apply]
  have hx : u.val ⟨x, t⟩ = 0 := by
    have h := congrFun (congrArg (fun g : CkHolderSpace 2 α E ℝ => (g : E → ℝ)) hu) x
    simpa only [ParabolicC2HolderSpace.traceAt_apply, CkHolderSpace.coe_zero, Pi.zero_apply]
      using h
  simp [hx]

/-- Interval-uniform norm bound for multiplication by a separable cutoff:
`‖mulSeparable ... u‖ ≤ 552 * M^2 * ‖u‖`, independent of `t₀, t₁, α`, and `u`
(`GilTru`, Ch. 6). -/
theorem ParabolicC2HolderSpace.norm_mulSeparable_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ M : ℝ}
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ_bd : ∀ k ≤ 3, ∀ x : E, ‖iteratedFDeriv ℝ k φ x‖ ≤ M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ k ≤ 2, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ M)
    (u : ParabolicC2HolderSpace α E t₀ t₁ ℝ) :
    ‖ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd u‖ ≤ 552 * M ^ 2 * ‖u‖ := by
  have hM : 0 ≤ M := (abs_nonneg (φ 0)).trans (norm_phi_le hφ_bd 0)
  let ζu := ParabolicC2HolderSpace.mulSeparable hα hφ hφ_bd hψ hψ_bd u
  have hhess_le : ‖u.hess‖ ≤ ‖u‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.dt]
  have hdt_le : ‖u.dt‖ ≤ ‖u‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.hess]
  have hval : ‖ζu.val‖ ≤ M ^ 2 * ‖u.val‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => by
      dsimp only [ζu, ParabolicC2HolderSpace.mulSeparable,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (norm_phi_le hφ_bd p.space) (norm_psi_le hψ_bd p.time.1)
        (abs_nonneg _) hM) (u.val.norm_coe_le_norm p) (abs_nonneg _) (by positivity)
      |>.trans_eq (by ring)
  have hgrad : ‖ζu.grad‖ ≤ M ^ 2 * (‖u.grad‖ + ‖u.val‖) :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => by
      dsimp only [ζu]
      rw [ParabolicC2HolderSpace.mulSeparable_grad, norm_smul, Real.norm_eq_abs]
      have hin : ‖φ p.space • u.grad p + u.val p • fderiv ℝ φ p.space‖ ≤
          M * (‖u.grad‖ + ‖u.val‖) := by
        calc ‖φ p.space • u.grad p + u.val p • fderiv ℝ φ p.space‖
            ≤ ‖φ p.space • u.grad p‖ + ‖u.val p • fderiv ℝ φ p.space‖ := norm_add_le _ _
          _ = |φ p.space| * ‖u.grad p‖ + |u.val p| * ‖fderiv ℝ φ p.space‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ M * ‖u.grad‖ + ‖u.val‖ * M :=
              add_le_add
                (mul_le_mul (norm_phi_le hφ_bd p.space) (u.grad.norm_coe_le_norm p)
                  (norm_nonneg _) hM)
                (mul_le_mul (u.val.norm_coe_le_norm p) (norm_fderiv_phi_le hφ_bd p.space)
                  (norm_nonneg _) (norm_nonneg _))
          _ = M * (‖u.grad‖ + ‖u.val‖) := by ring
      exact (mul_le_mul (norm_psi_le hψ_bd p.time.1) hin (norm_nonneg _) hM).trans_eq (by ring)
  have hval_grad : ‖ζu.val‖ + ‖ζu.grad‖ ≤ 2 * M ^ 2 * ‖u‖ := by
    have : ‖u.val‖ + (‖u.grad‖ + ‖u.val‖) ≤ 2 * ‖u‖ := by
      rw [ParabolicC2HolderSpace.norm_def]
      linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.hess, norm_nonneg u.dt]
    nlinarith [sq_nonneg M]
  have ⟨hφ_H, hDφ_H, hD2φ_H⟩ := norm_spatial_holder_le (t₀ := t₀) (t₁ := t₁) hα hM hφ hφ_bd
  have ⟨hψ_H, hψ'_H⟩ := norm_temporal_holder_le (E := E) (t₀ := t₀) (t₁ := t₁) hα hM hψ hψ_bd
  have hB : ‖(ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) :
      (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.norm_smulRightL_le
  have hbilin_le : ∀ (f g : ParabolicHolderSpace α E t₀ t₁ (E →L[ℝ] ℝ)),
      ‖holderSpace_compBilinear (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)) f g‖ ≤
        ‖f‖ * ‖g‖ := fun f g => by
    have h1 := (holderSpace_compBilinear (α := α) (X := ParabolicSlab E t₀ t₁)
      (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)) f).le_opNorm g
    have h2 := (holderSpace_compBilinear (α := α) (X := ParabolicSlab E t₀ t₁)
      (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ))).le_opNorm f
    have h3 := holderSpace_norm_compBilinear_le (α := α) (X := ParabolicSlab E t₀ t₁)
      (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ))
    exact h1.trans ((mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right
      (h3.trans hB) (norm_nonneg f))) (norm_nonneg g)).trans_eq (by rw [one_mul]))
  have hhess : ‖ζu.hess‖ ≤ 400 * M ^ 2 * ‖u‖ := by
    change ‖ParabolicHolderSpace.mulLeftL (timeScalarHolder hα hψ hψ_bd) _‖ ≤ _
    refine (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans ?_
    calc ‖timeScalarHolder (E := E) (t₀ := t₀) (t₁ := t₁) hα hψ hψ_bd‖ *
          ‖ParabolicHolderSpace.mulLeftL (spatialScalarHolder hα hφ hφ_bd) u.hess +
            holderSpace_compBilinear (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ))
              (spatialGradHolder hα hφ hφ_bd) (ParabolicC2HolderSpace.spaceDerivHolderL hα u) +
            holderSpace_compBilinear (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ))
              (ParabolicC2HolderSpace.spaceDerivHolderL hα u) (spatialGradHolder hα hφ hφ_bd) +
            ParabolicHolderSpace.mulLeftL (ParabolicC2HolderSpace.valueHolderL hα u)
              (spatialHessHolder hα hφ hφ_bd)‖
        ≤ (5 * M) * (5 * M * ‖u‖ + 5 * M * (5 * ‖u‖) + (5 * ‖u‖) * (5 * M) +
            (5 * ‖u‖) * (5 * M)) := by
          refine mul_le_mul hψ_H ?_ (norm_nonneg _) (by positivity)
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add
              ((ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
                (mul_le_mul hφ_H hhess_le (norm_nonneg _) (by positivity)))
              ((hbilin_le _ _).trans (mul_le_mul hDφ_H (norm_spaceDerivHolderL_le hα u)
                (norm_nonneg _) (by positivity)))))
            ((hbilin_le _ _).trans (mul_le_mul (norm_spaceDerivHolderL_le hα u) hDφ_H
              (norm_nonneg _) (by positivity)))))
            ((ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
              (mul_le_mul (norm_valueHolderL_le hα u) hD2φ_H (norm_nonneg _) (by positivity))))
      _ = 400 * M ^ 2 * ‖u‖ := by ring
  have hdt : ‖ζu.dt‖ ≤ 150 * M ^ 2 * ‖u‖ := by
    change ‖ParabolicHolderSpace.mulLeftL (spatialScalarHolder hα hφ hφ_bd) _‖ ≤ _
    refine (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans ?_
    calc ‖spatialScalarHolder (t₀ := t₀) (t₁ := t₁) hα hφ hφ_bd‖ *
          ‖ParabolicHolderSpace.mulLeftL (timeDerivHolder hα hψ hψ_bd)
              (ParabolicC2HolderSpace.valueHolderL hα u) +
            ParabolicHolderSpace.mulLeftL (timeScalarHolder hα hψ hψ_bd) u.dt‖
        ≤ (5 * M) * (5 * M * (5 * ‖u‖) + 5 * M * ‖u‖) := by
          refine mul_le_mul hφ_H ?_ (norm_nonneg _) (by positivity)
          exact (norm_add_le _ _).trans (add_le_add
            ((ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
              (mul_le_mul hψ'_H (norm_valueHolderL_le hα u) (norm_nonneg _) (by positivity)))
            ((ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
              (mul_le_mul hψ_H hdt_le (norm_nonneg _) (by positivity))))
      _ = 150 * M ^ 2 * ‖u‖ := by ring
  rw [show ‖ζu‖ = ‖ζu.val‖ + ‖ζu.grad‖ + ‖ζu.hess‖ + ‖ζu.dt‖
    from ParabolicC2HolderSpace.norm_def ζu]
  linarith

/-- Smooth compactly supported bump cutoffs rescaled to radius `r > 0` and centered at arbitrary
`x₀ : E` obey uniform derivative bounds `M * r⁻ʲ` (`j ≤ k`) independent of `x₀` and `r`. -/
theorem exists_contDiff_cutoff_bounds
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E]
    {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∀ x, ‖x - x₀‖ ≤ rIn * r → φ x = 1) ∧
        (∀ x, rOut * r ≤ ‖x - x₀‖ → φ x = 0) ∧
        (∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ M * (r⁻¹) ^ j) := by
  let b : ContDiffBump (0 : E) :=
    { rIn := rIn
      rOut := rOut
      rIn_pos := hrIn
      rIn_lt_rOut := hlt }
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (b : E → ℝ) := b.contDiff (n := (⊤ : ℕ∞))
  obtain ⟨M, hM0, hM⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv hb_cd k
  refine ⟨M, hM0, fun x₀ {r} hr => ?_⟩
  let L : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  let φ : E → ℝ := fun x => b (r⁻¹ • (x - x₀))
  have hL_norm : ‖L‖ ≤ r⁻¹ := by
    dsimp only [L]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le
  refine ⟨φ, hb_cd.comp (L.contDiff.comp (contDiff_id.sub contDiff_const)),
    fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => ?_, fun x hx => ?_, fun j hj x => ?_⟩
  · apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc r⁻¹ * ‖x - x₀‖ ≤ r⁻¹ * (rIn * r) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr.le)
      _ = rIn := by field_simp
  · apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc rOut = r⁻¹ * (rOut * r) := by field_simp
      _ ≤ r⁻¹ * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr.le)
  · have hsub : φ = (fun y => (b ∘ L) (y - x₀)) := rfl
    have hj_le : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
    rw [hsub, iteratedFDeriv_comp_sub, L.iteratedFDeriv_comp_right hb_cd (x - x₀) hj_le]
    have hcomp := (iteratedFDeriv ℝ j (b : E → ℝ) (L (x - x₀))).norm_compContinuousLinearMap_le
      (fun _ => L)
    have hprod : (∏ _i : Fin j, ‖L‖) ≤ (r⁻¹) ^ j := by
      rw [Finset.prod_const, Finset.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg L) hL_norm j
    calc ‖(iteratedFDeriv ℝ j (b : E → ℝ) (L (x - x₀))).compContinuousLinearMap (fun _ => L)‖
        ≤ ‖iteratedFDeriv ℝ j (b : E → ℝ) (L (x - x₀))‖ * ∏ _i : Fin j, ‖L‖ := hcomp
      _ ≤ M * (r⁻¹) ^ j :=
          mul_le_mul (hM j hj (L (x - x₀))) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg L) hM0

end SeparableCutoff

end

end AnalysisBase.Holder

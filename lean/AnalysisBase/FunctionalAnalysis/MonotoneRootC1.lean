/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The `C¹` Root of a Strictly Monotone Parametrized Equation

Let `G : ℝ → ℝ → ℝ` (parameter `θ`, unknown `r`) be `C¹` on an open set `U ⊆ ℝ × ℝ` containing
`[a, b] × J`, with `J` open. If for each `θ ∈ [a, b]` the equation `G θ r = 0` has exactly one
solution `R θ ∈ J` with `∂ᵣG (θ, R θ) ≠ 0`, then `R` is `C¹` on `[a, b]` (one-sided at the
endpoints) with `R' = -∂_θG / ∂ᵣG`, and the sign of `∂_θG / ∂ᵣG` decides the monotonicity of `R`.
Existence of the root follows from the intermediate value theorem when `G θ` is continuous,
strictly decreasing and changes sign on `J`.

## Main results

* `AnalysisBase.FunctionalAnalysis.hasDerivWithinAt_root`: derivative of `R` within `[a, b]`.
* `AnalysisBase.FunctionalAnalysis.contDiffOn_root`: `ContDiffOn ℝ 1 R (Icc a b)`.
* `AnalysisBase.FunctionalAnalysis.strictMonoOn_root`, `strictAntiOn_root`, `monotoneOn_root`,
  `antitoneOn_root`: sign tests.
* `AnalysisBase.FunctionalAnalysis.existsUnique_root`: existence and uniqueness of the root.

Sources: Krantz and Parks, *The Implicit Function Theorem*, Chapter 3; Milgrom and Shannon,
"Monotone comparative statics", Econometrica 62 (1994); Topkis, *Supermodularity and
Complementarity* (1998).
-/

open Set Filter Topology

namespace AnalysisBase.FunctionalAnalysis

section Root

variable {G : ℝ → ℝ → ℝ} {a b : ℝ} {J : Set ℝ} {U : Set (ℝ × ℝ)}

/-- Partial derivative in the first variable of a function `C¹` on an open set. -/
private theorem hasDerivAt_fst_of_contDiffOn (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) U) {z : ℝ × ℝ} (hz : z ∈ U) :
    HasDerivAt (fun s => G s z.2) (fderiv ℝ (Function.uncurry G) z (1, 0)) z.1 := by
  have hd : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) z) z :=
    ((hG.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (s, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact hd.comp_hasDerivAt z.1 hl

/-- Partial derivative in the second variable of a function `C¹` on an open set. -/
private theorem hasDerivAt_snd_of_contDiffOn (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) U) {z : ℝ × ℝ} (hz : z ∈ U) :
    HasDerivAt (G z.1) (fderiv ℝ (Function.uncurry G) z (0, 1)) z.2 := by
  have hd : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) z) z :=
    ((hG.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (z.1, s)) ((0 : ℝ), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact hd.comp_hasDerivAt z.2 hl

/-- The core local statement: at a point `θ₀ ∈ [a, b]`, `R` has the derivative
`-∂_θG / ∂ᵣG` within `[a, b]`. -/
theorem hasDerivWithinAt_root (hJ : IsOpen J) (hU : IsOpen U) (hsub : Icc a b ×ˢ J ⊆ U)
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) U) {R : ℝ → ℝ}
    (hroot : ∀ θ ∈ Icc a b, R θ ∈ J ∧ G θ (R θ) = 0)
    (huniq : ∀ θ ∈ Icc a b, ∀ r ∈ J, G θ r = 0 → r = R θ)
    (hnz : ∀ θ ∈ Icc a b, deriv (G θ) (R θ) ≠ 0) :
    ∀ θ ∈ Icc a b, HasDerivWithinAt R
      (-(deriv (fun s => G s (R θ)) θ) / deriv (G θ) (R θ)) (Icc a b) θ := by
  intro θ₀ hθ₀
  set r₀ : ℝ := R θ₀ with hr₀
  have hr₀J : r₀ ∈ J := (hroot θ₀ hθ₀).1
  have hG₀ : G θ₀ r₀ = 0 := (hroot θ₀ hθ₀).2
  have hu : (θ₀, r₀) ∈ U := hsub ⟨hθ₀, hr₀J⟩
  have hUn : U ∈ 𝓝 (θ₀, r₀) := hU.mem_nhds hu
  have hfd : ContinuousOn (fderiv ℝ (Function.uncurry G)) U :=
    hG.continuousOn_fderiv_of_isOpen hU le_rfl
  have hfdat : ContinuousAt (fderiv ℝ (Function.uncurry G)) (θ₀, r₀) :=
    hfd.continuousAt hUn
  -- partial derivatives as continuous linear maps
  set f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun θ r =>
    (fderiv ℝ (Function.uncurry G) (θ, r)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0) with hf₁
  set f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun θ r =>
    (fderiv ℝ (Function.uncurry G) (θ, r)).comp
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) with hf₂
  have df₁ : ∀ᶠ v in 𝓝 (θ₀, r₀), HasFDerivAt (fun s => G s v.2) (f₁ v.1 v.2) v.1 := by
    filter_upwards [hUn] with v hv
    have hd : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) v) v :=
      ((hG.contDiffAt (hU.mem_nhds hv)).differentiableAt one_ne_zero).hasFDerivAt
    have hl : HasFDerivAt (fun s : ℝ => (s, v.2)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) v.1 :=
      (hasFDerivAt_id v.1).prodMk (hasFDerivAt_const v.2 v.1)
    exact hd.comp v.1 hl
  have df₂ : ∀ᶠ v in 𝓝 (θ₀, r₀), HasFDerivAt (fun s => G v.1 s) (f₂ v.1 v.2) v.2 := by
    filter_upwards [hUn] with v hv
    have hd : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) v) v :=
      ((hG.contDiffAt (hU.mem_nhds hv)).differentiableAt one_ne_zero).hasFDerivAt
    have hl : HasFDerivAt (fun s : ℝ => (v.1, s))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) v.2 :=
      (hasFDerivAt_const v.1 v.2).prodMk (hasFDerivAt_id v.2)
    exact hd.comp v.2 hl
  have cf₁ : ContinuousAt (Function.uncurry f₁) (θ₀, r₀) :=
    (hfdat.clm_comp continuousAt_const)
  have cf₂ : ContinuousAt (Function.uncurry f₂) (θ₀, r₀) :=
    (hfdat.clm_comp continuousAt_const)
  -- the values of the partial derivatives
  have hd1 : deriv (fun s => G s r₀) θ₀ = f₁ θ₀ r₀ 1 := by
    rw [(hasDerivAt_fst_of_contDiffOn hU hG hu).deriv]
    rfl
  have hd2 : deriv (G θ₀) r₀ = f₂ θ₀ r₀ 1 := by
    rw [(hasDerivAt_snd_of_contDiffOn hU hG hu).deriv]
    rfl
  have hc₂ : f₂ θ₀ r₀ 1 ≠ 0 := by rw [← hd2]; exact hnz θ₀ hθ₀
  have hf₂x : ∀ x : ℝ, f₂ θ₀ r₀ x = x * f₂ θ₀ r₀ 1 := fun x => by
    have := (f₂ θ₀ r₀).map_smul x 1
    simpa using this
  have if₂u : (f₂ θ₀ r₀).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (f₂ θ₀ r₀ 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · refine ContinuousLinearMap.ext_ring ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      rw [hf₂x]
      field_simp
    · refine ContinuousLinearMap.ext_ring ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      field_simp
  -- the implicit function
  set ψ : ℝ → ℝ := implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u with hψ
  have hψt : Tendsto ψ (𝓝 θ₀) (𝓝 r₀) := tendsto_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hψeq : ∀ᶠ θ in 𝓝 θ₀, G θ (ψ θ) = G θ₀ r₀ :=
    eventually_apply_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hψ0 : ψ θ₀ = r₀ := by
    have := (eventually_apply_eq_iff_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u).self_of_nhds
    exact this.1 rfl
  have hψd := hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hψder : HasDerivAt ψ (-(f₂ θ₀ r₀).inverse (f₁ θ₀ r₀ 1)) θ₀ := by
    simpa using hψd.hasFDerivAt.hasDerivAt
  have hinv : (f₂ θ₀ r₀).inverse (f₁ θ₀ r₀ 1) = f₁ θ₀ r₀ 1 / f₂ θ₀ r₀ 1 := by
    rw [if₂u.inverse_apply_eq, hf₂x]
    field_simp
  -- `R = ψ` near `θ₀` on `[a, b]`
  have hRψ : R =ᶠ[𝓝[Icc a b] θ₀] ψ := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hψt.eventually (hJ.mem_nhds hr₀J), hψeq] with θ hψJ hGθ hθ
    exact (huniq θ hθ (ψ θ) hψJ (by rw [hGθ, hG₀])).symm
  have := hψder.hasDerivWithinAt.congr_of_eventuallyEq hRψ (by rw [hψ0])
  rw [hd1, hd2]
  convert this using 1
  rw [hinv]; ring

/-- **Regularity of the root.** `R` is `C¹` on `[a, b]` (one-sided at the endpoints). -/
theorem contDiffOn_root (hab : a ≤ b) (hJ : IsOpen J) (hU : IsOpen U) (hsub : Icc a b ×ˢ J ⊆ U)
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) U) {R : ℝ → ℝ}
    (hroot : ∀ θ ∈ Icc a b, R θ ∈ J ∧ G θ (R θ) = 0)
    (huniq : ∀ θ ∈ Icc a b, ∀ r ∈ J, G θ r = 0 → r = R θ)
    (hnz : ∀ θ ∈ Icc a b, deriv (G θ) (R θ) ≠ 0) : ContDiffOn ℝ 1 R (Icc a b) := by
  have hder := hasDerivWithinAt_root hJ hU hsub hG hroot huniq hnz
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Icc_self]
    exact fun x hx => by rw [mem_singleton_iff.mp hx]; exact contDiffWithinAt_singleton
  have hUD : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hlt
  rw [contDiffOn_one_iff_derivWithin hUD]
  refine ⟨fun θ hθ => (hder θ hθ).differentiableWithinAt, ?_⟩
  have hRc : ContinuousOn R (Icc a b) := fun θ hθ => (hder θ hθ).continuousWithinAt
  have hz : ContinuousOn (fun θ => (θ, R θ)) (Icc a b) := continuousOn_id.prodMk hRc
  have hmaps : MapsTo (fun θ => (θ, R θ)) (Icc a b) U := fun θ hθ => hsub ⟨hθ, (hroot θ hθ).1⟩
  have hfd : ContinuousOn (fderiv ℝ (Function.uncurry G)) U :=
    hG.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcomp : ContinuousOn (fun θ => fderiv ℝ (Function.uncurry G) (θ, R θ)) (Icc a b) :=
    hfd.comp hz hmaps
  have hV : ContinuousOn (fun θ => -(fderiv ℝ (Function.uncurry G) (θ, R θ) (1, 0)) /
      fderiv ℝ (Function.uncurry G) (θ, R θ) (0, 1)) (Icc a b) := by
    refine (hcomp.clm_apply continuousOn_const).neg.div (hcomp.clm_apply continuousOn_const) ?_
    intro θ hθ
    have := (hasDerivAt_snd_of_contDiffOn hU hG (hmaps hθ)).deriv
    simp only at this
    rw [← this]
    exact hnz θ hθ
  refine hV.congr fun θ hθ => ?_
  rw [(hder θ hθ).derivWithin (hUD θ hθ)]
  have h1 := (hasDerivAt_fst_of_contDiffOn hU hG (hmaps hθ)).deriv
  have h2 := (hasDerivAt_snd_of_contDiffOn hU hG (hmaps hθ)).deriv
  simp only at h1 h2
  rw [h1, h2]

/-- Helper: the derivative of the root at an interior point. -/
private theorem hasDerivAt_root_of_mem_Ioo (hJ : IsOpen J) (hU : IsOpen U)
    (hsub : Icc a b ×ˢ J ⊆ U) (hG : ContDiffOn ℝ 1 (Function.uncurry G) U) {R : ℝ → ℝ}
    (hroot : ∀ θ ∈ Icc a b, R θ ∈ J ∧ G θ (R θ) = 0)
    (huniq : ∀ θ ∈ Icc a b, ∀ r ∈ J, G θ r = 0 → r = R θ)
    (hnz : ∀ θ ∈ Icc a b, deriv (G θ) (R θ) ≠ 0) {θ : ℝ} (hθ : θ ∈ Ioo a b) :
    HasDerivAt R (-(deriv (fun s => G s (R θ)) θ / deriv (G θ) (R θ))) θ := by
  have := (hasDerivWithinAt_root hJ hU hsub hG hroot huniq hnz θ
    (Ioo_subset_Icc_self hθ)).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)
  rwa [neg_div] at this

/-- **Monotonicity (strictly increasing).** If `∂_θG / ∂ᵣG < 0` along the root, `R` is strictly
increasing on `[a, b]`. -/
theorem strictMonoOn_root (hJ : IsOpen J) (hU : IsOpen U)
    (hsub : Icc a b ×ˢ J ⊆ U) (hG : ContDiffOn ℝ 1 (Function.uncurry G) U) {R : ℝ → ℝ}
    (hroot : ∀ θ ∈ Icc a b, R θ ∈ J ∧ G θ (R θ) = 0)
    (huniq : ∀ θ ∈ Icc a b, ∀ r ∈ J, G θ r = 0 → r = R θ)
    (hnz : ∀ θ ∈ Icc a b, deriv (G θ) (R θ) ≠ 0)
    (hsign : ∀ θ ∈ Icc a b, deriv (fun s => G s (R θ)) θ / deriv (G θ) (R θ) < 0) :
    StrictMonoOn R (Icc a b) := by
  have hder := hasDerivWithinAt_root hJ hU hsub hG hroot huniq hnz
  have hRc : ContinuousOn R (Icc a b) := fun θ hθ => (hder θ hθ).continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) hRc fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_root_of_mem_Ioo hJ hU hsub hG hroot huniq hnz hx).deriv]
  linarith [hsign x (Ioo_subset_Icc_self hx)]

/-- **Monotonicity (strictly decreasing).** If `∂_θG / ∂ᵣG > 0` along the root, `R` is strictly
decreasing on `[a, b]`. -/
theorem strictAntiOn_root (hJ : IsOpen J) (hU : IsOpen U)
    (hsub : Icc a b ×ˢ J ⊆ U) (hG : ContDiffOn ℝ 1 (Function.uncurry G) U) {R : ℝ → ℝ}
    (hroot : ∀ θ ∈ Icc a b, R θ ∈ J ∧ G θ (R θ) = 0)
    (huniq : ∀ θ ∈ Icc a b, ∀ r ∈ J, G θ r = 0 → r = R θ)
    (hnz : ∀ θ ∈ Icc a b, deriv (G θ) (R θ) ≠ 0)
    (hsign : ∀ θ ∈ Icc a b, 0 < deriv (fun s => G s (R θ)) θ / deriv (G θ) (R θ)) :
    StrictAntiOn R (Icc a b) := by
  have hder := hasDerivWithinAt_root hJ hU hsub hG hroot huniq hnz
  have hRc : ContinuousOn R (Icc a b) := fun θ hθ => (hder θ hθ).continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) hRc fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_root_of_mem_Ioo hJ hU hsub hG hroot huniq hnz hx).deriv]
  linarith [hsign x (Ioo_subset_Icc_self hx)]

/-- **Monotonicity (weak, increasing).** -/
theorem monotoneOn_root (hJ : IsOpen J) (hU : IsOpen U)
    (hsub : Icc a b ×ˢ J ⊆ U) (hG : ContDiffOn ℝ 1 (Function.uncurry G) U) {R : ℝ → ℝ}
    (hroot : ∀ θ ∈ Icc a b, R θ ∈ J ∧ G θ (R θ) = 0)
    (huniq : ∀ θ ∈ Icc a b, ∀ r ∈ J, G θ r = 0 → r = R θ)
    (hnz : ∀ θ ∈ Icc a b, deriv (G θ) (R θ) ≠ 0)
    (hsign : ∀ θ ∈ Icc a b, deriv (fun s => G s (R θ)) θ / deriv (G θ) (R θ) ≤ 0) :
    MonotoneOn R (Icc a b) := by
  have hder := hasDerivWithinAt_root hJ hU hsub hG hroot huniq hnz
  have hRc : ContinuousOn R (Icc a b) := fun θ hθ => (hder θ hθ).continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hRc ?_ fun x hx => ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_root_of_mem_Ioo hJ hU hsub hG hroot huniq hnz hx).differentiableAt
      |>.differentiableWithinAt
  rw [interior_Icc] at hx
  rw [(hasDerivAt_root_of_mem_Ioo hJ hU hsub hG hroot huniq hnz hx).deriv]
  linarith [hsign x (Ioo_subset_Icc_self hx)]

/-- **Monotonicity (weak, decreasing).** -/
theorem antitoneOn_root (hJ : IsOpen J) (hU : IsOpen U)
    (hsub : Icc a b ×ˢ J ⊆ U) (hG : ContDiffOn ℝ 1 (Function.uncurry G) U) {R : ℝ → ℝ}
    (hroot : ∀ θ ∈ Icc a b, R θ ∈ J ∧ G θ (R θ) = 0)
    (huniq : ∀ θ ∈ Icc a b, ∀ r ∈ J, G θ r = 0 → r = R θ)
    (hnz : ∀ θ ∈ Icc a b, deriv (G θ) (R θ) ≠ 0)
    (hsign : ∀ θ ∈ Icc a b, 0 ≤ deriv (fun s => G s (R θ)) θ / deriv (G θ) (R θ)) :
    AntitoneOn R (Icc a b) := by
  have hder := hasDerivWithinAt_root hJ hU hsub hG hroot huniq hnz
  have hRc : ContinuousOn R (Icc a b) := fun θ hθ => (hder θ hθ).continuousWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hRc ?_ fun x hx => ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_root_of_mem_Ioo hJ hU hsub hG hroot huniq hnz hx).differentiableAt
      |>.differentiableWithinAt
  rw [interior_Icc] at hx
  rw [(hasDerivAt_root_of_mem_Ioo hJ hU hsub hG hroot huniq hnz hx).deriv]
  linarith [hsign x (Ioo_subset_Icc_self hx)]

end Root

section Existence

/-- **Existence and uniqueness of the root** from the intermediate value theorem: if
`g` is continuous and strictly decreasing on `J` and takes values of both signs on `J`, there is
exactly one root in `J`. -/
theorem existsUnique_root {g : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected) (hc : ContinuousOn g J)
    (hs : StrictAntiOn g J) (hpos : ∃ r ∈ J, 0 < g r) (hneg : ∃ r ∈ J, g r < 0) :
    ∃! r, r ∈ J ∧ g r = 0 := by
  obtain ⟨r₁, h1, hp⟩ := hpos
  obtain ⟨r₂, h2, hn⟩ := hneg
  have hlt : r₁ < r₂ := by
    by_contra h
    push Not at h
    have := hs.antitoneOn h2 h1 h
    linarith
  have hsubset : Icc r₁ r₂ ⊆ J := hJ.out h1 h2
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hlt.le (hc.mono hsubset) ⟨hn.le, hp.le⟩
  exact ⟨r, ⟨hsubset hr, hr0⟩, fun r' hr' =>
    hs.injOn hr'.1 (hsubset hr) (hr'.2.trans hr0.symm)⟩

end Existence

end AnalysisBase.FunctionalAnalysis

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Strict convexity and strict monotonicity of gradients

Equivalence between strict convexity of a Fréchet-differentiable real-valued function on a convex
set and strict monotonicity of its derivative or gradient:

1. **General normed spaces (`E →L[ℝ] ℝ`):**
   * `fderiv_strictMono_of_strictConvexOn`: if `f : E → ℝ` is strictly convex on `s` and has Fréchet
     derivatives `fp`, `fq` at distinct points `p, q ∈ s`, then `0 < (fp - fq) (p - q)`.
   * `strictConvexOn_of_fderiv_strictMono`: conversely, if `f` has Fréchet derivative `df x` at
     every `x ∈ s` on a convex set `s` and `0 < (df x - df y) (x - y)` for distinct `x, y ∈ s`, then
     `StrictConvexOn ℝ s f`.
2. **Real inner product spaces (`innerSL ℝ` / `inner ℝ`):**
   * `gradient_strictMono_inner_of_strictConvexOn` and
     `strictConvexOn_of_gradient_strictMono_inner`.
3. **Coordinate space `Fin d → ℝ` (`dotProduct`):**
   * `gradient_strictMono_dotProduct_of_strictConvexOn` and
     `strictConvexOn_of_gradient_strictMono_dotProduct`, stated with the coordinate functional
     `(∑ i, g i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)` used by the mean-field-game
     paper challenges.

All statements take an explicit derivative or gradient witness via `HasFDerivAt`, avoiding totalized
`fderiv` values outside differentiability domains.
-/

set_option autoImplicit false

open scoped BigOperators

namespace AnalysisBase.Convex

/-! ### 1. General real normed vector spaces -/

private theorem strictConvexOn_line_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f)
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ => f (q + t • (p - q))) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro t₁ ht₁ t₂ ht₂ ht₁₂ a b ha hb hab
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, q + t • (p - q) ∈ s := by
    intro t ht
    have hcomb : q + t • (p - q) = t • p + (1 - t) • q := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hcomb]
    exact hf.1 hp hq ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have hne : q + t₁ • (p - q) ≠ q + t₂ • (p - q) := by
    intro heq
    have hsub : (t₁ - t₂) • (p - q) = 0 := by
      calc
        (t₁ - t₂) • (p - q) = (q + t₁ • (p - q)) - (q + t₂ • (p - q)) := by
          rw [sub_smul]
          abel
        _ = 0 := sub_eq_zero.mpr heq
    rcases smul_eq_zero.mp hsub with ht0 | hpq0
    · exact ht₁₂ (sub_eq_zero.mp ht0)
    · exact hpq (sub_eq_zero.mp hpq0)
  have hlin : q + (a • t₁ + b • t₂) • (p - q) =
      a • (q + t₁ • (p - q)) + b • (q + t₂ • (p - q)) := by
    calc
      q + (a • t₁ + b • t₂) • (p - q)
        = (a + b) • q + (a * t₁ + b * t₂) • (p - q) := by
            rw [hab, one_smul, smul_eq_mul, smul_eq_mul]
      _ = (a • q + b • q) + (a • (t₁ • (p - q)) + b • (t₂ • (p - q))) := by
            rw [add_smul, add_smul, mul_smul, mul_smul]
      _ = a • (q + t₁ • (p - q)) + b • (q + t₂ • (p - q)) := by
            rw [smul_add, smul_add]
            abel
  dsimp only
  rw [hlin]
  exact hf.2 (hmem t₁ ht₁) (hmem t₂ ht₂) hne ha hb hab

/-- If `f : E → ℝ` is strictly convex on `s` and has Fréchet derivatives `fp` at `p ∈ s` and `fq`
at `q ∈ s` with `p ≠ q`, then `0 < (fp - fq) (p - q)`. -/
theorem fderiv_strictMono_of_strictConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f)
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    {fp fq : E →L[ℝ] ℝ} (hfp : HasFDerivAt f fp p) (hfq : HasFDerivAt f fq q) :
    0 < (fp - fq) (p - q) := by
  let γ : ℝ → E := fun t => q + t • (p - q)
  let g : ℝ → ℝ := fun t => f (γ t)
  have hg_conv : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) g :=
    strictConvexOn_line_segment hf hp hq hpq
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (p - q) t := fun t => by
    simpa [γ] using ((hasDerivAt_id t).smul_const (p - q)).const_add q
  have hγ0 : γ 0 = q := by simp [γ]
  have hγ1 : γ 1 = p := by simp [γ]
  have hg0 : HasDerivAt g (fq (p - q)) 0 := by
    change HasDerivAt (f ∘ γ) (fq (p - q)) 0
    exact HasFDerivAt.comp_hasDerivAt 0 (hγ0 ▸ hfq) (hγ_deriv 0)
  have hg1 : HasDerivAt g (fp (p - q)) 1 := by
    change HasDerivAt (f ∘ γ) (fp (p - q)) 1
    exact HasFDerivAt.comp_hasDerivAt 1 (hγ1 ▸ hfp) (hγ_deriv 1)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlt_left : fq (p - q) < slope g 0 1 :=
    hg_conv.lt_slope_of_hasDerivAt h0_mem h1_mem zero_lt_one hg0
  have hlt_right : slope g 0 1 < fp (p - q) :=
    hg_conv.slope_lt_of_hasDerivAt h0_mem h1_mem zero_lt_one hg1
  have hlt : fq (p - q) < fp (p - q) := hlt_left.trans hlt_right
  simp only [sub_apply]
  linarith

/-- If `f : E → ℝ` has Fréchet derivative `df x` at every point `x` of a convex set `s` and `df`
is strictly monotone on `s`, then `f` is strictly convex on `s`. -/
theorem strictConvexOn_of_fderiv_strictMono {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {df : E → E →L[ℝ] ℝ}
    (hf : ∀ x ∈ s, HasFDerivAt f (df x) x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < (df x - df y) (x - y)) :
    StrictConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let γ : ℝ → E := fun t => y + t • (x - y)
  let g : ℝ → ℝ := fun t => f (γ t)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ s := by
    intro t ht
    have hcomb : γ t = t • x + (1 - t) • y := by
      dsimp [γ]
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hcomb]
    exact hs hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (df (γ t) (x - y)) t := by
    intro t ht
    have hγ_t : HasDerivAt γ (x - y) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    change HasDerivAt (f ∘ γ) (df (γ t) (x - y)) t
    exact HasFDerivAt.comp_hasDerivAt t (hf (γ t) (hγ_mem t ht)) hγ_t
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg'_mono : StrictMonoOn (deriv g) (interior (Set.Icc (0 : ℝ) 1)) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    have ht₁' : t₁ ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht₁
    have ht₂' : t₂ ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht₂
    rw [(hg_deriv t₁ ht₁').deriv, (hg_deriv t₂ ht₂').deriv]
    have hdiff_γ : γ t₂ - γ t₁ = (t₂ - t₁) • (x - y) := by
      dsimp [γ]
      rw [sub_smul]
      abel
    have hne_γ : γ t₂ ≠ γ t₁ := by
      intro heq
      have h0 : (t₂ - t₁) • (x - y) = 0 := by rw [← hdiff_γ, sub_eq_zero.mpr heq]
      rcases smul_eq_zero.mp h0 with ht0 | hxy0
      · linarith
      · exact hxy (sub_eq_zero.mp hxy0)
    have hpos := hmono (γ t₂) (hγ_mem t₂ ht₂') (γ t₁) (hγ_mem t₁ ht₁') hne_γ
    rw [hdiff_γ, map_smul, sub_apply, smul_eq_mul] at hpos
    have ht_pos : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
    nlinarith
  have hg_strict : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) g :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) hg_cont hg'_mono
  have h10 : (1 : ℝ) ≠ 0 := one_ne_zero
  have h_ineq := hg_strict.2 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h10 ha hb hab
  have hγ_ab : g (a • (1 : ℝ) + b • (0 : ℝ)) = f (a • x + b • y) := by
    dsimp [g, γ]
    have hb_eq : b = 1 - a := by linarith
    congr 1
    rw [hb_eq]
    simp only [mul_one, mul_zero, add_zero, smul_sub, sub_smul, one_smul]
    abel
  have hγ1 : g 1 = f x := by simp [g, γ]
  have hγ0 : g 0 = f y := by simp [g, γ]
  rw [hγ_ab, hγ1, hγ0] at h_ineq
  exact h_ineq

/-! ### 2. Real inner product spaces -/

/-- On a real inner product space, the gradient of a strictly convex function is strictly monotone:
for distinct `p, q ∈ s`, `0 < inner ℝ (gp - gq) (p - q)`. -/
theorem gradient_strictMono_inner_of_strictConvexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f)
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    {gp gq : E} (hgp : HasFDerivAt f (innerSL ℝ gp) p)
    (hgq : HasFDerivAt f (innerSL ℝ gq) q) :
    0 < inner ℝ (gp - gq) (p - q) := by
  have h := fderiv_strictMono_of_strictConvexOn hf hp hq hpq hgp hgq
  simpa only [sub_apply, innerSL_apply_apply, inner_sub_left] using h

/-- Conversely, on a real inner product space, a function whose gradient is strictly monotone on a
convex set `s` is strictly convex on `s`. -/
theorem strictConvexOn_of_gradient_strictMono_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {g : E → E}
    (hf : ∀ x ∈ s, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < inner ℝ (g x - g y) (x - y)) :
    StrictConvexOn ℝ s f := by
  refine strictConvexOn_of_fderiv_strictMono hs hf fun x hx y hy hxy => ?_
  simpa only [sub_apply, innerSL_apply_apply, inner_sub_left] using
    hmono x hx y hy hxy

/-! ### 3. Coordinate space `Fin d → ℝ` -/

/-- On coordinate space `Fin d → ℝ`, the gradient of a strictly convex function (expressed via the
coordinate functional `(∑ i, g i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)`) is strictly
monotone with respect to `dotProduct`: for distinct `p, q ∈ s`,
`0 < dotProduct (gp - gq) (p - q)`. -/
theorem gradient_strictMono_dotProduct_of_strictConvexOn {d : ℕ}
    {s : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} (hf : StrictConvexOn ℝ s f)
    {p q : Fin d → ℝ} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    {gp gq : Fin d → ℝ}
    (hgp : HasFDerivAt f (∑ i : Fin d, gp i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) p)
    (hgq : HasFDerivAt f (∑ i : Fin d, gq i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) q) :
    0 < dotProduct (gp - gq) (p - q) := by
  have h := fderiv_strictMono_of_strictConvexOn hf hp hq hpq hgp hgq
  have heval : ((∑ i : Fin d, gp i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) -
      (∑ i : Fin d, gq i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) (p - q) =
      dotProduct (gp - gq) (p - q) := by
    simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
  rwa [heval] at h

/-- Conversely, on `Fin d → ℝ`, if `f` has gradient `g x` (via
`(∑ i, g x i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)`) on a convex set `s` and
`0 < dotProduct (g x - g y) (x - y)` for distinct `x, y ∈ s`, then `f` is strictly convex on `s`. -/
theorem strictConvexOn_of_gradient_strictMono_dotProduct {d : ℕ}
    {s : Set (Fin d → ℝ)} (hs : Convex ℝ s) {f : (Fin d → ℝ) → ℝ}
    {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf : ∀ x ∈ s,
      HasFDerivAt f (∑ i : Fin d, g x i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < dotProduct (g x - g y) (x - y)) :
    StrictConvexOn ℝ s f := by
  refine strictConvexOn_of_fderiv_strictMono hs hf fun x hx y hy hxy => ?_
  have heval : ((∑ i : Fin d, g x i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) -
      (∑ i : Fin d, g y i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) (x - y) =
      dotProduct (g x - g y) (x - y) := by
    simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [heval]
  exact hmono x hx y hy hxy

end AnalysisBase.Convex

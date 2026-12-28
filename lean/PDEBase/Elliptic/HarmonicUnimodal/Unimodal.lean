/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Elliptic.Unimodal

/-!
# Unimodal functions on circles and Jordan curves

A real function `g` is *unimodal* on a set `S` homeomorphic to a circle if it is nonconstant on
`S` and, along some parametrization `γ : Circle ≃ₜ S` and some `θ₀ ∈ (0, 2π)`,
`t ↦ g (γ (exp (i t)))` is monotone on `[0, θ₀]` and antitone on `[θ₀, 2π]`.

## Main declarations

* `PDEBase.Elliptic.IsUnimodalOn`: the definition, in `PDEBase.Spec.Elliptic.Unimodal`.
* `PDEBase.Elliptic.IsUnimodalOn.comp_homeomorph`: invariance under homeomorphisms.
* `PDEBase.Elliptic.isUnimodalOn_sphere_coord0`: `x ↦ x₁` is unimodal on the unit circle.
* `PDEBase.Elliptic.IsUnimodalOn.isPreconnected_superlevel`, `...isPreconnected_sublevel`:
  strict super- and sublevel sets are preconnected.
-/

noncomputable section

namespace PDEBase.Elliptic

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval Real

/-- `IsUnimodalOn` transfers along a homeomorphism of domain sets. -/
theorem IsUnimodalOn.comp_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} {g : Y → ℝ} {f : X → ℝ}
    (e : S ≃ₜ T) (hfg : ∀ x : S, f x = g (e x)) (hg : IsUnimodalOn g T) :
    IsUnimodalOn f S := by
  rcases hg with ⟨⟨p, hp, q, hq, hpq⟩, ⟨γ, θ₀, h0, h2π, hmono, hanti⟩⟩
  refine ⟨⟨(e.symm ⟨p, hp⟩ : X), (e.symm ⟨p, hp⟩).2,
      (e.symm ⟨q, hq⟩ : X), (e.symm ⟨q, hq⟩).2, ?_⟩,
    γ.trans e.symm, θ₀, h0, h2π, ?_, ?_⟩
  · simpa [hfg] using hpq
  · intro a ha b hb hab
    have h1 := hmono ha hb hab
    simpa [hfg] using h1
  · intro a ha b hb hab
    have h1 := hanti ha hb hab
    simpa [hfg] using h1

/-- The unit circle `Circle` is homeomorphic to `sphere (0 : ℂ) 1` by the identity on underlying
complex numbers. -/
def circleHomeomorphSphere : Circle ≃ₜ sphere (0 : ℂ) 1 :=
  Homeomorph.refl _

/-- The coordinate `x ↦ x 0` is unimodal on the unit circle of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnimodalOn_sphere_coord0 :
    IsUnimodalOn (fun x : EuclideanSpace ℝ (Fin 2) => x 0)
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let r : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hr0 (z : ℂ) : (r.symm z) 0 = z.re := by
    simp [r]
  let φ : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := (Homeomorph.neg ℂ).trans r.symm.toHomeomorph
  have hφ : ∀ z : ℂ, z ∈ sphere (0 : ℂ) 1 ↔ φ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z => by simp [φ]
  let γ : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    circleHomeomorphSphere.trans (φ.subtype hφ)
  have hval (t : ℝ) : (γ (Circle.exp t) : EuclideanSpace ℝ (Fin 2)) 0 = -Real.cos t := by
    rw [(show (γ (Circle.exp t) : EuclideanSpace ℝ (Fin 2)) = r.symm (-(Circle.exp t : ℂ)) by
      rfl)]
    rw [hr0, Complex.neg_re, Circle.coe_exp, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  refine ⟨⟨γ 1, (γ 1).2, γ (-1), (γ (-1)).2, ?_⟩,
    γ, Real.pi, Real.pi_pos, by linarith [Real.pi_pos], ?_, ?_⟩
  · have h1 : (γ 1 : EuclideanSpace ℝ (Fin 2)) 0 = -1 := by
      rw [← Circle.exp_zero, hval, Real.cos_zero]
    have h2 : (γ (-1) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
      have hm1 : (-1 : Circle) = Circle.exp Real.pi := Circle.ext (by simp)
      rw [hm1, hval, Real.cos_pi]; norm_num
    linarith
  · intro a ha b hb hab
    dsimp only
    rw [hval, hval, neg_le_neg_iff]
    exact Real.strictAntiOn_cos.antitoneOn ha hb hab
  · intro a ha b hb hab
    dsimp only
    rw [hval, hval, neg_le_neg_iff]
    have ha' : 2 * Real.pi - a ∈ Icc 0 Real.pi := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb' : 2 * Real.pi - b ∈ Icc 0 Real.pi := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    have hca : Real.cos a = Real.cos (2 * Real.pi - a) := by
      rw [Real.cos_two_pi_sub]
    have hcb : Real.cos b = Real.cos (2 * Real.pi - b) := by
      rw [Real.cos_two_pi_sub]
    rw [hca, hcb]
    exact Real.strictAntiOn_cos.antitoneOn hb' ha' (by linarith)

lemma exists_mem_Ico_circle_exp_eq (a : ℝ) (z : Circle) :
    ∃ t ∈ Ico a (a + 2 * Real.pi), Circle.exp t = z := by
  let s : ℝ := Complex.arg (z : ℂ)
  let k : ℤ := Int.floor ((s - a) / (2 * Real.pi))
  refine ⟨s - k * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · have hle := Int.floor_le ((s - a) / (2 * Real.pi))
    have hk : (k : ℝ) * (2 * Real.pi) ≤ s - a := (le_div_iff₀ Real.two_pi_pos).1 hle
    linarith
  · have hlt := Int.lt_floor_add_one ((s - a) / (2 * Real.pi))
    have hk : s - a < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).1 hlt
    linarith
  · rw [Circle.exp_sub, Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow, div_one,
      Circle.exp_arg]

lemma isPreconnected_of_ordConnected_real {s : Set ℝ} (hs : s.OrdConnected) :
    IsPreconnected s := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
  simp only [smul_eq_mul]
  have hx' : x = a * x + b * x := by rw [← add_mul, hab, one_mul]
  have hy' : y = a * y + b * y := by rw [← add_mul, hab, one_mul]
  rcases le_total x y with hxy | hyx
  · exact hs.out hx hy ⟨by nlinarith [mul_le_mul_of_nonneg_left hxy hb],
      by nlinarith [mul_le_mul_of_nonneg_left hxy ha]⟩
  · exact hs.out hy hx ⟨by nlinarith [mul_le_mul_of_nonneg_left hyx ha],
      by nlinarith [mul_le_mul_of_nonneg_left hyx hb]⟩

/-- Strict superlevel sets `{x ∈ S | c < g x}` of a unimodal function on `S` are
preconnected. -/
theorem IsUnimodalOn.isPreconnected_superlevel {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} {S : Set X} (hg : IsUnimodalOn g S) (c : ℝ) :
    IsPreconnected {x ∈ S | c < g x} := by
  rcases hg with ⟨-, ⟨γ, θ₀, h0, h2π, hmono, hanti⟩⟩
  let h : ℝ → ℝ := fun t => g (γ (Circle.exp t))
  let T : Set ℝ := {t ∈ Icc 0 (2 * Real.pi) | c < h t}
  have hT_ord : T.OrdConnected := by
    refine ⟨fun t₁ ht₁ t₂ ht₂ t ht => ?_⟩
    have ht_icc : t ∈ Icc 0 (2 * Real.pi) :=
      ⟨le_trans ht₁.1.1 ht.1, le_trans ht.2 ht₂.1.2⟩
    refine ⟨ht_icc, ?_⟩
    rcases le_or_gt t θ₀ with htθ | hθt
    · have ht₁θ : t₁ ∈ Icc 0 θ₀ := ⟨ht₁.1.1, le_trans ht.1 htθ⟩
      have htθ₀ : t ∈ Icc 0 θ₀ := ⟨ht_icc.1, htθ⟩
      exact lt_of_lt_of_le ht₁.2 (hmono ht₁θ htθ₀ ht.1)
    · have htθ₀ : t ∈ Icc θ₀ (2 * Real.pi) := ⟨hθt.le, ht_icc.2⟩
      have ht₂θ : t₂ ∈ Icc θ₀ (2 * Real.pi) := ⟨le_trans hθt.le ht.2, ht₂.1.2⟩
      exact lt_of_lt_of_le ht₂.2 (hanti htθ₀ ht₂θ ht.2)
  have hT_pre : IsPreconnected T := isPreconnected_of_ordConnected_real hT_ord
  have himg : (fun t : ℝ => ((γ (Circle.exp t) : S) : X)) '' T = {x ∈ S | c < g x} := by
    ext x
    constructor
    · rintro ⟨t, ⟨_, hct⟩, rfl⟩
      exact ⟨(γ (Circle.exp t)).2, hct⟩
    · rintro ⟨hxS, hcx⟩
      obtain ⟨t, ht, hteq⟩ := exists_mem_Ico_circle_exp_eq 0 (γ.symm ⟨x, hxS⟩)
      refine ⟨t, ⟨Ico_subset_Icc_self (by simpa using ht), ?_⟩, ?_⟩
      · simpa [h, hteq] using hcx
      · simp [hteq]
  rw [← himg]
  refine hT_pre.image _ (Continuous.continuousOn ?_)
  exact continuous_subtype_val.comp (γ.continuous.comp Circle.exp.continuous)

/-- Strict sublevel sets `{x ∈ S | g x < c}` of a unimodal function on `S` are preconnected. -/
theorem IsUnimodalOn.isPreconnected_sublevel {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} {S : Set X} (hg : IsUnimodalOn g S) (c : ℝ) :
    IsPreconnected {x ∈ S | g x < c} := by
  rcases hg with ⟨-, ⟨γ, θ₀, h0, h2π, hmono, hanti⟩⟩
  let h : ℝ → ℝ := fun t => g (γ (Circle.exp t))
  have hper : Function.Periodic h (2 * Real.pi) := fun t => by
    simp only [h, Circle.exp_add_two_pi]
  have hmono_shift : MonotoneOn h (Icc (2 * Real.pi) (2 * Real.pi + θ₀)) := by
    intro a ha b hb hab
    have ha' : a - 2 * Real.pi ∈ Icc 0 θ₀ := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hb' : b - 2 * Real.pi ∈ Icc 0 θ₀ := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have heq1 : h a = h (a - 2 * Real.pi) := (hper.sub_eq a).symm
    have heq2 : h b = h (b - 2 * Real.pi) := (hper.sub_eq b).symm
    rw [heq1, heq2]
    exact hmono ha' hb' (by linarith)
  let T : Set ℝ := {t ∈ Icc θ₀ (θ₀ + 2 * Real.pi) | h t < c}
  have hT_ord : T.OrdConnected := by
    refine ⟨fun t₁ ht₁ t₂ ht₂ t ht => ?_⟩
    have ht_icc : t ∈ Icc θ₀ (θ₀ + 2 * Real.pi) :=
      ⟨le_trans ht₁.1.1 ht.1, le_trans ht.2 ht₂.1.2⟩
    refine ⟨ht_icc, ?_⟩
    rcases le_or_gt t (2 * Real.pi) with ht2π | h2πt
    · have ht₁_sub : t₁ ∈ Icc θ₀ (2 * Real.pi) := ⟨ht₁.1.1, le_trans ht.1 ht2π⟩
      have ht_sub : t ∈ Icc θ₀ (2 * Real.pi) := ⟨ht_icc.1, ht2π⟩
      exact lt_of_le_of_lt (hanti ht₁_sub ht_sub ht.1) ht₁.2
    · have ht_sub : t ∈ Icc (2 * Real.pi) (2 * Real.pi + θ₀) :=
        ⟨h2πt.le, by linarith [ht_icc.2]⟩
      have ht₂_sub : t₂ ∈ Icc (2 * Real.pi) (2 * Real.pi + θ₀) :=
        ⟨le_trans h2πt.le ht.2, by linarith [ht₂.1.2]⟩
      exact lt_of_le_of_lt (hmono_shift ht_sub ht₂_sub ht.2) ht₂.2
  have hT_pre : IsPreconnected T := isPreconnected_of_ordConnected_real hT_ord
  have himg : (fun t : ℝ => ((γ (Circle.exp t) : S) : X)) '' T = {x ∈ S | g x < c} := by
    ext x
    constructor
    · rintro ⟨t, ⟨_, hct⟩, rfl⟩
      exact ⟨(γ (Circle.exp t)).2, hct⟩
    · rintro ⟨hxS, hcx⟩
      obtain ⟨t, ht, hteq⟩ := exists_mem_Ico_circle_exp_eq θ₀ (γ.symm ⟨x, hxS⟩)
      refine ⟨t, ⟨Ico_subset_Icc_self ht, ?_⟩, ?_⟩
      · simpa [h, hteq] using hcx
      · simp [hteq]
  rw [← himg]
  refine hT_pre.image _ (Continuous.continuousOn ?_)
  exact continuous_subtype_val.comp (γ.continuous.comp Circle.exp.continuous)

lemma isUnimodalOn_neg_sphere {u : ℂ → ℝ} (hu : IsUnimodalOn u (sphere (0 : ℂ) 1)) :
    IsUnimodalOn (-u) (sphere (0 : ℂ) 1) := by
  rcases hu with ⟨⟨p, hp, q, hq, hpq⟩, ⟨γ, θ₀, h0, h2π, hmono, hanti⟩⟩
  let h : ℝ → ℝ := fun t => u (γ (Circle.exp t))
  have hper : Function.Periodic h (2 * Real.pi) := fun t => by
    simp only [h, Circle.exp_add_two_pi]
  let rotC : Circle ≃ₜ Circle := Homeomorph.mulLeft (Circle.exp θ₀)
  let γ' : Circle ≃ₜ sphere (0 : ℂ) 1 := rotC.trans γ
  let θ₀' : ℝ := 2 * Real.pi - θ₀
  refine ⟨⟨p, hp, q, hq, fun heq => hpq (by simpa using neg_inj.1 heq)⟩,
    γ', θ₀', by linarith, by linarith, ?_, ?_⟩
  · intro a ha b hb hab
    have hval_a : (-u) (γ' (Circle.exp a)) = -h (θ₀ + a) := by
      simp [γ', rotC, h, Circle.exp_add]
    have hval_b : (-u) (γ' (Circle.exp b)) = -h (θ₀ + b) := by
      simp [γ', rotC, h, Circle.exp_add]
    dsimp only
    rw [hval_a, hval_b, neg_le_neg_iff]
    exact hanti ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
  · intro a ha b hb hab
    have hval_a : (-u) (γ' (Circle.exp a)) = -h (θ₀ + a - 2 * Real.pi) := by
      have ha_per : h (θ₀ + a) = h (θ₀ + a - 2 * Real.pi) := (hper.sub_eq _).symm
      rw [← ha_per]
      simp [γ', rotC, h, Circle.exp_add]
    have hval_b : (-u) (γ' (Circle.exp b)) = -h (θ₀ + b - 2 * Real.pi) := by
      have hb_per : h (θ₀ + b) = h (θ₀ + b - 2 * Real.pi) := (hper.sub_eq _).symm
      rw [← hb_per]
      simp [γ', rotC, h, Circle.exp_add]
    dsimp only
    rw [hval_a, hval_b, neg_le_neg_iff]
    exact hmono ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)

end PDEBase.Elliptic

end

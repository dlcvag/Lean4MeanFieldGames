/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityWeak

/-!
# Identification of the pieces of `dualityA` (paper 1255–1265)

Record: `docs/proposals/GR-DUALITY-2.md`. Lemmas that turn the output of the
Fenchel–Rockafellar step (`dual_maximizer_affine`, on the compact model) into statements about the
paper's objects on the open cylinder:

* `mem_topVanish_iff`: `v - x₀` vanishes at `T` iff `v(T,·) = u_T`;
* `primalValue_eq`: the paper's `inf_{v ∈ 𝓘} 𝓘(v)` is the infimum of `𝓕 + 𝒢∘𝐃` of the abstract
  step;
* `erealIntegral_map_val`: the extended integral over `muK` is the extended integral over
  `cylMeasure`;
* `conjugate_jG_eq_action`: the pointwise conjugate of the integrand of `𝒢` is the action density
  `F(m) + m L(w/m)` of `def:M`, with `m = -ρ₀`, `w = -(ρ₁,…,ρ_N)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

theorem mem_topVanish_iff (hT : 0 ≤ T) {x₀ : C1Cyl a b T}
    (hx0v : ∀ z ∈ closedCylinder a b T, x₀.val z = uT z.2) (v : C1Cyl a b T) :
    v - x₀ ∈ topVanish a b T ↔ v ∈ termSet a b T uT := by
  have key : ∀ z : CylK a b T, (v - x₀).1.1 z = v.val z.1 - x₀.val z.1 := fun z => by
    rw [C1Cyl.val_of_mem v z.2, C1Cyl.val_of_mem x₀ z.2]; rfl
  constructor
  · intro h x hx
    have hz : ((T, x) : SpaceTime N) ∈ closedCylinder a b T := ⟨⟨hT, le_rfl⟩, hx⟩
    have := h ⟨(T, x), hz⟩ rfl
    rw [key] at this
    have h2 := hx0v (T, x) hz
    simp only at this h2
    linarith
  · intro hv z hzT
    have hxB : z.1.2 ∈ boxClosed a b := (show z.1 ∈ closedCylinder a b T from z.2).2
    have h1 : v.val z.1 = uT z.1.2 := by
      have h3 : v.val z.1 = v.val (T, z.1.2) := congrArg v.val (Prod.ext hzT rfl)
      rw [h3]; exact hv z.1.2 hxB
    rw [key, h1, hx0v z.1 z.2, sub_self]

open scoped Classical in
theorem primalValue_eq (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) {x₀ : C1Cyl a b T}
    (hx0v : ∀ z ∈ closedCylinder a b T, x₀.val z = uT z.2)
    (Λ : StrongDual ℝ (C1Cyl a b T)) (hΛ : ∀ v, Λ v = lamFun a b T m0 j v) :
    primalValue a b T f H m0 j uT =
      ⨅ v, (if v - x₀ ∈ topVanish a b T then (((-Λ) v : ℝ) : EReal) else ⊤) +
        ((GG (a := a) (b := b) (T := T) f H (Aop a b T v) : ℝ) : EReal) := by
  classical
  unfold primalValue
  refine iInf_congr fun v => ?_
  by_cases hv : v ∈ termSet a b T uT
  · have hv' : v - x₀ ∈ topVanish a b T := (mem_topVanish_iff hp.time_pos.le hx0v v).mpr hv
    simp only [hv, hv', ite_true]
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff, primalI_eq hp v]
    simp only [neg_apply, hΛ]
    ring
  · have hv' : ¬ v - x₀ ∈ topVanish a b T := fun h =>
      hv ((mem_topVanish_iff hp.time_pos.le hx0v v).mp h)
    simp only [hv, hv', ite_false]
    simp

theorem erealIntegral_map_val (a b : Point N) (T : ℝ) (g : SpaceTime N → EReal) :
    erealIntegral (muK a b T) (fun x => g x.1) = erealIntegral (cylMeasure a b T) g := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_closedCylinder a b T)
  rw [← map_val_muK a b T]
  unfold erealIntegral
  rw [hemb.lintegral_map, hemb.lintegral_map]

theorem conjugate_HE_toDual (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (u : EuclideanSpace ℝ (Fin N)) :
    conjugate (fun y => ((HE H x y : ℝ) : EReal))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) u) =
      ((Hstar H x (WithLp.ofLp u) : ℝ) : EReal) := by
  have h : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) u =
      innerSL ℝ (toE (WithLp.ofLp u)) := by
    ext y
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, toE]
  rw [h]
  exact conjugate_eq_Hstar' hp hx _

/-- **The pointwise conjugate of the integrand of `𝒢` is the action density of `def:M`**
(paper 1255–1261): with `m = -ρ₀` and `w = -(ρ₁,…,ρ_N)`,
`(jG x)^*(ρ) = F(t,x,m) + m L(x,w/m)` (the perspective, with the vacuum convention). -/
theorem conjugate_jG_eq_action (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : CylK a b T}
    (hx : x.1.2 ∈ boxOpen a b) (ρ : EuclideanSpace ℝ (Fin (N + 1))) :
    conjugate (fun z => ((jG (a := a) (b := b) (T := T) f H x z : ℝ) : EReal))
        (InnerProductSpace.toDual ℝ _ ρ) =
      (Fprim f x.1.1 x.1.2 (-(ρ 0)) : EReal) +
        perspective (LagE H x.1.2) (-(ρ 0), -(toE (tailE ρ))) := by
  rw [conjugate_jG_pointwise hp hx ρ]
  have hL : (fun v : EuclideanSpace ℝ (Fin N) => (conjugate (fun y => ((HE H x.1.2 y : ℝ) : EReal))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (-v))).toReal) = LagE H x.1.2 := by
    funext v
    rw [conjugate_HE_toDual hp hx, EReal.toReal_coe]
    simp [LagE]
  rw [hL]
  by_cases hm : 0 ≤ -(ρ 0)
  · simp [Fext, hm]
  · have hne : (-(ρ 0), -(toE (tailE ρ))) ≠ (0 : ℝ × EuclideanSpace ℝ (Fin N)) := by
      intro h
      have := congrArg Prod.fst h
      simp only [Prod.fst_zero] at this
      exact hm (by rw [this])
    have hp0 : perspective (LagE H x.1.2) (-(ρ 0), -(toE (tailE ρ))) = ⊤ :=
      perspective_of_not_pos _ (fun h => hm h.le) hne
    simp [Fext, hm, hp0]

end GomesRicciardiChallenge
end

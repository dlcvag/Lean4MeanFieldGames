/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.EkelandTemamBasics
import AnalysisBase.FunctionalAnalysis.ProjectionInequality
import AnalysisBase.FixedPoints.Schauder

/-!
# Finite-Dimensional Mixed Variational Inequalities

This file proves Lemmas II.3.1 and II.3.2 from I. Ekeland and R. Témam,
*Convex Analysis and Variational Problems* (SIAM, 1999), Chapter II, Section 3,
pp. 41–42:

* `AnalysisBase.Monotone.exists_mixed_vi_of_finiteDimensional_bounded` (Lemma II.3.1, p. 41):
  existence of a solution to `φ u ≤ φ v + ⟨A u - f, v - u⟩` in a finite-dimensional real
  normed space when `dom φ` is bounded, proved via Moreau's proximity mapping and
  Brouwer's fixed-point theorem (`AnalysisBase.FixedPoints.schauder_fixed_point`).
* `AnalysisBase.Monotone.exists_mixed_vi_of_finiteDimensional` (Lemma II.3.2, p. 42):
  existence in a finite-dimensional real normed space under the coercivity condition `(3.5)`,
  proved by truncating `φ` to closed balls of radius `r → ∞`.
-/

set_option autoImplicit false

namespace AnalysisBase.Monotone

open Set Filter Topology Metric
open scoped RealInnerProductSpace

/-! ### Auxiliary lemmas on `EReal`, Hilbert prox, and finite-dimensional continuity -/

private lemma ereal_coe_add_le_iff {a b : EReal} (ha_bot : a ≠ ⊥) (ha_top : a ≠ ⊤)
    (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤) (r : ℝ) :
    a ≤ b + (r : EReal) ↔ a.toReal ≤ b.toReal + r := by
  lift a to ℝ using ⟨ha_top, ha_bot⟩ with a' ha'
  lift b to ℝ using ⟨hb_top, hb_bot⟩ with b' hb'
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  simp

private lemma continuous_strongDual_of_weak_finiteDimensional
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : V → StrongDual ℝ V}
    (hA_cont : ∀ (W : Submodule ℝ V), FiniteDimensional ℝ W →
      ∀ v : V, Continuous (fun w : W => A w.1 v)) :
    Continuous A := by
  let b := Module.finBasis ℝ V
  have hcoord : ∀ i : Fin (Module.finrank ℝ V), Continuous (fun w : V => A w (b i)) := by
    intro i
    have htop := hA_cont ⊤ inferInstance (b i)
    have hsub : Continuous (fun w : V => (⟨w, Submodule.mem_top⟩ : (⊤ : Submodule ℝ V))) :=
      Continuous.subtype_mk continuous_id _
    exact htop.comp hsub
  let evLin : StrongDual ℝ V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    { toFun := fun g i => g (b i)
      map_add' := fun g₁ g₂ => by ext i; simp
      map_smul' := fun c g => by ext i; simp
      invFun := fun c => (b.constr ℝ c).toContinuousLinearMap
      left_inv := fun g => by
        ext v
        have hlin : (b.constr ℝ fun i => g (b i)) = g.toLinearMap :=
          b.ext fun i => by simp
        exact LinearMap.congr_fun hlin v
      right_inv := fun c => by
        ext i
        simp }
  let ev : StrongDual ℝ V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    evLin.toContinuousLinearEquiv
  have hcomp : Continuous (ev ∘ A) := continuous_pi hcoord
  simpa [Function.comp_def] using ev.symm.continuous.comp hcomp

private lemma hasDerivAt_half_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (z x v : H) :
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ‖(x + t • v) - z‖ ^ 2)
      ((InnerProductSpace.toDual ℝ H (x - z)) v) 0 := by
  have hexp : (fun t : ℝ => (1 / 2 : ℝ) * ‖(x + t • v) - z‖ ^ 2) =
      fun t : ℝ => (1 / 2 : ℝ) * ‖x - z‖ ^ 2 + t * ⟪x - z, v⟫ +
        (1 / 2 : ℝ) * t ^ 2 * ‖v‖ ^ 2 := by
    ext t
    rw [show x + t • v - z = (x - z) + t • v by abel,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right]
    ring
  rw [hexp]
  have h1 : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ) * ‖x - z‖ ^ 2) 0 0 := hasDerivAt_const 0 _
  have h2 : HasDerivAt (fun t : ℝ => t * ⟪x - z, v⟫) (1 * ⟪x - z, v⟫) 0 :=
    (hasDerivAt_id 0).mul_const _
  have h3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 * ‖v‖ ^ 2)
      (((1 / 2 : ℝ) * (2 * (0 : ℝ) ^ (2 - 1))) * ‖v‖ ^ 2) 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const _
  have hsum := (h1.add h2).add h3
  convert hsum using 1
  rw [InnerProductSpace.toDual_apply_apply]
  ring

private lemma exists_prox_of_bounded_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {ψ : H → EReal} (hψ_proper : Convex.IsProper ψ)
    (hψ_conv : ConvexOn ℝ {x | ψ x < ⊤} (fun x => (ψ x).toReal))
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_bdd : Bornology.IsBounded {x | ψ x < ⊤}) (z : H) :
    ∃ u : H, ψ u < ⊤ ∧ ∀ v : H, ψ u ≤ ψ v + (⟪u - z, v - u⟫ : EReal) := by
  let F₁ : H → ℝ := fun x => (1 / 2 : ℝ) * ‖x - z‖ ^ 2
  let Fh : H → EReal := fun x => (F₁ x : EReal) + ψ x
  have hF₁_conv : ConvexOn ℝ Set.univ F₁ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    dsimp [F₁]
    have hsub : (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [hsub]
    have hnorm : ‖a • (x - z) + b • (y - z)‖ ≤ a * ‖x - z‖ + b * ‖y - z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : (a * ‖x - z‖ + b * ‖y - z‖) ^ 2 ≤ a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 := by
      have : a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 - (a * ‖x - z‖ + b * ‖y - z‖) ^ 2 =
          a * b * (‖x - z‖ - ‖y - z‖) ^ 2 := by
        have ha1 : a = 1 - b := by linarith
        rw [ha1]
        ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x - z‖ - ‖y - z‖))]
    have hnorm_sq : ‖a • (x - z) + b • (y - z)‖ ^ 2 ≤
        (a * ‖x - z‖ + b * ‖y - z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith
  have hF₁_cont : Continuous F₁ := by
    dsimp [F₁]
    fun_prop
  have hFh_proper : Convex.IsProper Fh := by
    refine ⟨fun x => ?_, ?_⟩
    · exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hψ_proper.1 x⟩
    · obtain ⟨x₀, hx₀⟩ := hψ_proper.2
      exact ⟨x₀, EReal.add_ne_top (EReal.coe_ne_top _) hx₀⟩
  have hFh_dom : {x | Fh x < ⊤} = {x | ψ x < ⊤} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fh, lt_top_iff_ne_top, ne_eq, EReal.add_eq_top_iff,
      EReal.coe_ne_top, EReal.coe_ne_bot, false_and, false_or, not_false_eq_true, true_and]
  have hFh_conv : ConvexOn ℝ {x | Fh x < ⊤} (fun x => (Fh x).toReal) := by
    rw [hFh_dom]
    have heq : Set.EqOn (fun x => (Fh x).toReal) (fun x => F₁ x + (ψ x).toReal) {x | ψ x < ⊤} := by
      intro x hx
      dsimp [Fh]
      rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hx.ne (hψ_proper.1 x),
        EReal.toReal_coe]
    exact ((hF₁_conv.subset (subset_univ _) hψ_conv.1).add hψ_conv).congr heq.symm
  have hFh_lsc : LowerSemicontinuous Fh := by
    intro x b hb
    by_cases hψx : ψ x = ⊤
    · have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hb
      let M : ℝ := b.toReal - F₁ x + 2
      have hM_lt : (M : EReal) < ψ x := by rw [hψx]; exact EReal.coe_lt_top M
      have h1 : ∀ᶠ y in 𝓝 x, (M : EReal) < ψ y := hψ_lsc x M hM_lt
      have h2 : ∀ᶠ y in 𝓝 x, F₁ x - 1 < F₁ y :=
        hF₁_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [h1, h2] with y hy1 hy2
      have hle1 : ((F₁ x - 1 + M : ℝ) : EReal) ≤ Fh y := by
        rw [EReal.coe_add]
        exact add_le_add (EReal.coe_le_coe_iff.mpr hy2.le) hy1.le
      refine lt_of_lt_of_le ?_ hle1
      induction b using EReal.rec with
      | bot => exact EReal.bot_lt_coe _
      | top => exact absurd rfl hb_ne_top
      | coe r =>
        rw [EReal.coe_lt_coe_iff]
        dsimp [M]
        linarith
    · lift ψ x to ℝ using ⟨hψx, hψ_proper.1 x⟩ with c hc
      have hlt : b < ((F₁ x + c : ℝ) : EReal) := by
        simpa [Fh, ← hc, EReal.coe_add] using hb
      obtain ⟨r, hbr, hrlt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      rw [EReal.coe_lt_coe_iff] at hrlt
      set ε : ℝ := (F₁ x + c - r) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have h1 : ∀ᶠ y in 𝓝 x, ((c - ε : ℝ) : EReal) < ψ y := by
        refine hψ_lsc x ((c - ε : ℝ) : EReal) ?_
        change ((c - ε : ℝ) : EReal) < ψ x
        rw [← hc, EReal.coe_lt_coe_iff]
        linarith
      have h2 : ∀ᶠ y in 𝓝 x, F₁ x - ε < F₁ y :=
        hF₁_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [h1, h2] with y hy1 hy2
      refine lt_of_lt_of_le hbr ?_
      have hsum : (r : EReal) = ((F₁ x - ε : ℝ) : EReal) + ((c - ε : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        dsimp [ε]
        ring
      rw [hsum]
      exact add_le_add (EReal.coe_le_coe_iff.mpr hy2.le) hy1.le
  have hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ (Set.univ : Set H), R < ‖u‖ → (M : EReal) < Fh u := by
    obtain ⟨R, hR⟩ := hψ_bdd.subset_closedBall (0 : H)
    intro M
    refine ⟨max R 0, fun u _ hu => ?_⟩
    have hnot : u ∉ {x | ψ x < ⊤} := fun hmem => by
      have hle : ‖u‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hmem
      linarith [le_max_left R 0]
    have htop : ψ u = ⊤ := not_lt_top_iff.mp hnot
    dsimp [Fh]
    rw [htop, EReal.coe_add_top]
    exact EReal.coe_lt_top M
  have hH_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
    intro Φ
    let R := InnerProductSpace.toDual ℝ H
    let Rclm : H →L[ℝ] StrongDual ℝ H := R.toLinearIsometry.toContinuousLinearMap
    refine ⟨R.symm (Φ.comp Rclm), ?_⟩
    ext g
    change g (R.symm (Φ.comp Rclm)) = Φ g
    calc g (R.symm (Φ.comp Rclm))
        = (R (R.symm g)) (R.symm (Φ.comp Rclm)) := by rw [R.apply_symm_apply]
      _ = ⟪R.symm g, R.symm (Φ.comp Rclm)⟫ := InnerProductSpace.toDual_apply_apply
      _ = ⟪R.symm (Φ.comp Rclm), R.symm g⟫ := real_inner_comm _ _
      _ = (R (R.symm (Φ.comp Rclm))) (R.symm g) := InnerProductSpace.toDual_apply_apply.symm
      _ = Φ (R (R.symm g)) := by rw [R.apply_symm_apply]; rfl
      _ = Φ g := by rw [R.apply_symm_apply]
  obtain ⟨u, _, hu_min⟩ := Convex.exists_minimizer_of_reflexive hH_refl (C := Set.univ) Fh
    (fun _ h => absurd (mem_univ _) h) hFh_proper hFh_conv hFh_lsc (Or.inr hcoer)
  have hiff := Convex.isMinOn_add_iff_mixed_variational_inequality (C := Set.univ) convex_univ
    hF₁_conv (F₁' := fun x => InnerProductSpace.toDual ℝ H (x - z))
    (fun x _ v => hasDerivAt_half_norm_sub_sq z x v)
    (fun x _ => hψ_proper.1 x)
    (by simpa using hψ_conv)
    (by obtain ⟨x₀, hx₀⟩ := hψ_proper.2; exact ⟨x₀, mem_univ _, lt_top_iff_ne_top.mpr hx₀⟩)
    (mem_univ u)
  obtain ⟨hu_top, hu_vi⟩ := hiff.mp hu_min
  refine ⟨u, hu_top, fun v => ?_⟩
  have h := hu_vi v (mem_univ v)
  rwa [InnerProductSpace.toDual_apply_apply] at h

private lemma prox_nonexpansive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : H → EReal} (hbot : ∀ x, ψ x ≠ ⊥)
    {z₁ z₂ u₁ u₂ : H} (hu₁_top : ψ u₁ < ⊤) (hu₂_top : ψ u₂ < ⊤)
    (h₁ : ∀ v : H, ψ u₁ ≤ ψ v + (⟪u₁ - z₁, v - u₁⟫ : EReal))
    (h₂ : ∀ v : H, ψ u₂ ≤ ψ v + (⟪u₂ - z₂, v - u₂⟫ : EReal)) :
    ‖u₁ - u₂‖ ≤ ‖z₁ - z₂‖ := by
  have h12 := (ereal_coe_add_le_iff (hbot u₁) hu₁_top.ne (hbot u₂) hu₂_top.ne _).mp (h₁ u₂)
  have h21 := (ereal_coe_add_le_iff (hbot u₂) hu₂_top.ne (hbot u₁) hu₁_top.ne _).mp (h₂ u₁)
  have hsum : 0 ≤ ⟪u₁ - z₁, u₂ - u₁⟫ + ⟪u₂ - z₂, u₁ - u₂⟫ := by linarith
  refine AnalysisBase.FunctionalAnalysis.norm_sub_le_of_inner_sub_add_nonpos ?_
  rw [← neg_sub u₁ z₁, ← neg_sub u₂ z₂, inner_neg_left, inner_neg_left]
  linarith

/-! ### Lemma II.3.1: Finite-dimensional mixed VI with bounded effective domain -/

/-- **Ekeland–Témam, Lemma II.3.1 (p. 41).**
In a finite-dimensional real normed space `V`, if `φ : V → EReal` is proper, convex, and
lower semicontinuous with bounded effective domain `{v | φ v < ⊤}`, and `A : V → StrongDual ℝ V`
is weakly continuous on finite-dimensional subspaces, then for every `f ∈ StrongDual ℝ V` there
exists `u ∈ V` with `φ u < ⊤` satisfying `φ u ≤ φ v + ⟨A u - f, v - u⟩` for all `v ∈ V`.

Notes on differences from the book's wording:
1. Monotonicity `(3.4)` and coercivity `(3.5)` are not used in the book's proof of Lemma 3.1
   (pp. 41–42) and are therefore omitted from the hypotheses.
2. Since `dom φ` need not be closed for a general proper convex l.s.c. function, Brouwer's
   fixed-point theorem (`AnalysisBase.FixedPoints.schauder_fixed_point`) is applied on a
   closed ball containing `dom φ` rather than on `dom φ` itself. -/
theorem exists_mixed_vi_of_finiteDimensional_bounded
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {φ : V → EReal} (hφ_proper : Convex.IsProper φ)
    (hφ_conv : ConvexOn ℝ {v | φ v < ⊤} (fun v => (φ v).toReal))
    (hφ_lsc : LowerSemicontinuous φ)
    (hφ_bdd : Bornology.IsBounded {v | φ v < ⊤})
    {A : V → StrongDual ℝ V}
    (hA_cont : ∀ (W : Submodule ℝ V), FiniteDimensional ℝ W →
      ∀ v : V, Continuous (fun w : W => A w.1 v))
    (f : StrongDual ℝ V) :
    ∃ u : V, φ u < ⊤ ∧ ∀ v : V, φ u ≤ φ v + (((A u - f) (v - u) : ℝ) : EReal) := by
  let n : ℕ := Module.finrank ℝ V
  let H := EuclideanSpace ℝ (Fin n)
  let e : V ≃L[ℝ] H :=
    ((Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm
  let ψ : H → EReal := fun x => φ (e.symm x)
  have hψ_proper : Convex.IsProper ψ := by
    refine ⟨fun x => hφ_proper.1 (e.symm x), ?_⟩
    obtain ⟨x₀, hx₀⟩ := hφ_proper.2
    exact ⟨e x₀, by simpa [ψ] using hx₀⟩
  have hψ_dom : {x : H | ψ x < ⊤} = e '' {v : V | φ v < ⊤} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, ψ]
    exact ⟨fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩,
      fun ⟨v, hv, hvx⟩ => by rwa [← hvx, e.symm_apply_apply]⟩
  have hψ_conv : ConvexOn ℝ {x | ψ x < ⊤} (fun x => (ψ x).toReal) := by
    refine ⟨?_, fun x hx y hy a b ha hb hab => ?_⟩
    · rw [hψ_dom]
      exact hφ_conv.1.linear_image e.toLinearMap
    · dsimp [ψ]
      rw [map_add, map_smul, map_smul]
      exact hφ_conv.2 hx hy ha hb hab
  have hψ_lsc : LowerSemicontinuous ψ := hφ_lsc.comp e.symm.continuous
  have hψ_bdd : Bornology.IsBounded {x | ψ x < ⊤} := by
    rw [hψ_dom]
    exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hφ_bdd
  -- Define `prox : H → H` via `exists_prox_of_bounded_hilbert`.
  have hex_prox := fun z : H =>
    exists_prox_of_bounded_hilbert hψ_proper hψ_conv hψ_lsc hψ_bdd z
  choose prox hprox_dom hprox_vi using hex_prox
  have hprox_cont : Continuous prox := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun z₁ z₂ => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact prox_nonexpansive hψ_proper.1 (hprox_dom z₁) (hprox_dom z₂) (hprox_vi z₁) (hprox_vi z₂)
  -- Transport `A` and `f` to `H` via `e` and Riesz representation `R`.
  let R := InnerProductSpace.toDual ℝ H
  let AH : H → H := fun x =>
    R.symm ((A (e.symm x)).comp e.symm.toContinuousLinearMap)
  let fH : H := R.symm (f.comp e.symm.toContinuousLinearMap)
  have hA_norm_cont : Continuous A := continuous_strongDual_of_weak_finiteDimensional hA_cont
  have hAH_cont : Continuous AH := by
    have hcomp : Continuous (fun x : H => (A (e.symm x)).comp e.symm.toContinuousLinearMap) :=
      (ContinuousLinearMap.compL ℝ H V ℝ).flip e.symm.toContinuousLinearMap |>.continuous.comp
        (hA_norm_cont.comp e.symm.continuous)
    exact R.symm.continuous.comp hcomp
  let T : H → H := fun x => prox (x + fH - AH x)
  have hT_cont : Continuous T :=
    hprox_cont.comp ((continuous_id.add continuous_const).sub hAH_cont)
  -- Apply Brouwer / Schauder fixed-point theorem on a closed ball containing `dom ψ`.
  obtain ⟨R₀, hR₀⟩ := hψ_bdd.subset_closedBall (0 : H)
  let K : Set H := closedBall (0 : H) (max R₀ 0)
  have hK_ne : K.Nonempty := ⟨0, mem_closedBall_self (le_max_right R₀ 0)⟩
  have hK_compact : IsCompact K := isCompact_closedBall 0 (max R₀ 0)
  have hK_convex : Convex ℝ K := convex_closedBall 0 (max R₀ 0)
  have hT_maps : Set.MapsTo T K K := fun x _ =>
    closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ (hprox_dom (x + fH - AH x)))
  obtain ⟨x, _, hx_fix⟩ := FixedPoints.schauder_fixed_point hK_ne hK_compact hK_convex
    hT_cont.continuousOn hT_maps
  -- Transport the fixed point back to `V`.
  refine ⟨e.symm x, ?_, fun v => ?_⟩
  · have h := hprox_dom (x + fH - AH x)
    rwa [show prox (x + fH - AH x) = x from hx_fix] at h
  · have hvi := hprox_vi (x + fH - AH x) (e v)
    rw [show prox (x + fH - AH x) = x from hx_fix] at hvi
    have hinner : ⟪x - (x + fH - AH x), e v - x⟫ = (A (e.symm x) - f) (v - e.symm x) := by
      have h1 : x - (x + fH - AH x) = AH x - fH := by abel
      rw [h1, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := H),
        map_sub (InnerProductSpace.toDual ℝ H),
        show InnerProductSpace.toDual ℝ H (AH x) =
          (A (e.symm x)).comp e.symm.toContinuousLinearMap by
          dsimp [AH, R]; exact R.apply_symm_apply _,
        show InnerProductSpace.toDual ℝ H fH =
          f.comp e.symm.toContinuousLinearMap by
          dsimp [fH, R]; exact R.apply_symm_apply _]
      simp [map_sub]
    simpa [ψ, hinner] using hvi

/-! ### Lemma II.3.2: Finite-dimensional mixed VI under coercivity -/

/-- **Ekeland–Témam, Lemma II.3.2 (p. 42).**
In a finite-dimensional real normed space `V`, if `φ : V → EReal` is proper, convex, and
lower semicontinuous, and `A : V → StrongDual ℝ V` is weakly continuous on finite-dimensional
subspaces and satisfies the coercivity condition `(3.5)`, then for every `f ∈ StrongDual ℝ V`
there exists `u ∈ V` with `φ u < ⊤` satisfying `φ u ≤ φ v + ⟨A u - f, v - u⟩` for all `v ∈ V`. -/
theorem exists_mixed_vi_of_finiteDimensional
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {φ : V → EReal} (hφ_proper : Convex.IsProper φ)
    (hφ_conv : ConvexOn ℝ {v | φ v < ⊤} (fun v => (φ v).toReal))
    (hφ_lsc : LowerSemicontinuous φ)
    {A : V → StrongDual ℝ V}
    (hA_cont : ∀ (W : Submodule ℝ V), FiniteDimensional ℝ W →
      ∀ v : V, Continuous (fun w : W => A w.1 v))
    (hcoer : ∃ v₀ : V, φ v₀ < ⊤ ∧
      Tendsto (fun v : V => (A v (v - v₀) + (φ v).toReal) / ‖v‖)
        (Bornology.cobounded V ⊓ 𝓟 {v | φ v < ⊤}) atTop)
    (f : StrongDual ℝ V) :
    ∃ u : V, φ u < ⊤ ∧ ∀ v : V, φ u ≤ φ v + (((A u - f) (v - u) : ℝ) : EReal) := by
  obtain ⟨v₀, hv₀_dom, hcoer_lim⟩ := hcoer
  let r : ℕ → ℝ := fun k => ‖v₀‖ + (k : ℝ) + 1
  let φr : ℕ → V → EReal := fun k v => if ‖v‖ ≤ r k then φ v else ⊤
  have hsol : ∀ k : ℕ, ∃ u : V, ‖u‖ ≤ r k ∧ φ u < ⊤ ∧
      ∀ v : V, ‖v‖ ≤ r k → φ u ≤ φ v + (((A u - f) (v - u) : ℝ) : EReal) := by
    intro k
    have hproper_k : Convex.IsProper (φr k) := by
      refine ⟨fun v => ?_, ⟨v₀, ?_⟩⟩
      · dsimp [φr]
        split_ifs
        · exact hφ_proper.1 v
        · exact top_ne_bot
      · have hv₀_le : ‖v₀‖ ≤ r k := by dsimp [r]; linarith
        simp [φr, hv₀_le, hv₀_dom.ne]
    have hdom_k : {v : V | φr k v < ⊤} = {v : V | φ v < ⊤} ∩ closedBall (0 : V) (r k) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedBall_zero_iff, φr]
      by_cases hv : ‖v‖ ≤ r k
      · simp [hv]
      · simp [hv]
    have hconv_k : ConvexOn ℝ {v | φr k v < ⊤} (fun v => (φr k v).toReal) := by
      rw [hdom_k]
      have heq : Set.EqOn (fun v => (φr k v).toReal) (fun v => (φ v).toReal)
          ({v : V | φ v < ⊤} ∩ closedBall (0 : V) (r k)) := fun v hv => by
        have hle : ‖v‖ ≤ r k := by simpa [mem_closedBall_zero_iff] using hv.2
        simp [φr, hle]
      exact (hφ_conv.subset Set.inter_subset_left
        (hφ_conv.1.inter (convex_closedBall 0 (r k)))).congr heq.symm
    have hlsc_k : LowerSemicontinuous (φr k) := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro c
      induction c using EReal.rec with
      | top =>
        have hset : φr k ⁻¹' Iic ⊤ = Set.univ := by ext v; simp
        rw [hset]
        exact isClosed_univ
      | bot =>
        have hset : φr k ⁻¹' Iic ⊥ = ∅ := by
          ext v
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, le_bot_iff]
          exact hproper_k.1 v
        rw [hset]
        exact isClosed_empty
      | coe c' =>
        have hset : φr k ⁻¹' Iic (c' : EReal) =
            {v : V | φ v ≤ (c' : EReal)} ∩ closedBall (0 : V) (r k) := by
          ext v
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq,
            mem_closedBall_zero_iff, φr]
          by_cases hv : ‖v‖ ≤ r k
          · simp [hv]
          · simp [hv, EReal.coe_ne_top]
        rw [hset]
        exact (hφ_lsc.isClosed_preimage (c' : EReal)).inter isClosed_closedBall
    have hbdd_k : Bornology.IsBounded {v | φr k v < ⊤} := by
      rw [hdom_k]
      exact (isBounded_closedBall (x := (0 : V)) (r := r k)).subset Set.inter_subset_right
    obtain ⟨u, hu_dom, hu_vi⟩ :=
      exists_mixed_vi_of_finiteDimensional_bounded hproper_k hconv_k hlsc_k hbdd_k hA_cont f
    have hu_mem : u ∈ {v : V | φ v < ⊤} ∩ closedBall (0 : V) (r k) := by
      rwa [← hdom_k]
    have hu_le : ‖u‖ ≤ r k := by simpa [mem_closedBall_zero_iff] using hu_mem.2
    refine ⟨u, hu_le, hu_mem.1, fun v hv => ?_⟩
    have hvi := hu_vi v
    simpa [φr, hu_le, hv] using hvi
  choose u hu_norm hu_dom hu_vi using hsol
  -- Show `(u k)` is bounded using coercivity `(3.5)` at `v = v₀`.
  let M : ℝ := ‖f‖ + |(φ v₀).toReal| + ‖f‖ * ‖v₀‖ + 1
  have hcoer_ev := hcoer_lim.eventually (eventually_ge_atTop M)
  rw [Filter.eventually_inf_principal] at hcoer_ev
  obtain ⟨R, hR_ball⟩ := (Bornology.isBounded_compl_iff.mpr hcoer_ev).subset_closedBall (0 : V)
  have hR : ∀ x : V, R < ‖x‖ → φ x < ⊤ → M ≤ (A x (x - v₀) + (φ x).toReal) / ‖x‖ := by
    intro x hxR hxdom
    by_contra hnot
    have hmem : x ∈ ({x : V | φ x < ⊤ → M ≤ (A x (x - v₀) + (φ x).toReal) / ‖x‖})ᶜ :=
      fun h => hnot (h hxdom)
    have hle : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR_ball hmem
    linarith
  let C : ℝ := max (max R 1) 0
  have hu_bdd : ∀ k : ℕ, ‖u k‖ ≤ C := by
    intro k
    by_contra hgt
    have hgt' : C < ‖u k‖ := not_le.mp hgt
    have hgtR : R < ‖u k‖ := lt_of_le_of_lt ((le_max_left R 1).trans (le_max_left _ 0)) hgt'
    have hgt1 : 1 < ‖u k‖ := lt_of_le_of_lt ((le_max_right R 1).trans (le_max_left _ 0)) hgt'
    have hpos : 0 < ‖u k‖ := lt_trans zero_lt_one hgt1
    have hcoer_k : M ≤ (A (u k) (u k - v₀) + (φ (u k)).toReal) / ‖u k‖ :=
      hR (u k) hgtR (hu_dom k)
    have hvi0 := hu_vi k v₀ (by dsimp [r]; linarith)
    have hvi0' := (ereal_coe_add_le_iff (hφ_proper.1 (u k)) (hu_dom k).ne
      (hφ_proper.1 v₀) hv₀_dom.ne _).mp hvi0
    have hsub_eq : (A (u k) - f) (v₀ - u k) = -A (u k) (u k - v₀) + f (u k - v₀) := by
      have : v₀ - u k = -(u k - v₀) := by abel
      rw [this, sub_apply, map_neg, map_neg]
      ring
    rw [hsub_eq] at hvi0'
    have hf_le : f (u k - v₀) ≤ ‖f‖ * ‖u k‖ + ‖f‖ * ‖v₀‖ := by
      calc f (u k - v₀) ≤ ‖f (u k - v₀)‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖u k - v₀‖ := f.le_opNorm _
        _ ≤ ‖f‖ * (‖u k‖ + ‖v₀‖) := by gcongr; exact norm_sub_le _ _
        _ = ‖f‖ * ‖u k‖ + ‖f‖ * ‖v₀‖ := by ring
    have hnum : A (u k) (u k - v₀) + (φ (u k)).toReal ≤
        (φ v₀).toReal + ‖f‖ * ‖u k‖ + ‖f‖ * ‖v₀‖ := by linarith
    have hmul : M * ‖u k‖ ≤ A (u k) (u k - v₀) + (φ (u k)).toReal :=
      (le_div_iff₀ hpos).mp hcoer_k
    have hle_abs : (φ v₀).toReal ≤ |(φ v₀).toReal| := le_abs_self _
    have hnonneg1 : 0 ≤ |(φ v₀).toReal| + ‖f‖ * ‖v₀‖ := by positivity
    nlinarith
  -- Extract a convergent subsequence from the compact ball `closedBall 0 C`.
  have hcomp : IsCompact (closedBall (0 : V) C) := isCompact_closedBall 0 C
  obtain ⟨uStar, _, σ, hσ_mono, hσ_lim⟩ :=
    hcomp.isSeqCompact fun k => mem_closedBall_zero_iff.mpr (hu_bdd k)
  have hA_norm_cont : Continuous A := continuous_strongDual_of_weak_finiteDimensional hA_cont
  -- Pass to the limit in the variational inequality for each `v : V`.
  have hvi_all : ∀ v : V, φ uStar ≤ φ v + (((A uStar - f) (v - uStar) : ℝ) : EReal) := by
    intro v
    by_cases hv_top : φ v = ⊤
    · rw [hv_top, EReal.top_add_coe]
      exact le_top
    have hpair_lim : Tendsto (fun m : ℕ => (A (u (σ m)) - f) (v - u (σ m)))
        atTop (𝓝 ((A uStar - f) (v - uStar))) := by
      have h1 : Tendsto (fun m : ℕ => A (u (σ m)) - f) atTop (𝓝 (A uStar - f)) :=
        ((hA_norm_cont.continuousAt.tendsto.comp hσ_lim).sub tendsto_const_nhds)
      have h2 : Tendsto (fun m : ℕ => v - u (σ m)) atTop (𝓝 (v - uStar)) :=
        tendsto_const_nhds.sub hσ_lim
      exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp (h1.prodMk_nhds h2)
    have hge_v : ∀ᶠ m in atTop, ‖v‖ ≤ r (σ m) := by
      have hnat : Tendsto (fun m : ℕ => (σ m : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop
      filter_upwards [hnat.eventually (eventually_ge_atTop ‖v‖)] with m hm
      dsimp [r]
      linarith [norm_nonneg v₀]
    have hle_ev : ∀ᶠ m in atTop,
        φ (u (σ m)) ≤ φ v + (((A (u (σ m)) - f) (v - u (σ m)) : ℝ) : EReal) := by
      filter_upwards [hge_v] with m hm
      exact hu_vi (σ m) v hm
    have hlsc_lim : φ uStar ≤ liminf (fun m => φ (u (σ m))) atTop := by
      refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hσ_lim.eventually (hφ_lsc uStar c hc)] with m hm
      exact hm.le
    have hlim_rhs : Tendsto (fun m => φ v + (((A (u (σ m)) - f) (v - u (σ m)) : ℝ) : EReal))
        atTop (𝓝 (φ v + (((A uStar - f) (v - uStar) : ℝ) : EReal))) := by
      lift φ v to ℝ using ⟨hv_top, hφ_proper.1 v⟩ with cv hcv
      simp_rw [← EReal.coe_add]
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp (tendsto_const_nhds.add hpair_lim)
    calc φ uStar ≤ liminf (fun m => φ (u (σ m))) atTop := hlsc_lim
      _ ≤ liminf (fun m => φ v + (((A (u (σ m)) - f) (v - u (σ m)) : ℝ) : EReal)) atTop :=
          Filter.liminf_le_liminf hle_ev
      _ = φ v + (((A uStar - f) (v - uStar) : ℝ) : EReal) := hlim_rhs.liminf_eq
  refine ⟨uStar, ?_, hvi_all⟩
  exact lt_of_le_of_lt (hvi_all v₀)
    (lt_top_iff_ne_top.mpr (EReal.add_ne_top hv₀_dom.ne (EReal.coe_ne_top _)))

end AnalysisBase.Monotone

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.WeakClosure
import AnalysisBase.Spec.Monotone.Basic
import AnalysisBase.Monotone.MixedVIFiniteDimension

/-!
# Existence for Monotone Mixed Variational Inequalities

This file proves Lemma II.3.3 and Theorem II.3.1 from I. Ekeland and R. Témam,
*Convex Analysis and Variational Problems* (SIAM, 1999), Chapter II, Section 3,
pp. 41–44:

* `AnalysisBase.Monotone.minty_liminf_le_of_weakly_tendsto` (Lemma II.3.3, p. 43):
  Minty–Brezis pseudomonotonicity lemma for an arbitrary `NeBot` filter on an arbitrary
  index type: if `u_net → u` weakly along `l` and `limsup ⟨A (u_net i), u_net i - u⟩ ≤ 0`,
  then `⟨A u, u - v⟩ ≤ liminf ⟨A (u_net i), u_net i - v⟩` for every `v ∈ V`.
* `AnalysisBase.Monotone.exists_mixed_vi_of_reflexive` (Theorem II.3.1, p. 41):
  existence of a solution `u ∈ V` (`φ u < ⊤`) to `φ u ≤ φ v + ⟨A u - f, v - u⟩` in a
  reflexive real Banach space `V`, proved by Galerkin approximation over finite-dimensional
  subspaces containing `v₀` (`exists_mixed_vi_of_finiteDimensional`), Banach–Alaoglu weak
  compactness along an ultrafilter, weak lower semicontinuity of `φ`, and Lemma II.3.3.
-/

set_option autoImplicit false

namespace AnalysisBase.Monotone

open Set Filter Topology Metric

/-! ### Auxiliary lemmas: weak l.s.c. along filters and `EReal` `liminf`/`limsup` -/

private lemma ereal_coe_add_le_iff' {a b : EReal} (ha_bot : a ≠ ⊥) (ha_top : a ≠ ⊤)
    (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤) (r : ℝ) :
    a ≤ b + (r : EReal) ↔ a.toReal ≤ b.toReal + r := by
  lift a to ℝ using ⟨ha_top, ha_bot⟩ with a' ha'
  lift b to ℝ using ⟨hb_top, hb_bot⟩ with b' hb'
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  simp

private lemma ereal_liminf_add_ge {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → EReal} {g : ι → ℝ} {a : EReal} {b : ℝ}
    (ha_bot : a ≠ ⊥) (ha : a ≤ liminf f l)
    (hb : (b : EReal) ≤ liminf (fun i => (g i : EReal)) l) :
    a + (b : EReal) ≤ liminf (fun i => f i + (g i : EReal)) l := by
  by_contra! hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  -- Find `r₁ < a` and `r₂ < b` with `r₁ + r₂ = r`.
  have hr_sub_lt : ((r - b : ℝ) : EReal) < a := by
    induction a using EReal.rec with
    | bot => exact absurd rfl ha_bot
    | top => exact EReal.coe_lt_top _
    | coe a' =>
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hr_lt
      rw [EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hr_sub_lt
  rw [EReal.coe_lt_coe_iff] at hr₁_gt
  set r₂ : ℝ := r - r₁
  have hr₂_lt : (r₂ : EReal) < (b : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    dsimp [r₂]
    linarith
  have hev1 : ∀ᶠ i in l, (r₁ : EReal) < f i :=
    Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hr₁_lt ha)
  have hev2 : ∀ᶠ i in l, (r₂ : EReal) < (g i : EReal) :=
    Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hr₂_lt hb)
  have hev_sum : ∀ᶠ i in l, (r : EReal) ≤ f i + (g i : EReal) := by
    filter_upwards [hev1, hev2] with i hi1 hi2
    have hr_eq : (r : EReal) = (r₁ : EReal) + (r₂ : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      dsimp [r₂]
      ring
    rw [hr_eq]
    exact add_le_add hi1.le hi2.le
  have hle : (r : EReal) ≤ liminf (fun i => f i + (g i : EReal)) l :=
    Filter.le_liminf_of_le (by isBoundedDefault) hev_sum
  exact not_lt_of_ge hle hr_gt

/-! ### Lemma II.3.3: Minty–Brezis pseudomonotonicity lemma -/

/-- **Ekeland–Témam, Lemma II.3.3 (p. 43).**
Let `V` be a real normed space, `A : V → StrongDual ℝ V` monotone and weakly continuous
on finite-dimensional subspaces, `l` a `NeBot` filter on an index type `ι`, and
`u_net : ι → V` converging weakly to `u ∈ V` along `l` with
`limsup ⟨A (u_net i), u_net i - u⟩ ≤ 0`. Then for every `v ∈ V`,
`⟨A u, u - v⟩ ≤ liminf ⟨A (u_net i), u_net i - v⟩` along `l`. -/
theorem minty_liminf_le_of_weakly_tendsto
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V → StrongDual ℝ V}
    (hA_cont : ∀ (W : Submodule ℝ V), FiniteDimensional ℝ W →
      ∀ v : V, Continuous (fun w : W => A w.1 v))
    (hA_mono : IsMonotoneOperator Set.univ A)
    {ι : Type*} {l : Filter ι} [l.NeBot] {u_net : ι → V} {u : V}
    (hweak : ∀ g : StrongDual ℝ V, Tendsto (fun i => g (u_net i)) l (𝓝 (g u)))
    (hlimsup : limsup (fun i => ((A (u_net i) (u_net i - u) : ℝ) : EReal)) l ≤ 0) :
    ∀ v : V, ((A u (u - v) : ℝ) : EReal) ≤
      liminf (fun i => ((A (u_net i) (u_net i - v) : ℝ) : EReal)) l := by
  -- Step 1: `A (u_net i) (u_net i - u) → 0` along `l`.
  have hweak_sub : ∀ g : StrongDual ℝ V, Tendsto (fun i => g (u_net i - u)) l (𝓝 (0 : ℝ)) := by
    intro g
    have h := (hweak g).sub_const (g u)
    simpa [map_sub, sub_self] using h
  have hdiag_zero : Tendsto (fun i => A (u_net i) (u_net i - u)) l (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ i in l, -(ε : ℝ) < A u (u_net i - u) :=
      (hweak_sub (A u)).eventually (Ioi_mem_nhds (by linarith))
    have h2 : ∀ᶠ i in l, ((A (u_net i) (u_net i - u) : ℝ) : EReal) < (ε : EReal) :=
      Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimsup (EReal.coe_pos.mpr hε))
    filter_upwards [h1, h2] with i hi1 hi2
    rw [EReal.coe_lt_coe_iff] at hi2
    have hmono_i : A u (u_net i - u) ≤ A (u_net i) (u_net i - u) := by
      have hm := hA_mono (mem_univ (u_net i)) (mem_univ u)
      rw [sub_apply] at hm
      linarith
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_lt_of_le hi1 hmono_i, hi2⟩
  -- Step 2: For every `v : V` and `t ∈ (0, 1)`, `A ((1 - t) • u + t • v) (u - v) ≤ liminf ...`.
  intro v
  have hseg_le : ∀ t ∈ Ioo (0 : ℝ) 1,
      ((A ((1 - t) • u + t • v) (u - v) : ℝ) : EReal) ≤
        liminf (fun i => ((A (u_net i) (u_net i - v) : ℝ) : EReal)) l := by
    intro t ht
    set w : V := (1 - t) • u + t • v
    have hstep_ineq : ∀ i : ι,
        A w (u - v) + (1 - 1 / t) * A (u_net i) (u_net i - u) + (1 / t) * A w (u_net i - u) ≤
          A (u_net i) (u_net i - v) := by
      intro i
      have hm := hA_mono (mem_univ (u_net i)) (mem_univ w)
      rw [sub_apply] at hm
      have hsub1 : u_net i - w = (u_net i - u) + t • (u - v) := by
        dsimp [w]
        module
      have hsub2 : u_net i - v = (u_net i - u) + (u - v) := by abel
      rw [hsub1, map_add, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul] at hm
      rw [hsub2, map_add]
      have ht_pos : 0 < t := ht.1
      have hdiv : A w (u - v) - (1 / t) * A (u_net i) (u_net i - u) + (1 / t) * A w (u_net i - u) ≤
          A (u_net i) (u - v) := by
        have hmul : t * (A w (u - v) - A (u_net i) (u - v)) ≤
            A (u_net i) (u_net i - u) - A w (u_net i - u) := by linarith
        have hmul2 := (div_le_div_iff_of_pos_right ht_pos).mpr hmul
        rw [mul_div_cancel_left₀ _ ht_pos.ne'] at hmul2
        rw [sub_div] at hmul2
        have e1 : A (u_net i) (u_net i - u) / t = (1 / t) * A (u_net i) (u_net i - u) := by ring
        have e2 : A w (u_net i - u) / t = (1 / t) * A w (u_net i - u) := by ring
        rw [e1, e2] at hmul2
        linarith
      linarith
    have herr_zero : Tendsto (fun i =>
        (1 - 1 / t) * A (u_net i) (u_net i - u) + (1 / t) * A w (u_net i - u)) l (𝓝 (0 : ℝ)) := by
      have h1 := hdiag_zero.const_mul (1 - 1 / t)
      have h2 := (hweak_sub (A w)).const_mul (1 / t)
      simpa using h1.add h2
    -- For every `ε > 0`, `A w (u - v) - ε ≤ liminf ...`.
    have hε_le : ∀ ε : ℝ, 0 < ε →
        ((A w (u - v) - ε : ℝ) : EReal) ≤
          liminf (fun i => ((A (u_net i) (u_net i - v) : ℝ) : EReal)) l := by
      intro ε hε
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [herr_zero.eventually (Ioi_mem_nhds (show -(ε : ℝ) < 0 by linarith))] with i hi
      rw [EReal.coe_le_coe_iff]
      linarith [hstep_ineq i]
    -- Let `ε → 0⁺`.
    by_contra! hlt
    obtain ⟨r, hr_gt, hr_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    rw [EReal.coe_lt_coe_iff] at hr_lt
    set ε : ℝ := (A w (u - v) - r) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hle := hε_le ε hε_pos
    have hgt : (r : EReal) < ((A w (u - v) - ε : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]
      dsimp [ε]
      linarith
    exact not_lt_of_ge hle (lt_trans hr_gt hgt)
  -- Step 3: Let `t → 0⁺` using `(3.3)` on `W = Submodule.span ℝ {u, v}`.
  let W : Submodule ℝ V := Submodule.span ℝ ({u, v} : Set V)
  have hW_fin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (by simp)
  have hW_cont : Continuous (fun w : W => A w.1 (u - v)) := hA_cont W hW_fin (u - v)
  have huW : u ∈ W := Submodule.subset_span (by simp)
  have hvW : v ∈ W := Submodule.subset_span (by simp)
  let γ : ℝ → W := fun t => ⟨(1 - t) • u + t • v, W.add_mem (W.smul_mem _ huW) (W.smul_mem _ hvW)⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hcomp_cont : Continuous (fun t : ℝ => A ((1 - t) • u + t • v) (u - v)) :=
    hW_cont.comp hγ_cont
  have htend0 : Tendsto (fun t : ℝ => ((A ((1 - t) • u + t • v) (u - v) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 ((A u (u - v) : ℝ) : EReal)) := by
    have h0 : Tendsto (fun t : ℝ => A ((1 - t) • u + t • v) (u - v))
        (𝓝[>] (0 : ℝ)) (𝓝 (A u (u - v))) := by
      have h0_at := (hcomp_cont.continuousAt (x := (0 : ℝ))).tendsto
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0_at
      exact h0_at.mono_left nhdsWithin_le_nhds
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp h0
  refine le_of_tendsto htend0 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact hseg_le t ht

/-! ### Theorem II.3.1: Existence for monotone mixed variational inequalities -/

/-- **Ekeland–Témam, Theorem II.3.1 (p. 41).**
Let `V` be a reflexive real Banach space, `φ : V → EReal` proper, convex, and lower
semicontinuous, `A : V → StrongDual ℝ V` weakly continuous on finite-dimensional subspaces,
monotone, and satisfying the coercivity condition `(3.5)`, and `f ∈ StrongDual ℝ V`.
Then there exists `u ∈ V` with `φ u < ⊤` satisfying
`φ u ≤ φ v + ⟨A u - f, v - u⟩` for all `v ∈ V`. -/
theorem exists_mixed_vi_of_reflexive
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {φ : V → EReal} (hφ_proper : Convex.IsProper φ)
    (hφ_conv : ConvexOn ℝ {v | φ v < ⊤} (fun v => (φ v).toReal))
    (hφ_lsc : LowerSemicontinuous φ)
    {A : V → StrongDual ℝ V}
    (hA_cont : ∀ (W : Submodule ℝ V), FiniteDimensional ℝ W →
      ∀ v : V, Continuous (fun w : W => A w.1 v))
    (hA_mono : IsMonotoneOperator Set.univ A)
    (hcoer : ∃ v₀ : V, φ v₀ < ⊤ ∧
      Tendsto (fun v : V => (A v (v - v₀) + (φ v).toReal) / ‖v‖)
        (Bornology.cobounded V ⊓ 𝓟 {v | φ v < ⊤}) atTop)
    (f : StrongDual ℝ V) :
    ∃ u : V, φ u < ⊤ ∧ ∀ v : V, φ u ≤ φ v + (((A u - f) (v - u) : ℝ) : EReal) := by
  obtain ⟨v₀, hv₀_dom, hcoer_lim⟩ := hcoer
  -- Directed family of finite-dimensional subspaces containing `v₀`.
  let I := { W : Submodule ℝ V // FiniteDimensional ℝ W ∧ v₀ ∈ W }
  have : Nonempty I :=
    ⟨⟨Submodule.span ℝ ({v₀} : Set V), FiniteDimensional.span_of_finite ℝ (Set.finite_singleton v₀),
      Submodule.subset_span (Set.mem_singleton v₀)⟩⟩
  have hI_dir : ∀ W₁ W₂ : I, ∃ W₃ : I, W₁ ≤ W₃ ∧ W₂ ≤ W₃ := by
    intro W₁ W₂
    have : FiniteDimensional ℝ W₁.1 := W₁.2.1
    have : FiniteDimensional ℝ W₂.1 := W₂.2.1
    refine ⟨⟨W₁.1 ⊔ W₂.1, inferInstance, Submodule.mem_sup_left W₁.2.2⟩,
      show W₁.1 ≤ W₁.1 ⊔ W₂.1 from le_sup_left,
      show W₂.1 ≤ W₁.1 ⊔ W₂.1 from le_sup_right⟩
  have : IsDirected I (· ≤ ·) := ⟨hI_dir⟩
  -- Solve the mixed VI on each `W : I` using Lemma II.3.2 (`exists_mixed_vi_of_finiteDimensional`).
  have hsol : ∀ W : I, ∃ u ∈ W.1, φ u < ⊤ ∧
      ∀ v ∈ W.1, φ u ≤ φ v + (((A u - f) (v - u) : ℝ) : EReal) := by
    intro W
    have : FiniteDimensional ℝ W.1 := W.2.1
    let φW : W.1 → EReal := fun x => φ x.1
    let AW : W.1 → StrongDual ℝ W.1 := fun x => (A x.1).comp W.1.subtypeL
    let fW : StrongDual ℝ W.1 := f.comp W.1.subtypeL
    have hφW_proper : Convex.IsProper φW :=
      ⟨fun x => hφ_proper.1 x.1, ⟨⟨v₀, W.2.2⟩, hv₀_dom.ne⟩⟩
    have hφW_conv : ConvexOn ℝ {x : W.1 | φW x < ⊤} (fun x => (φW x).toReal) := by
      refine ⟨fun x hx y hy a b ha hb hab => hφ_conv.1 hx hy ha hb hab,
        fun x hx y hy a b ha hb hab => hφ_conv.2 hx hy ha hb hab⟩
    have hφW_lsc : LowerSemicontinuous φW := hφ_lsc.comp continuous_subtype_val
    have hAW_cont : ∀ (U : Submodule ℝ W.1), FiniteDimensional ℝ U →
        ∀ v : W.1, Continuous (fun w : U => AW w.1 v) := by
      intro U hU v
      let U' : Submodule ℝ V := U.map W.1.subtype
      have : FiniteDimensional ℝ U := hU
      have hU'_fin : FiniteDimensional ℝ U' := inferInstance
      have hcont := hA_cont U' hU'_fin v.1
      have hmap : Continuous (fun w : U => (⟨w.1.1, Submodule.mem_map_of_mem w.2⟩ : U')) :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      exact hcont.comp hmap
    have hAW_coer : ∃ w₀ : W.1, φW w₀ < ⊤ ∧
        Tendsto (fun x : W.1 => (AW x (x - w₀) + (φW x).toReal) / ‖x‖)
          (Bornology.cobounded W.1 ⊓ 𝓟 {x | φW x < ⊤}) atTop := by
      refine ⟨⟨v₀, W.2.2⟩, hv₀_dom, ?_⟩
      have hsub_tend : Tendsto (Subtype.val : W.1 → V)
          (Bornology.cobounded W.1 ⊓ 𝓟 {x | φW x < ⊤})
          (Bornology.cobounded V ⊓ 𝓟 {v | φ v < ⊤}) := by
        refine tendsto_inf.mpr ⟨?_, ?_⟩
        · refine tendsto_inf_left ?_
          rw [tendsto_iff_comap]
          rintro s ⟨t, ht, hts⟩
          have ht' : Bornology.IsBounded tᶜ := Bornology.isBounded_compl_iff.mpr ht
          apply Bornology.isBounded_compl_iff.mp
          obtain ⟨R, hR⟩ := ht'.subset_closedBall (0 : V)
          refine (isBounded_closedBall (x := (0 : W.1)) (r := R)).subset fun x hx => ?_
          have hmem : x.1 ∈ tᶜ := fun h => hx (hts h)
          have hle : ‖x.1‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hmem
          simpa [mem_closedBall_zero_iff] using hle
        · refine tendsto_inf_right ?_
          exact tendsto_principal_principal.mpr fun x hx => hx
      exact hcoer_lim.comp hsub_tend
    obtain ⟨uW, huW_dom, huW_vi⟩ :=
      exists_mixed_vi_of_finiteDimensional hφW_proper hφW_conv hφW_lsc hAW_cont hAW_coer fW
    exact ⟨uW.1, uW.2, huW_dom, fun v hv => huW_vi ⟨v, hv⟩⟩
  choose u_net hu_mem hu_dom hu_vi using hsol
  -- Uniform norm bound on `u_net` via coercivity `(3.5)` at `v₀`.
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
  have hu_bdd : ∀ W : I, ‖u_net W‖ ≤ C := by
    intro W
    by_contra hgt
    have hgt' : C < ‖u_net W‖ := not_le.mp hgt
    have hgtR : R < ‖u_net W‖ := lt_of_le_of_lt ((le_max_left R 1).trans (le_max_left _ 0)) hgt'
    have hgt1 : 1 < ‖u_net W‖ := lt_of_le_of_lt ((le_max_right R 1).trans (le_max_left _ 0)) hgt'
    have hpos : 0 < ‖u_net W‖ := lt_trans zero_lt_one hgt1
    have hcoer_W : M ≤ (A (u_net W) (u_net W - v₀) + (φ (u_net W)).toReal) / ‖u_net W‖ :=
      hR (u_net W) hgtR (hu_dom W)
    have hvi0 := hu_vi W v₀ W.2.2
    have hvi0' := (ereal_coe_add_le_iff' (hφ_proper.1 (u_net W)) (hu_dom W).ne
      (hφ_proper.1 v₀) hv₀_dom.ne _).mp hvi0
    have hsub_eq : (A (u_net W) - f) (v₀ - u_net W) =
        -A (u_net W) (u_net W - v₀) + f (u_net W - v₀) := by
      have : v₀ - u_net W = -(u_net W - v₀) := by abel
      rw [this, sub_apply, map_neg, map_neg]
      ring
    rw [hsub_eq] at hvi0'
    have hf_le : f (u_net W - v₀) ≤ ‖f‖ * ‖u_net W‖ + ‖f‖ * ‖v₀‖ := by
      calc f (u_net W - v₀) ≤ ‖f (u_net W - v₀)‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖u_net W - v₀‖ := f.le_opNorm _
        _ ≤ ‖f‖ * (‖u_net W‖ + ‖v₀‖) := by gcongr; exact norm_sub_le _ _
        _ = ‖f‖ * ‖u_net W‖ + ‖f‖ * ‖v₀‖ := by ring
    have hnum : A (u_net W) (u_net W - v₀) + (φ (u_net W)).toReal ≤
        (φ v₀).toReal + ‖f‖ * ‖u_net W‖ + ‖f‖ * ‖v₀‖ := by linarith
    have hmul : M * ‖u_net W‖ ≤ A (u_net W) (u_net W - v₀) + (φ (u_net W)).toReal :=
      (le_div_iff₀ hpos).mp hcoer_W
    have hle_abs : (φ v₀).toReal ≤ |(φ v₀).toReal| := le_abs_self _
    have hnonneg1 : 0 ≤ |(φ v₀).toReal| + ‖f‖ * ‖v₀‖ := by positivity
    nlinarith
  -- Choose an ultrafilter `𝒰 ≤ atTop` and extract a weak limit `u : V` via Banach–Alaoglu.
  let 𝒰 : Ultrafilter I := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter I) ≤ atTop := Ultrafilter.of_le atTop
  let J := NormedSpace.inclusionInDoubleDual ℝ V
  let emb : I → WeakDual ℝ (StrongDual ℝ V) := fun W => WeakDual.toStrongDual.symm (J (u_net W))
  have hcomp_ball : IsCompact
      (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (StrongDual ℝ V)) C) :=
    WeakDual.isCompact_closedBall 0 C
  have hemb_mem : ∀ W : I, emb W ∈
      WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (StrongDual ℝ V)) C := fun W => by
    simp only [Set.mem_preimage, mem_closedBall_zero_iff, emb,
      LinearEquiv.apply_symm_apply]
    have hnorm : ‖J (u_net W)‖ ≤ ‖u_net W‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => by
        simpa [J, mul_comm] using g.le_opNorm (u_net W)
    exact hnorm.trans (hu_bdd W)
  obtain ⟨Φ, _, hΦ_lim⟩ := hcomp_ball.ultrafilter_le_nhds (𝒰.map emb)
    (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.mpr (Filter.Eventually.of_forall hemb_mem))
  obtain ⟨u, hu_eq⟩ := hV (WeakDual.toStrongDual Φ)
  have hweak : ∀ g : StrongDual ℝ V, Tendsto (fun W : I => g (u_net W)) 𝒰 (𝓝 (g u)) := by
    intro g
    have hev : Continuous (fun ψ : WeakDual ℝ (StrongDual ℝ V) => ψ g) :=
      WeakDual.eval_continuous g
    have ht := (hev.continuousAt.tendsto.comp hΦ_lim)
    have hval : Φ g = g u := by
      change (WeakDual.toStrongDual Φ) g = g u
      rw [← hu_eq]
      rfl
    have ht' : Tendsto (fun x : I => (J (u_net x)) g) (𝒰 : Filter I) (𝓝 (g u)) := by
      simpa [Function.comp_def, emb, hval] using ht
    exact ht'
  -- Helper: for any `v : V`, `(3.15)` holds eventually along `𝒰`.
  have hev_vi : ∀ v : V, ∀ᶠ W in (𝒰 : Filter I),
      φ (u_net W) ≤ φ v + (((A (u_net W) - f) (v - u_net W) : ℝ) : EReal) := by
    intro v
    let Wv : I := ⟨Submodule.span ℝ ({v₀, v} : Set V),
      FiniteDimensional.span_of_finite ℝ (by simp),
      Submodule.subset_span (by simp)⟩
    have hvWv : v ∈ Wv.1 := Submodule.subset_span (by simp)
    exact Filter.Eventually.mono (h𝒰_le (eventually_ge_atTop Wv)) fun W hW => hu_vi W v (hW hvWv)
  -- Step 1: `φ u ≤ liminf (φ ∘ u_net) 𝒰` and `φ u < ⊤`.
  have hφ_lsc_weak : φ u ≤ liminf (fun W => φ (u_net W)) (𝒰 : Filter I) :=
    AnalysisBase.FunctionalAnalysis.le_liminf_of_weakly_tendsto_filter_of_convexOn
      hφ_proper.1 hφ_conv hφ_lsc hweak
  have hu_dom_lim : φ u < ⊤ := by
    have hle_v0 : ∀ W : I,
        φ (u_net W) ≤ φ v₀ + (((f - A v₀) (u_net W - v₀) : ℝ) : EReal) := by
      intro W
      have hvi0 := hu_vi W v₀ W.2.2
      have hmono0 := hA_mono (mem_univ (u_net W)) (mem_univ v₀)
      rw [sub_apply] at hmono0
      have hsub_le : (A (u_net W) - f) (v₀ - u_net W) ≤ (f - A v₀) (u_net W - v₀) := by
        have : v₀ - u_net W = -(u_net W - v₀) := by abel
        rw [this, sub_apply, sub_apply, map_neg, map_neg]
        linarith
      exact hvi0.trans (by gcongr)
    have hrhs_lim : Tendsto (fun W : I => φ v₀ + (((f - A v₀) (u_net W - v₀) : ℝ) : EReal))
        (𝒰 : Filter I) (𝓝 (φ v₀ + (((f - A v₀) (u - v₀) : ℝ) : EReal))) := by
      have h1 : Tendsto (fun W : I => (f - A v₀) (u_net W - v₀)) (𝒰 : Filter I)
          (𝓝 ((f - A v₀) (u - v₀))) := by
        simpa [map_sub] using (hweak (f - A v₀)).sub_const ((f - A v₀) v₀)
      lift φ v₀ to ℝ using ⟨hv₀_dom.ne, hφ_proper.1 v₀⟩ with c₀ hc₀
      simp_rw [← EReal.coe_add]
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp (tendsto_const_nhds.add h1)
    have hlim_le : liminf (fun W => φ (u_net W)) (𝒰 : Filter I) ≤
        φ v₀ + (((f - A v₀) (u - v₀) : ℝ) : EReal) := by
      rw [← hrhs_lim.liminf_eq]
      exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hle_v0)
    exact lt_of_le_of_lt (hφ_lsc_weak.trans hlim_le)
      (lt_top_iff_ne_top.mpr (EReal.add_ne_top hv₀_dom.ne (EReal.coe_ne_top _)))
  -- Step 2: `limsup ⟨A (u_net W), u_net W - u⟩ ≤ 0` along `𝒰`.
  have hlimsup : limsup (fun W : I => ((A (u_net W) (u_net W - u) : ℝ) : EReal))
      (𝒰 : Filter I) ≤ 0 := by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    obtain ⟨ε, hε0, hεb⟩ := EReal.lt_iff_exists_real_btwn.mp hb
    rw [EReal.coe_pos] at hε0
    have hev_f : ∀ᶠ W in (𝒰 : Filter I), f (u_net W - u) < ε / 2 := by
      have h0 : Tendsto (fun W : I => f (u_net W - u)) (𝒰 : Filter I) (𝓝 (0 : ℝ)) := by
        simpa [map_sub, sub_self] using (hweak f).sub_const (f u)
      exact h0.eventually (Iio_mem_nhds (by linarith))
    have hev_φ : ∀ᶠ W in (𝒰 : Filter I), (((φ u).toReal - ε / 2 : ℝ) : EReal) < φ (u_net W) := by
      have hlt_φ : (((φ u).toReal - ε / 2 : ℝ) : EReal) < φ u := by
        conv_rhs => rw [← EReal.coe_toReal hu_dom_lim.ne (hφ_proper.1 u)]
        rw [EReal.coe_lt_coe_iff]
        linarith
      exact Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt_φ hφ_lsc_weak)
    have hev_le : ∀ᶠ W in (𝒰 : Filter I),
        ((A (u_net W) (u_net W - u) : ℝ) : EReal) ≤ (ε : EReal) := by
      filter_upwards [hev_vi u, hev_f, hev_φ] with W hviW hfW hφW
      have hviW' := (ereal_coe_add_le_iff' (hφ_proper.1 (u_net W)) (hu_dom W).ne
        (hφ_proper.1 u) hu_dom_lim.ne _).mp hviW
      have hφW' : (φ u).toReal - ε / 2 < (φ (u_net W)).toReal := by
        rwa [← EReal.coe_toReal (hu_dom W).ne (hφ_proper.1 (u_net W)),
          EReal.coe_lt_coe_iff] at hφW
      have hsub_eq : (A (u_net W) - f) (u - u_net W) =
          -A (u_net W) (u_net W - u) + f (u_net W - u) := by
        have : u - u_net W = -(u_net W - u) := by abel
        rw [this, sub_apply, map_neg, map_neg]
        ring
      rw [hsub_eq] at hviW'
      rw [EReal.coe_le_coe_iff]
      linarith
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev_le).trans hεb.le
  -- Step 3: Apply Lemma II.3.3 (`minty_liminf_le_of_weakly_tendsto`) along `𝒰`.
  have hminty := minty_liminf_le_of_weakly_tendsto hA_cont hA_mono hweak hlimsup
  -- Step 4: Pass to the limit in `(3.15)` for every `v : V`.
  refine ⟨u, hu_dom_lim, fun v => ?_⟩
  by_cases hv_top : φ v = ⊤
  · rw [hv_top, EReal.top_add_coe]
    exact le_top
  have hv_dom : φ v < ⊤ := lt_top_iff_ne_top.mpr hv_top
  have hev_sum : ∀ᶠ W in (𝒰 : Filter I),
      φ (u_net W) + ((A (u_net W) (u_net W - v) : ℝ) : EReal) ≤
        φ v + ((f (u_net W - v) : ℝ) : EReal) := by
    filter_upwards [hev_vi v] with W hviW
    have hviW' := (ereal_coe_add_le_iff' (hφ_proper.1 (u_net W)) (hu_dom W).ne
      (hφ_proper.1 v) hv_dom.ne _).mp hviW
    have hsub_eq : (A (u_net W) - f) (v - u_net W) =
        -A (u_net W) (u_net W - v) + f (u_net W - v) := by
      have : v - u_net W = -(u_net W - v) := by abel
      rw [this, sub_apply, map_neg, map_neg]
      ring
    rw [hsub_eq] at hviW'
    rw [← EReal.coe_toReal (hu_dom W).ne (hφ_proper.1 (u_net W)),
      ← EReal.coe_toReal hv_dom.ne (hφ_proper.1 v),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  have hrhs_lim : Tendsto (fun W : I => φ v + ((f (u_net W - v) : ℝ) : EReal))
      (𝒰 : Filter I) (𝓝 (φ v + ((f (u - v) : ℝ) : EReal))) := by
    have h1 : Tendsto (fun W : I => f (u_net W - v)) (𝒰 : Filter I) (𝓝 (f (u - v))) := by
      simpa [map_sub] using (hweak f).sub_const (f v)
    lift φ v to ℝ using ⟨hv_top, hφ_proper.1 v⟩ with cv hcv
    simp_rw [← EReal.coe_add]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp (tendsto_const_nhds.add h1)
  have hlim_ineq : φ u + ((A u (u - v) : ℝ) : EReal) ≤ φ v + ((f (u - v) : ℝ) : EReal) := by
    calc φ u + ((A u (u - v) : ℝ) : EReal)
        ≤ liminf (fun W => φ (u_net W) + ((A (u_net W) (u_net W - v) : ℝ) : EReal))
            (𝒰 : Filter I) :=
          ereal_liminf_add_ge (hφ_proper.1 u) hφ_lsc_weak (hminty v)
      _ ≤ liminf (fun W => φ v + ((f (u_net W - v) : ℝ) : EReal)) (𝒰 : Filter I) :=
          Filter.liminf_le_liminf hev_sum
      _ = φ v + ((f (u - v) : ℝ) : EReal) := hrhs_lim.liminf_eq
  rw [← EReal.coe_toReal hu_dom_lim.ne (hφ_proper.1 u),
    ← EReal.coe_toReal hv_dom.ne (hφ_proper.1 v),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hlim_ineq
  rw [ereal_coe_add_le_iff' (hφ_proper.1 u) hu_dom_lim.ne (hφ_proper.1 v) hv_dom.ne _]
  have hsub_eq : (A u - f) (v - u) = -A u (u - v) + f (u - v) := by
    have : v - u = -(u - v) := by abel
    rw [this, sub_apply, map_neg, map_neg]
    ring
  rw [hsub_eq]
  linarith

end AnalysisBase.Monotone

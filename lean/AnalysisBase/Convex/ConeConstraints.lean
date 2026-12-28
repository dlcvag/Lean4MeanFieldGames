/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.EkelandTemamBasics

/-!
# Convex Programs with Cone Constraints (Ekeland and Témam, Chapter III, Section 5)

This module formalizes convex optimization problems with cone inequality constraints following
Ekeland and Témam, *Convex Analysis and Variational Problems* (1999), Chapter III, Section 5:

* `AnalysisBase.Convex.isClosed_convex_coneConstraint_sets`: closedness and convexity of the
  perturbed feasible sets `C_p = {u ∈ A | p - B u ∈ K}` and of the joint constraint set
  `C = {(u, p) ∈ V × Y | u ∈ A ∧ p - B u ∈ K}` (Lemma III.5.1, pp. 64–65).
* `AnalysisBase.Convex.conePerturbation_proper_lsc_convexOn`: the cone-constraint perturbation
  function `Φ(u, p)` is proper, lower semicontinuous, and convex on its effective domain, i.e.,
  `Φ ∈ Γ₀(V × Y)` (Lemma III.5.2, p. 65).
* `AnalysisBase.Convex.coneValueFunction_proper_convex_supported_of_slater`: under Slater's
  interior qualification condition and a finite primal infimum, the perturbation value function
  `h(p) = inf_{u ∈ A, p - B u ∈ K} J(u)` is proper, convex on its effective domain, and
  subdifferentiable at `0`, so the problem is stable (Proposition III.5.1, p. 66).
* `AnalysisBase.Convex.cone_strong_duality_of_reflexive_coercive`: on a reflexive space `V` under
  coercivity of `J` and Slater's condition (together with the scalarwise lower semicontinuity
  hypothesis `(5.12)` invoked in the book's proof via Lemma III.5.2), both primal and dual problems
  possess solutions with zero duality gap and complementary slackness (Proposition III.5.2, p. 66).
* `AnalysisBase.Convex.kuhn_tucker`: the Kuhn–Tucker theorem for `m` scalar convex constraints
  under Slater's condition, characterizing primal solutions by nonnegative multipliers with
  complementary slackness and Lagrangian minimization (Theorem III.5.2, p. 69).
-/

open Filter Set Topology

namespace AnalysisBase.Convex

/-! ### Private helpers on dual cones, sublevels, and perturbation value functions -/

/-- Bipolar characterization `y ∈ K ↔ ∀ q ∈ K*, 0 ≤ q y` for a closed pointed convex cone `K` in a
real normed space `Y` (Ekeland and Témam 1999, Chapter III, Section 5, eq. (5.9), p. 63). -/
private theorem mem_pointedCone_iff_forall_dual_nonneg {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : PointedCone ℝ Y) (hK_closed : IsClosed (K : Set Y)) (y : Y) :
    y ∈ K ↔ ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y), 0 ≤ q y := by
  let Kp : ProperCone ℝ Y := ⟨K, hK_closed⟩
  constructor
  · intro hy q hq
    exact hq hy
  · intro h
    by_contra hy
    obtain ⟨q, hqK, hqy⟩ := Kp.hyperplane_separation_point (x₀ := y) hy
    have hq_mem : q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) := fun z hz =>
      hqK z hz
    linarith [h q hq_mem]

/-- A real-valued function that is lower semicontinuous on a closed set `A` has closed sublevel sets
within `A`. -/
private theorem isClosed_sublevel_of_lscOn {V : Type*} [TopologicalSpace V] {A : Set V}
    (hA_closed : IsClosed A) {f : V → ℝ} (hf_lsc : LowerSemicontinuousOn f A) (r : ℝ) :
    IsClosed {u ∈ A | f u ≤ r} := by
  obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hf_lsc r
  have hset : {u ∈ A | f u ≤ r} = A ∩ f ⁻¹' Iic r := rfl
  rw [hset, hv_eq]
  exact hA_closed.inter hv_closed

/-- Convexity of the real epigraph of the cone perturbation value function
`h(p) = ⨅ u ∈ {u ∈ A | p - B u ∈ K}, (J u : EReal)`. -/
private theorem convex_epigraph_coneValueFunction {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (hA_conv : Convex ℝ A) (K : PointedCone ℝ Y)
    {J : V → ℝ} (hJ_conv : ConvexOn ℝ A J) {B : V → Y}
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ K) :
    Convex ℝ {z : Y × ℝ | (⨅ u ∈ {u ∈ A | z.1 - B u ∈ K}, (J u : EReal)) ≤ (z.2 : EReal)} := by
  let h : Y → EReal := fun p => ⨅ u ∈ {u ∈ A | p - B u ∈ K}, (J u : EReal)
  rintro ⟨p₁, t₁⟩ hp₁ ⟨p₂, t₂⟩ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp₁ hp₂ ⊢
  change h (a • p₁ + b • p₂) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa [h] using hp₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa [h] using hp₁
  have h_eps : ∀ ε : ℝ, 0 < ε → h (a • p₁ + b • p₂) ≤ ((a * t₁ + b * t₂ + ε : ℝ) : EReal) := by
    intro ε hε
    have ht₁_lt : h p₁ < ((t₁ + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hp₁ (EReal.coe_lt_coe_iff.mpr (by linarith))
    have ht₂_lt : h p₂ < ((t₂ + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hp₂ (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨u₁, hu₁⟩ := iInf_lt_iff.mp ht₁_lt
    obtain ⟨⟨hu₁A, hu₁K⟩, hJu₁⟩ := iInf_lt_iff.mp hu₁
    obtain ⟨u₂, hu₂⟩ := iInf_lt_iff.mp ht₂_lt
    obtain ⟨⟨hu₂A, hu₂K⟩, hJu₂⟩ := iInf_lt_iff.mp hu₂
    rw [EReal.coe_lt_coe_iff] at hJu₁ hJu₂
    let u := a • u₁ + b • u₂
    have huA : u ∈ A := hA_conv hu₁A hu₂A ha hb hab
    have huK : (a • p₁ + b • p₂) - B u ∈ K := by
      have hdecomp :
          (a • p₁ + b • p₂) - B u =
            a • (p₁ - B u₁) + b • (p₂ - B u₂) + (a • B u₁ + b • B u₂ - B u) := by
        dsimp [u]
        module
      rw [hdecomp]
      exact K.add_mem (K.add_mem (K.smul_mem ha hu₁K) (K.smul_mem hb hu₂K))
        (hB_conv u₁ hu₁A u₂ hu₂A a b ha hb hab)
    have hJu_conv : J u ≤ a * J u₁ + b * J u₂ := by
      simpa [u, smul_eq_mul] using hJ_conv.2 hu₁A hu₂A ha hb hab
    calc
      h (a • p₁ + b • p₂) ≤ (J u : EReal) := iInf₂_le u ⟨huA, huK⟩
      _ ≤ ((a * t₁ + b * t₂ + ε : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        have hlin : a * (t₁ + ε) + b * (t₂ + ε) = a * t₁ + b * t₂ + (a + b) * ε := by ring
        rw [hab, one_mul] at hlin
        nlinarith
  by_contra! h_gt
  rcases eq_or_ne (h (a • p₁ + b • p₂)) ⊤ with hh_top | hh_top
  · have h1 := h_eps 1 zero_lt_one
    rw [hh_top] at h1
    exact not_le_of_gt (EReal.coe_lt_top _) h1
  rcases eq_or_ne (h (a • p₁ + b • p₂)) ⊥ with hh_bot | hh_bot
  · rw [hh_bot] at h_gt
    exact not_lt_bot h_gt
  lift h (a • p₁ + b • p₂) to ℝ using ⟨hh_top, hh_bot⟩ with rh hrh
  rw [EReal.coe_lt_coe_iff] at h_gt
  have h_half := h_eps ((rh - (a * t₁ + b * t₂)) / 2) (by linarith)
  rw [EReal.coe_le_coe_iff] at h_half
  linarith

/-- If a proper function `h : Y → EReal` with convex real epigraph is finite at `0` and bounded
above on a ball around `0`, then `subdifferential h 0` is nonempty. -/
private theorem subdifferential_zero_nonempty_of_bdd_ball_cone {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h : Y → EReal} (hh : IsProper h)
    (hEh_conv : Convex ℝ {z : Y × ℝ | h z.1 ≤ (z.2 : EReal)})
    (hh0_top : h 0 < ⊤) {r M : ℝ} (hr : 0 < r)
    (hbdd : ∀ p ∈ Metric.ball (0 : Y) r, h p ≤ (M : EReal)) :
    (subdifferential h 0).Nonempty := by
  let E_h : Set (Y × ℝ) := {z : Y × ℝ | h z.1 ≤ (z.2 : EReal)}
  lift h 0 to ℝ using ⟨hh0_top.ne, hh.1 0⟩ with v₀ hv₀
  let M' : ℝ := max M v₀ + 1
  have hM_lt_M' : M < M' := lt_of_le_of_lt (le_max_left M v₀) (lt_add_one _)
  have h_int_M' : ((0 : Y), M') ∈ interior E_h := by
    rw [mem_interior_iff_mem_nhds]
    have hs : Metric.ball (0 : Y) r ∈ 𝓝 (0 : Y) := Metric.ball_mem_nhds 0 hr
    have ht : Set.Ici M ∈ 𝓝 M' := Ici_mem_nhds hM_lt_M'
    refine Filter.mem_of_superset (prod_mem_nhds hs ht) ?_
    rintro ⟨p, t⟩ ⟨hp, ht_ge⟩
    exact (hbdd p hp).trans (EReal.coe_le_coe_iff.mpr ht_ge)
  have h_not_int : ((0 : Y), v₀) ∉ interior E_h := by
    intro h_mem
    rw [mem_interior_iff_mem_nhds] at h_mem
    have h_pull : {t : ℝ | ((0 : Y), t) ∈ E_h} ∈ 𝓝 v₀ :=
      (continuous_const.prodMk continuous_id).continuousAt h_mem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h_pull
    have h_in : v₀ - ε / 2 ∈ Metric.ball v₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hdiff : v₀ - ε / 2 - v₀ = -(ε / 2) := by ring
      rw [hdiff, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have h_le : (v₀ : EReal) ≤ ((v₀ - ε / 2 : ℝ) : EReal) := by
      rw [hv₀]
      exact hball h_in
    have h_le_real := EReal.coe_le_coe_iff.mp h_le
    linarith
  obtain ⟨L, hL⟩ :=
    geometric_hahn_banach_point_open hEh_conv.interior isOpen_interior h_not_int
  let ψ : StrongDual ℝ Y := L.comp (ContinuousLinearMap.inl ℝ Y ℝ)
  let α : ℝ := L (0, 1)
  have hL_decomp : ∀ (p : Y) (t : ℝ), L (p, t) = ψ p + α * t := by
    intro p t
    have h_eq : ((p, t) : Y × ℝ) = (p, 0) + t • (0, 1) := by ext <;> simp
    rw [h_eq, map_add, map_smul, smul_eq_mul]
    change ψ p + t * α = ψ p + α * t
    ring
  have hv₀_lt_M' : v₀ < M' := lt_of_le_of_lt (le_max_right M v₀) (lt_add_one _)
  have hα : 0 < α := by
    have h1 := hL ((0 : Y), M') h_int_M'
    rw [hL_decomp 0 v₀, hL_decomp 0 M', map_zero, zero_add, zero_add] at h1
    exact pos_of_mul_pos_left (by linarith : 0 < α * (M' - v₀)) (by linarith)
  have hL_le : ∀ z ∈ E_h, L ((0 : Y), v₀) ≤ L z := by
    rintro ⟨p, t⟩ hpt
    by_contra! h_lt
    set d : ℝ := L ((0 : Y), v₀) - L (p, t)
    have hd : 0 < d := sub_pos.mpr h_lt
    set δ : ℝ := L ((0 : Y), M') - L ((0 : Y), v₀)
    have hδ : 0 < δ := sub_pos.mpr (hL ((0 : Y), M') h_int_M')
    have h_denom : 0 < d + 2 * δ := by linarith
    let a : ℝ := d / (d + 2 * δ)
    let b : ℝ := 2 * δ / (d + 2 * δ)
    have ha : 0 < a := div_pos hd h_denom
    have hb : 0 ≤ b := div_nonneg (by linarith) h_denom.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, div_self h_denom.ne']
    have h_comb : a • ((0 : Y), M') + b • (p, t) ∈ interior E_h :=
      hEh_conv.combo_interior_self_mem_interior h_int_M' hpt ha hb hab
    have h_sep := hL _ h_comb
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h_sep
    have h_diff1 : L ((0 : Y), M') = L ((0 : Y), v₀) + δ := by dsimp [δ]; ring
    have h_diff2 : L (p, t) = L ((0 : Y), v₀) - d := by dsimp [d]; ring
    have h_bd : b * d = 2 * (a * δ) := by dsimp [a, b]; ring
    have h_rhs :
        a * L ((0 : Y), M') + b * L (p, t) = L ((0 : Y), v₀) + a * δ - b * d := by
      rw [h_diff1, h_diff2]
      calc
        a * (L ((0 : Y), v₀) + δ) + b * (L ((0 : Y), v₀) - d) =
            (a + b) * L ((0 : Y), v₀) + a * δ - b * d := by ring
        _ = L ((0 : Y), v₀) + a * δ - b * d := by rw [hab, one_mul]
    rw [h_rhs, h_bd] at h_sep
    have haδ : 0 < a * δ := mul_pos ha hδ
    linarith
  refine ⟨(-α⁻¹) • ψ, ?_⟩
  refine ⟨by rw [← hv₀]; exact EReal.coe_ne_bot v₀, by rw [← hv₀]; exact EReal.coe_ne_top v₀, ?_⟩
  intro p
  rcases eq_or_ne (h p) ⊤ with hp_top | hp_top
  · rw [hp_top]
    exact le_top
  lift h p to ℝ using ⟨hp_top, hh.1 p⟩ with vp hvp
  have h_mem : (p, vp) ∈ E_h := by simp [E_h, ← hvp]
  have h_ineq := hL_le (p, vp) h_mem
  rw [hL_decomp 0 v₀, hL_decomp p vp, map_zero, zero_add] at h_ineq
  have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
  have h_mul := mul_le_mul_of_nonneg_left h_ineq hα_inv.le
  have h_cancel_0 : α⁻¹ * (α * v₀) = v₀ := by
    calc
      α⁻¹ * (α * v₀) = (α⁻¹ * α) * v₀ := by ring
      _ = v₀ := by rw [inv_mul_cancel₀ hα.ne', one_mul]
  have h_cancel_p : α⁻¹ * (ψ p + α * vp) = α⁻¹ * ψ p + vp := by
    calc
      α⁻¹ * (ψ p + α * vp) = α⁻¹ * ψ p + (α⁻¹ * α) * vp := by ring
      _ = α⁻¹ * ψ p + vp := by rw [inv_mul_cancel₀ hα.ne', one_mul]
  rw [h_cancel_0, h_cancel_p] at h_mul
  rw [← hv₀, sub_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [smul_apply, smul_eq_mul]
  linarith

/-- Given a subgradient `p_star ∈ ∂h(0)` of the cone perturbation value function at a primal
minimizer `u_bar ∈ A` (`h 0 = J u_bar`), `-p_star` lies in the dual cone `K*` and satisfies
`J u_bar ≤ J u + (-p_star) (B u)` for all `u ∈ A`. -/
private theorem neg_subgradient_mem_dual_and_lagrangian_le {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} {K : PointedCone ℝ Y} {J : V → ℝ} {B : V → Y}
    {u_bar : V} (hu_barA : u_bar ∈ A)
    {p_star : StrongDual ℝ Y}
    (hp_sub : ∀ p : Y, ((J u_bar : ℝ) : EReal) + (p_star (p - 0) : EReal) ≤
      ⨅ u ∈ {u ∈ A | p - B u ∈ K}, (J u : EReal)) :
    (-p_star ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y)) ∧
      (∀ u ∈ A, J u_bar ≤ J u + (-p_star) (B u)) := by
  have h_supp : ∀ u ∈ A, ∀ p : Y, p - B u ∈ K → J u_bar + p_star p ≤ J u := by
    intro u huA p hpK
    have hle : ((J u_bar + p_star p : ℝ) : EReal) ≤ (J u : EReal) := by
      calc
        ((J u_bar + p_star p : ℝ) : EReal) =
            (J u_bar : EReal) + (p_star (p - 0) : EReal) := by simp [EReal.coe_add]
        _ ≤ ⨅ w ∈ {w ∈ A | p - B w ∈ K}, (J w : EReal) := hp_sub p
        _ ≤ (J u : EReal) := iInf₂_le u ⟨huA, hpK⟩
    exact EReal.coe_le_coe_iff.mp hle
  refine ⟨?_, ?_⟩
  · intro k hk
    change 0 ≤ (-p_star) k
    simp only [neg_apply]
    by_contra! hk_neg
    have hk_pos : 0 < p_star k := neg_neg_iff_pos.mp hk_neg
    let t : ℝ := max 1 ((-p_star (B u_bar) + 1) / p_star k)
    have ht_nonneg : 0 ≤ t := zero_le_one.trans (le_max_left _ _)
    have ht_gt : (-p_star (B u_bar) + 1) / p_star k ≤ t := le_max_right _ _
    have hpK : (B u_bar + t • k) - B u_bar ∈ K := by
      rw [add_sub_cancel_left]
      exact K.smul_mem ht_nonneg hk
    have hineq := h_supp u_bar hu_barA (B u_bar + t • k) hpK
    rw [map_add, map_smul, smul_eq_mul] at hineq
    have hmul := (div_le_iff₀ hk_pos).mp ht_gt
    linarith
  · intro u huA
    have hp0 : B u - B u ∈ K := by
      rw [sub_self]
      exact K.zero_mem
    have hineq := h_supp u huA (B u) hp0
    simp only [neg_apply]
    linarith

/-! ### Main results (Ekeland and Témam, Section III.5) -/

/-- **Lemma III.5.1** (Ekeland and Témam 1999, Chapter III, Section 5, pp. 64–65): let `A ⊆ V` be
closed and convex, `K` a closed pointed convex cone in `Y` defining the cone preorder
`B u ≤ p ↔ p - B u ∈ K`, and `B : V → Y` convex on `A` with respect to `K` (`(5.11)`) and
scalarwise lower semicontinuous on `A` against the dual cone `K*` (`(5.12)`). Then:
(i) for every `p ∈ Y`, the perturbed feasible set `C_p = {u ∈ A | p - B u ∈ K}` is closed and
convex in `V`; and
(ii) the joint constraint set `C = {(u, p) ∈ V × Y | u ∈ A ∧ p - B u ∈ K}` is closed and convex in
`V × Y`. -/
theorem isClosed_convex_coneConstraint_sets {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (K : PointedCone ℝ Y) (hK_closed : IsClosed (K : Set Y))
    (B : V → Y)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ K)
    (hB_lsc : ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
      LowerSemicontinuousOn (fun u => q (B u)) A) :
    (∀ p : Y, IsClosed {u ∈ A | p - B u ∈ K} ∧ Convex ℝ {u ∈ A | p - B u ∈ K}) ∧
      IsClosed {w : V × Y | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} ∧
      Convex ℝ {w : V × Y | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} := by
  have hC_closed : IsClosed {w : V × Y | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} := by
    have hC_eq :
        {w : V × Y | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} =
          ⋂ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
            {w : V × Y | w.1 ∈ A ∧ q (B w.1) ≤ q w.2} := by
      ext ⟨u, p⟩
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · rintro ⟨huA, hpB⟩ q hq
        refine ⟨huA, ?_⟩
        have hnonneg : 0 ≤ q (p - B u) := hq hpB
        rw [map_sub] at hnonneg
        linarith
      · intro h
        have huA : u ∈ A :=
          (h 0 (PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y)).zero_mem).1
        refine ⟨huA, (mem_pointedCone_iff_forall_dual_nonneg K hK_closed (p - B u)).mpr ?_⟩
        intro q hq
        have hle := (h q hq).2
        rw [map_sub]
        linarith
    rw [hC_eq]
    refine isClosed_biInter fun q hq => ?_
    have hepi : IsClosed {z : V × ℝ | z.1 ∈ A ∧ q (B z.1) ≤ z.2} :=
      (lowerSemicontinuousOn_iff_isClosed_epigraph hA_closed).mp (hB_lsc q hq)
    exact hepi.preimage (continuous_fst.prodMk (q.continuous.comp continuous_snd))
  have hC_conv : Convex ℝ {w : V × Y | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} := by
    rintro ⟨u₁, p₁⟩ ⟨hu₁A, hp₁⟩ ⟨u₂, p₂⟩ ⟨hu₂A, hp₂⟩ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk]
    refine ⟨hA_conv hu₁A hu₂A ha hb hab, ?_⟩
    have hdecomp :
        (a • p₁ + b • p₂) - B (a • u₁ + b • u₂) =
          a • (p₁ - B u₁) + b • (p₂ - B u₂) + (a • B u₁ + b • B u₂ - B (a • u₁ + b • u₂)) := by
      module
    rw [hdecomp]
    exact K.add_mem (K.add_mem (K.smul_mem ha hp₁) (K.smul_mem hb hp₂))
      (hB_conv u₁ hu₁A u₂ hu₂A a b ha hb hab)
  refine ⟨fun p => ⟨?_, ?_⟩, hC_closed, hC_conv⟩
  · exact hC_closed.preimage (continuous_id.prodMk continuous_const)
  · intro u₁ ⟨hu₁A, hp₁⟩ u₂ ⟨hu₂A, hp₂⟩ a b ha hb hab
    have hcomb := hC_conv (x := (u₁, p)) ⟨hu₁A, hp₁⟩ (y := (u₂, p)) ⟨hu₂A, hp₂⟩ ha hb hab
    have hp_eq : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
    simpa [hp_eq] using hcomb

open Classical in
/-- **Lemma III.5.2** (Ekeland and Témam 1999, Chapter III, Section 5, p. 65): under the standing
hypotheses `(5.10)–(5.12)` with `A` nonempty, closed, and convex (weakening `(5.13)` to
`A.Nonempty`, since `(u₀, B u₀)` is already feasible for `Φ`), the cone-constraint perturbation
function `Φ(u, p)` (`(5.17)` on p. 64, equivalently `Ĵ(u) + χ_C(u, p)` in `(5.22)` on p. 65)
belongs to `Γ₀(V × Y)`: it is proper, lower semicontinuous, and convex on its effective domain. -/
theorem conePerturbation_proper_lsc_convexOn {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (K : PointedCone ℝ Y) (hK_closed : IsClosed (K : Set Y))
    (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J) (hJ_lsc : LowerSemicontinuousOn J A)
    (B : V → Y)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ K)
    (hB_lsc : ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
      LowerSemicontinuousOn (fun u => q (B u)) A) :
    let Φ : V × Y → EReal :=
      fun w => if w.1 ∈ A ∧ w.2 - B w.1 ∈ K then (J w.1 : EReal) else ⊤
    IsProper Φ ∧ LowerSemicontinuous Φ ∧
      ConvexOn ℝ {w | Φ w < ⊤} (fun w => (Φ w).toReal) := by
  intro Φ
  obtain ⟨_, hC_closed, hC_conv⟩ :=
    isClosed_convex_coneConstraint_sets hA_closed hA_conv K hK_closed B hB_conv hB_lsc
  have hdom : {w : V × Y | Φ w < ⊤} = {w : V × Y | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} := by
    ext w
    dsimp [Φ]
    split_ifs with hw
    · simp [hw]
    · simp [hw]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u₀, hu₀A⟩ := hA_ne
    refine ⟨fun w => ?_, ⟨(u₀, B u₀), ?_⟩⟩
    · dsimp [Φ]
      split_ifs <;> simp
    · have h0 : B u₀ - B u₀ ∈ K := by
        rw [sub_self]
        exact K.zero_mem
      have hw₀ : (u₀, B u₀).1 ∈ A ∧ (u₀, B u₀).2 - B (u₀, B u₀).1 ∈ K := ⟨hu₀A, h0⟩
      simp [Φ, hw₀]
  · refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun t => ?_
    induction t using EReal.rec with
    | bot =>
      have hempty : Φ ⁻¹' Iic (⊥ : EReal) = ∅ := by
        ext w
        simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
        dsimp [Φ]
        split_ifs <;> simp
      rw [hempty]
      exact isClosed_empty
    | coe r =>
      have hset :
          Φ ⁻¹' Iic (r : EReal) =
            {w : V × Y | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} ∩ ({u ∈ A | J u ≤ r} ×ˢ univ) := by
        ext ⟨u, p⟩
        dsimp [Φ]
        by_cases hup : u ∈ A ∧ p - B u ∈ K
        · simp [hup]
        · simp [hup]
      rw [hset]
      exact hC_closed.inter ((isClosed_sublevel_of_lscOn hA_closed hJ_lsc r).prod isClosed_univ)
    | top =>
      simp
  · rw [hdom]
    refine ⟨hC_conv, fun w₁ hw₁ w₂ hw₂ a b ha hb hab => ?_⟩
    have hw_comb : a • w₁ + b • w₂ ∈ {w : V × Y | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} :=
      hC_conv hw₁ hw₂ ha hb hab
    rcases hw₁ with ⟨hw₁A, hw₁K⟩
    rcases hw₂ with ⟨hw₂A, hw₂K⟩
    rcases hw_comb with ⟨hwcA, hwcK⟩
    have hval₁ : (Φ w₁).toReal = J w₁.1 := by simp [Φ, hw₁A, hw₁K]
    have hval₂ : (Φ w₂).toReal = J w₂.1 := by simp [Φ, hw₂A, hw₂K]
    have hval_comb : (Φ (a • w₁ + b • w₂)).toReal = J (a • w₁.1 + b • w₂.1) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hwcA hwcK
      simp [Φ, hwcA, hwcK]
    dsimp only
    rw [hval₁, hval₂, hval_comb]
    exact hJ_conv.2 hw₁A hw₂A ha hb hab

/-- **Proposition III.5.1** (Ekeland and Témam 1999, Chapter III, Section 5, p. 66, and Definition
III.2.2, p. 51): under convexity of `A`, `J`, and `B` with respect to the pointed convex cone `K`,
Slater's interior qualification condition `(5.24)` (`∃ u₀ ∈ A, -B u₀ ∈ interior K`), and a primal
infimum strictly above `-∞` (finiteness above `+∞` follows automatically from Slater's point `u₀`),
the perturbation value function `h(p) = ⨅ u ∈ {u ∈ A | p - B u ∈ K}, (J u : EReal)` is proper,
convex on its effective domain, and subdifferentiable at `0`, i.e., problem `(5.14)` is stable.
Closedness and lower semicontinuity from `(5.10)` and `(5.12)` are not required for stability
(matching Proposition III.2.3 on p. 52). -/
theorem coneValueFunction_proper_convex_supported_of_slater {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (hA_conv : Convex ℝ A)
    (K : PointedCone ℝ Y)
    (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J)
    (B : V → Y)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ K)
    (hslater : ∃ u₀ ∈ A, -B u₀ ∈ interior (K : Set Y))
    (hfin : (⊥ : EReal) < ⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal)) :
    let h : Y → EReal := fun p => ⨅ u ∈ {u ∈ A | p - B u ∈ K}, (J u : EReal)
    IsProper h ∧ ConvexOn ℝ {p | h p < ⊤} (fun p => (h p).toReal) ∧
      (subdifferential h 0).Nonempty := by
  intro h
  obtain ⟨u₀, hu₀A, hu₀_int⟩ := hslater
  have h_nhds : {p : Y | p - B u₀ ∈ K} ∈ 𝓝 (0 : Y) := by
    have hcont : ContinuousAt (fun p : Y => p - B u₀) 0 :=
      (continuous_id.sub continuous_const).continuousAt
    refine hcont.preimage_mem_nhds ?_
    rw [zero_sub]
    exact mem_interior_iff_mem_nhds.mp hu₀_int
  obtain ⟨r, hr, hball_K⟩ := Metric.mem_nhds_iff.mp h_nhds
  let M : ℝ := J u₀
  have hh_bdd_ball : ∀ p ∈ Metric.ball (0 : Y) r, h p ≤ (M : EReal) := fun p hp =>
    iInf₂_le u₀ ⟨hu₀A, hball_K hp⟩
  have hh0_eq : h 0 = ⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal) := by
    dsimp [h]
    congr 1 with u
    simp [zero_sub]
  have hh0_lt_top : h 0 < ⊤ :=
    lt_of_le_of_lt (hh_bdd_ball 0 (Metric.mem_ball_self hr)) (EReal.coe_lt_top M)
  have hh0_gt_bot : (⊥ : EReal) < h 0 := hh0_eq.symm ▸ hfin
  have hEh_conv : Convex ℝ {z : Y × ℝ | h z.1 ≤ (z.2 : EReal)} :=
    convex_epigraph_coneValueFunction hA_conv K hJ_conv hB_conv
  have hh_ne_bot : ∀ p : Y, h p ≠ ⊥ := by
    intro p₁ hp₁_bot
    let θ : ℝ := (r / 2) / (‖p₁‖ + r)
    have h_denom : 0 < ‖p₁‖ + r := add_pos_of_nonneg_of_pos (norm_nonneg p₁) hr
    have hθ_pos : 0 < θ := div_pos (half_pos hr) h_denom
    have hθ_le_half : θ ≤ 1 / 2 := by
      dsimp [θ]
      rw [div_le_iff₀ h_denom]
      have : 0 ≤ ‖p₁‖ := norm_nonneg p₁
      linarith
    have h1_sub_θ_pos : 0 < 1 - θ := by linarith
    let p₂ : Y := (-(θ / (1 - θ))) • p₁
    have hp₂_ball : p₂ ∈ Metric.ball (0 : Y) r := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [p₂]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hθ_pos h1_sub_θ_pos)]
      have h_ratio : θ / (1 - θ) ≤ 2 * θ := by
        rw [div_le_iff₀ h1_sub_θ_pos]
        nlinarith
      calc
        (θ / (1 - θ)) * ‖p₁‖ ≤ (2 * θ) * ‖p₁‖ :=
          mul_le_mul_of_nonneg_right h_ratio (norm_nonneg p₁)
        _ = r * ‖p₁‖ / (‖p₁‖ + r) := by
          dsimp [θ]
          ring
        _ < r := by
          rw [div_lt_iff₀ h_denom]
          exact mul_lt_mul_of_pos_left (lt_add_of_pos_right ‖p₁‖ hr) hr
    lift h 0 to ℝ using ⟨hh0_lt_top.ne, hh0_gt_bot.ne'⟩ with v₀ hv₀
    have hp₂_mem : (p₂, M) ∈ {z : Y × ℝ | h z.1 ≤ (z.2 : EReal)} := hh_bdd_ball p₂ hp₂_ball
    let R : ℝ := (v₀ - (1 - θ) * M - 1) / θ
    have hp₁_mem : (p₁, R) ∈ {z : Y × ℝ | h z.1 ≤ (z.2 : EReal)} := by simp [hp₁_bot]
    have h_comb_p : θ • p₁ + (1 - θ) • p₂ = 0 := by
      dsimp [p₂]
      rw [← mul_smul, ← add_smul]
      have h_coeff : θ + (1 - θ) * -(θ / (1 - θ)) = 0 := by
        have : (1 - θ) * -(θ / (1 - θ)) = -((1 - θ) * (θ / (1 - θ))) := by ring
        rw [this, mul_div_cancel₀ _ h1_sub_θ_pos.ne', add_neg_cancel]
      rw [h_coeff, zero_smul]
    have hθ_sum : θ + (1 - θ) = 1 := by ring
    have h_comb := hEh_conv hp₁_mem hp₂_mem hθ_pos.le h1_sub_θ_pos.le hθ_sum
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, h_comb_p] at h_comb
    have h_R_calc : θ * R + (1 - θ) * M = v₀ - 1 := by
      dsimp [R]
      rw [mul_div_cancel₀ _ hθ_pos.ne']
      ring
    rw [h_R_calc, ← hv₀, EReal.coe_le_coe_iff] at h_comb
    linarith
  have hh_prop : IsProper h := ⟨hh_ne_bot, ⟨0, hh0_lt_top.ne⟩⟩
  have hh_conv : ConvexOn ℝ {p | h p < ⊤} (fun p => (h p).toReal) := by
    refine ⟨?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      have h1 : (p₁, (h p₁).toReal) ∈ {z : Y × ℝ | h z.1 ≤ (z.2 : EReal)} := by
        simp [EReal.coe_toReal hp₁.ne (hh_ne_bot p₁)]
      have h2 : (p₂, (h p₂).toReal) ∈ {z : Y × ℝ | h z.1 ≤ (z.2 : EReal)} := by
        simp [EReal.coe_toReal hp₂.ne (hh_ne_bot p₂)]
      have h_comb := hEh_conv h1 h2 ha hb hab
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h_comb
      exact lt_of_le_of_lt h_comb (EReal.coe_lt_top _)
    · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      have h1 : (p₁, (h p₁).toReal) ∈ {z : Y × ℝ | h z.1 ≤ (z.2 : EReal)} := by
        simp [EReal.coe_toReal hp₁.ne (hh_ne_bot p₁)]
      have h2 : (p₂, (h p₂).toReal) ∈ {z : Y × ℝ | h z.1 ≤ (z.2 : EReal)} := by
        simp [EReal.coe_toReal hp₂.ne (hh_ne_bot p₂)]
      have h_comb := hEh_conv h1 h2 ha hb hab
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h_comb
      have h_comb_top : h (a • p₁ + b • p₂) < ⊤ :=
        lt_of_le_of_lt h_comb (EReal.coe_lt_top _)
      rw [← EReal.coe_toReal h_comb_top.ne (hh_ne_bot _), EReal.coe_le_coe_iff] at h_comb
      simpa [smul_eq_mul] using h_comb
  exact ⟨hh_prop, hh_conv,
    subdifferential_zero_nonempty_of_bdd_ball_cone hh_prop hEh_conv hh0_lt_top hr hh_bdd_ball⟩

/-- **Proposition III.5.2** (Ekeland and Témam 1999, Chapter III, Section 5, p. 66): let `V` be a
reflexive real normed space, `A ⊆ V` closed and convex, `K` a closed pointed convex cone in `Y`,
`J : V → ℝ` convex, lower semicontinuous, and coercive on `A` (`(5.10)`, `(5.25)`), and `B : V → Y`
cone-convex (`(5.11)`) and scalarwise lower semicontinuous against `K*` (`(5.12)`; omitted by typo
in the printed theorem header on p. 66, where the proof explicitly invokes Lemma III.5.2, and
necessary for primal attainment). Under Slater's condition `(5.24)` (which also implies `(5.13)`),
both the primal problem `(5.14)` and the dual problem `(5.23)` (written with nonnegative dual
multipliers `q = -p* ∈ K*`, cf. footnote `(1)` on p. 68) admit solutions `u_bar` and `q_bar` with
zero duality gap `(5.26)` and the complementary slackness relation `q_bar (B u_bar) = 0` `(5.27)`.
-/
theorem cone_strong_duality_of_reflexive_coercive {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {A : Set V} (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (K : PointedCone ℝ Y) (hK_closed : IsClosed (K : Set Y))
    (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J) (hJ_lsc : LowerSemicontinuousOn J A)
    (B : V → Y)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ K)
    (hB_lsc : ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
      LowerSemicontinuousOn (fun u => q (B u)) A)
    (hslater : ∃ u₀ ∈ A, -B u₀ ∈ interior (K : Set Y))
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < J u) :
    ∃ (u_bar : V) (q_bar : StrongDual ℝ Y),
      u_bar ∈ A ∧ -B u_bar ∈ K ∧
      (∀ u ∈ A, -B u ∈ K → J u_bar ≤ J u) ∧
      q_bar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) ∧
      (∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
        (⨅ u ∈ A, ((J u + q (B u) : ℝ) : EReal)) ≤
          ⨅ u ∈ A, ((J u + q_bar (B u) : ℝ) : EReal)) ∧
      (⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal)) =
        (⨆ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
          ⨅ u ∈ A, ((J u + q (B u) : ℝ) : EReal)) ∧
      q_bar (B u_bar) = 0 := by
  classical
  set C₀ : Set V := {u ∈ A | -B u ∈ K}
  have hC₀_eq : C₀ = {u ∈ A | (0 : Y) - B u ∈ K} := by
    ext u
    simp [C₀, zero_sub]
  obtain ⟨hCp, _, _⟩ :=
    isClosed_convex_coneConstraint_sets hA_closed hA_conv K hK_closed B hB_conv hB_lsc
  have hC₀_closed : IsClosed C₀ := hC₀_eq ▸ (hCp 0).1
  have hC₀_conv : Convex ℝ C₀ := hC₀_eq ▸ (hCp 0).2
  obtain ⟨u₀, hu₀A, hu₀_int⟩ := hslater
  have hu₀C₀ : u₀ ∈ C₀ := ⟨hu₀A, interior_subset hu₀_int⟩
  let Fh : V → EReal := fun u => if u ∈ C₀ then (J u : EReal) else ⊤
  have hout : ∀ u, u ∉ C₀ → Fh u = ⊤ := fun u hu => by simp [Fh, hu]
  have hFh_proper : IsProper Fh := by
    refine ⟨fun u => ?_, ⟨u₀, by simp [Fh, hu₀C₀]⟩⟩
    dsimp [Fh]
    split_ifs <;> simp
  have hFh_dom : {u : V | Fh u < ⊤} = C₀ := by
    ext u
    dsimp [Fh]
    split_ifs with hu <;> simp [hu]
  have hFh_conv : ConvexOn ℝ {u | Fh u < ⊤} (fun u => (Fh u).toReal) := by
    rw [hFh_dom]
    refine ⟨hC₀_conv, fun u₁ hu₁ u₂ hu₂ a b ha hb hab => ?_⟩
    have hu_comb : a • u₁ + b • u₂ ∈ C₀ := hC₀_conv hu₁ hu₂ ha hb hab
    have hv₁ : (Fh u₁).toReal = J u₁ := by simp [Fh, hu₁]
    have hv₂ : (Fh u₂).toReal = J u₂ := by simp [Fh, hu₂]
    have hvc : (Fh (a • u₁ + b • u₂)).toReal = J (a • u₁ + b • u₂) := by simp [Fh, hu_comb]
    dsimp only
    rw [hv₁, hv₂, hvc]
    exact hJ_conv.2 hu₁.1 hu₂.1 ha hb hab
  have hFh_lsc : LowerSemicontinuous Fh := by
    refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun t => ?_
    induction t using EReal.rec with
    | bot =>
      have hempty : Fh ⁻¹' Iic (⊥ : EReal) = ∅ := by
        ext u
        simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
        dsimp [Fh]
        split_ifs <;> simp
      rw [hempty]
      exact isClosed_empty
    | coe r =>
      have hset : Fh ⁻¹' Iic (r : EReal) = C₀ ∩ {u ∈ A | J u ≤ r} := by
        ext u
        dsimp [Fh]
        by_cases hu : u ∈ C₀
        · simp [hu, hu.1]
        · simp [hu]
      rw [hset]
      exact hC₀_closed.inter (isClosed_sublevel_of_lscOn hA_closed hJ_lsc r)
    | top =>
      simp
  have hFh_coer :
      Bornology.IsBounded C₀ ∨ ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ C₀, R < ‖u‖ → (M : EReal) < Fh u := by
    refine Or.inr fun M => ?_
    obtain ⟨R, hR⟩ := hcoer M
    refine ⟨R, fun u huC₀ huR => ?_⟩
    simp only [Fh, huC₀, ↓reduceIte, EReal.coe_lt_coe_iff]
    exact hR u huC₀.1 huR
  obtain ⟨u_bar, hu_barC₀, hu_bar_min_Fh⟩ :=
    exists_minimizer_of_reflexive hV Fh hout hFh_proper hFh_conv hFh_lsc hFh_coer
  have hu_barA : u_bar ∈ A := hu_barC₀.1
  have hu_barK : -B u_bar ∈ K := hu_barC₀.2
  have hu_bar_min : ∀ u ∈ A, -B u ∈ K → J u_bar ≤ J u := by
    intro u huA huK
    have hle := hu_bar_min_Fh u ⟨huA, huK⟩
    simpa [Fh, hu_barC₀, show u ∈ C₀ from ⟨huA, huK⟩] using hle
  have h_primal_val : (⨅ u ∈ C₀, (J u : EReal)) = (J u_bar : EReal) := by
    refine le_antisymm (iInf₂_le u_bar hu_barC₀) ?_
    refine le_iInf₂ fun u hu => EReal.coe_le_coe_iff.mpr (hu_bar_min u hu.1 hu.2)
  have hfin : (⊥ : EReal) < ⨅ u ∈ C₀, (J u : EReal) := by
    rw [h_primal_val]
    exact EReal.bot_lt_coe (J u_bar)
  obtain ⟨_, _, ⟨p_star, _, _, hp_sub⟩⟩ :=
    coneValueFunction_proper_convex_supported_of_slater hA_conv K J hJ_conv B hB_conv
      ⟨u₀, hu₀A, hu₀_int⟩ hfin
  have hh0_eq :
      (⨅ u ∈ {u ∈ A | (0 : Y) - B u ∈ K}, (J u : EReal)) = (J u_bar : EReal) := by
    rw [← hC₀_eq, h_primal_val]
  have hp_sub' : ∀ p : Y, ((J u_bar : ℝ) : EReal) + (p_star (p - 0) : EReal) ≤
      ⨅ u ∈ {u ∈ A | p - B u ∈ K}, (J u : EReal) := by
    intro p
    have hp := hp_sub p
    dsimp only at hp
    rwa [hh0_eq] at hp
  obtain ⟨hq_bar_dual, h_lower⟩ :=
    neg_subgradient_mem_dual_and_lagrangian_le hu_barA hp_sub'
  set q_bar : StrongDual ℝ Y := -p_star
  have h_weak : ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
      (⨅ u ∈ A, ((J u + q (B u) : ℝ) : EReal)) ≤ (J u_bar : EReal) := by
    intro q hq
    have hq_nonpos : q (B u_bar) ≤ 0 := by
      have h0 : 0 ≤ q (-B u_bar) := hq hu_barK
      rw [map_neg] at h0
      linarith
    calc
      (⨅ u ∈ A, ((J u + q (B u) : ℝ) : EReal)) ≤ ((J u_bar + q (B u_bar) : ℝ) : EReal) :=
        iInf₂_le u_bar hu_barA
      _ ≤ (J u_bar : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
  have h_qbar_ge : (J u_bar : EReal) ≤ ⨅ u ∈ A, ((J u + q_bar (B u) : ℝ) : EReal) :=
    le_iInf₂ fun u huA => EReal.coe_le_coe_iff.mpr (h_lower u huA)
  have h_qbar_val : (⨅ u ∈ A, ((J u + q_bar (B u) : ℝ) : EReal)) = (J u_bar : EReal) :=
    le_antisymm (h_weak q_bar hq_bar_dual) h_qbar_ge
  have h_compl : q_bar (B u_bar) = 0 := by
    have hge : J u_bar ≤ J u_bar + q_bar (B u_bar) := h_lower u_bar hu_barA
    have hle : q_bar (B u_bar) ≤ 0 := by
      have h0 : 0 ≤ q_bar (-B u_bar) := hq_bar_dual hu_barK
      rw [map_neg] at h0
      linarith
    linarith
  have h_dual_val :
      (⨆ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
        ⨅ u ∈ A, ((J u + q (B u) : ℝ) : EReal)) = (J u_bar : EReal) := by
    refine le_antisymm (iSup₂_le h_weak) ?_
    rw [← h_qbar_val]
    exact le_iSup₂ (f := fun q _ => ⨅ u ∈ A, ((J u + q (B u) : ℝ) : EReal)) q_bar hq_bar_dual
  refine ⟨u_bar, q_bar, hu_barA, hu_barK, hu_bar_min, hq_bar_dual, ?_, ?_, h_compl⟩
  · intro q hq
    rw [h_qbar_val]
    exact h_weak q hq
  · rw [h_primal_val, h_dual_val]

/-- **Theorem III.5.2, Kuhn–Tucker Theorem** (Ekeland and Témam 1999, Chapter III, Section 5,
p. 69, eqs. `(5.33)–(5.37)`, with nonnegative multipliers `lam = -p ≥ 0` as noted in footnote `(1)`
on p. 68 and correcting the printed `∀ p ≥ 0` typo in `(5.36)`): let `A ⊆ V` be convex,
`J : V → ℝ` and `B₁, …, B_m : V → ℝ` convex on `A`, and assume Slater's condition `(5.34)`
(`∃ u₀ ∈ A, ∀ i, B i u₀ < 0`). Then `u_bar ∈ A` solves `inf_{u ∈ A, ∀ i, B i u ≤ 0} J(u)` if and
only if there exist multipliers `lam : Fin m → ℝ` with `lam i ≥ 0`, primal feasibility
`B i u_bar ≤ 0`, complementary slackness `lam i * B i u_bar = 0`, and `u_bar` minimizing the
Lagrangian `u ↦ J u + ∑ i, lam i * B i u` over `A`. -/
theorem kuhn_tucker {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    {A : Set V} (hA_conv : Convex ℝ A)
    (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J)
    (B : Fin m → V → ℝ) (hB_conv : ∀ i, ConvexOn ℝ A (B i))
    (hslater : ∃ u₀ ∈ A, ∀ i, B i u₀ < 0)
    {u_bar : V} (hu_bar : u_bar ∈ A) :
    ((∀ i, B i u_bar ≤ 0) ∧ ∀ u ∈ A, (∀ i, B i u ≤ 0) → J u_bar ≤ J u) ↔
      ∃ lam : Fin m → ℝ,
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, B i u_bar ≤ 0) ∧
        (∀ i, lam i * B i u_bar = 0) ∧
        ∀ u ∈ A, J u_bar + ∑ i, lam i * B i u_bar ≤ J u + ∑ i, lam i * B i u := by
  constructor
  · rintro ⟨hBu_bar, hopt⟩
    let K : PointedCone ℝ (Fin m → ℝ) := PointedCone.positive ℝ (Fin m → ℝ)
    let B_vec : V → (Fin m → ℝ) := fun u i => B i u
    have hB_vec_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • B_vec u + b • B_vec v - B_vec (a • u + b • v) ∈ K := by
      intro u huA v hvA a b ha hb hab i
      change 0 ≤ a * B i u + b * B i v - B i (a • u + b • v)
      have hi := (hB_conv i).2 huA hvA ha hb hab
      simp only [smul_eq_mul] at hi
      linarith
    obtain ⟨u₀, hu₀A, hu₀_neg⟩ := hslater
    have hslater_cone : ∃ w₀ ∈ A, -B_vec w₀ ∈ interior (K : Set (Fin m → ℝ)) := by
      refine ⟨u₀, hu₀A, ?_⟩
      rw [mem_interior_iff_mem_nhds]
      have hK_eq : (K : Set (Fin m → ℝ)) = ⋂ i : Fin m, (fun p : Fin m → ℝ => p i) ⁻¹' Ici 0 := by
        ext p
        simp [K, Pi.le_def]
      rw [hK_eq, Filter.iInter_mem]
      intro i
      refine (continuous_apply i).continuousAt.preimage_mem_nhds ?_
      exact Ici_mem_nhds (neg_pos.mpr (hu₀_neg i))
    have hu_bar_K : -B_vec u_bar ∈ K := fun i => neg_nonneg.mpr (hBu_bar i)
    have h_primal_val :
        (⨅ u ∈ {u ∈ A | -B_vec u ∈ K}, (J u : EReal)) = (J u_bar : EReal) := by
      refine le_antisymm (iInf₂_le u_bar ⟨hu_bar, hu_bar_K⟩) ?_
      refine le_iInf₂ fun u ⟨huA, huK⟩ => EReal.coe_le_coe_iff.mpr ?_
      exact hopt u huA fun i => neg_nonneg.mp (huK i)
    have hfin : (⊥ : EReal) < ⨅ u ∈ {u ∈ A | -B_vec u ∈ K}, (J u : EReal) := by
      rw [h_primal_val]
      exact EReal.bot_lt_coe (J u_bar)
    obtain ⟨_, _, ⟨p_star, _, _, hp_sub⟩⟩ :=
      coneValueFunction_proper_convex_supported_of_slater hA_conv K J hJ_conv B_vec hB_vec_conv
        hslater_cone hfin
    have hh0_eq :
        (⨅ u ∈ {u ∈ A | (0 : Fin m → ℝ) - B_vec u ∈ K}, (J u : EReal)) = (J u_bar : EReal) := by
      have hset : {u ∈ A | (0 : Fin m → ℝ) - B_vec u ∈ K} = {u ∈ A | -B_vec u ∈ K} := by
        ext u
        simp [zero_sub]
      rw [hset, h_primal_val]
    have hp_sub' : ∀ p : Fin m → ℝ,
        ((J u_bar : ℝ) : EReal) + (p_star (p - 0) : EReal) ≤
          ⨅ u ∈ {u ∈ A | p - B_vec u ∈ K}, (J u : EReal) := by
      intro p
      have hp := hp_sub p
      dsimp only at hp
      rwa [hh0_eq] at hp
    obtain ⟨hq_dual, h_lower⟩ := neg_subgradient_mem_dual_and_lagrangian_le hu_bar hp_sub'
    let q_bar : StrongDual ℝ (Fin m → ℝ) := -p_star
    let lam : Fin m → ℝ := fun i => q_bar (Pi.single i 1)
    have hq_apply : ∀ p : Fin m → ℝ, q_bar p = ∑ i : Fin m, lam i * p i := by
      intro p
      conv_lhs => rw [← Finset.univ_sum_single p]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsingle : Pi.single i (p i) = p i • Pi.single i (1 : ℝ) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      rw [hsingle, map_smul, smul_eq_mul, mul_comm]
    have hlam_nonneg : ∀ i : Fin m, 0 ≤ lam i := by
      intro i
      have he_mem : Pi.single i (1 : ℝ) ∈ K := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      exact hq_dual he_mem
    have h_term_nonpos : ∀ i : Fin m, lam i * B i u_bar ≤ 0 := fun i =>
      mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (hBu_bar i)
    have h_sum_nonneg : 0 ≤ ∑ i : Fin m, lam i * B i u_bar := by
      have h0 := h_lower u_bar hu_bar
      rw [hq_apply (B_vec u_bar)] at h0
      linarith
    have h_sum_zero : ∑ i : Fin m, lam i * B i u_bar = 0 :=
      le_antisymm (Finset.sum_nonpos fun i _ => h_term_nonpos i) h_sum_nonneg
    have hcompl : ∀ i : Fin m, lam i * B i u_bar = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ => h_term_nonpos j).mp h_sum_zero i
        (Finset.mem_univ i)
    refine ⟨lam, hlam_nonneg, hBu_bar, hcompl, fun u huA => ?_⟩
    rw [h_sum_zero, add_zero]
    have hu := h_lower u huA
    rwa [hq_apply (B_vec u)] at hu
  · rintro ⟨lam, hlam_nonneg, hBu_bar, hcompl, hL_min⟩
    refine ⟨hBu_bar, fun u huA hBu => ?_⟩
    have h_sum_bar : ∑ i : Fin m, lam i * B i u_bar = 0 :=
      Finset.sum_eq_zero fun i _ => hcompl i
    have h_sum_u : ∑ i : Fin m, lam i * B i u ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (hBu i)
    have hmin := hL_min u huA
    linarith

end AnalysisBase.Convex

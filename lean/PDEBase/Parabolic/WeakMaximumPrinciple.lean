/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.SecondOrderTest

/-!
# Classical weak maximum and comparison principles for second-order parabolic equations

This module proves the classical parabolic weak maximum principle (`c = 0`), the weak maximum
principle with nonnegative zeroth-order coefficient (`c ≥ 0`), and the classical parabolic
comparison principle on bounded space-time cylinders `U × (0, T]`, following L. C. Evans,
*Partial Differential Equations*, 2nd ed., §7.1.4, Theorems 8 and 9 (pp. 389–391).

## Main declarations

* `PDEBase.Parabolic.weak_maximum_principle`: Evans §7.1.4, Theorem 8
  (`Parabolic-Weak-Maximum-Principle`).
* `PDEBase.Parabolic.weak_maximum_principle_nonneg_zeroth_order`: Evans §7.1.4, Theorem 9
  (`Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order`).
* `PDEBase.Parabolic.classical_comparison`: classical parabolic comparison principle
  (`Parabolic-Classical-Comparison`).
-/

open Set Filter Topology InnerProductSpace Metric TensorProduct
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

/-! ### Private one-sided time-derivative test and parabolic cylinder geometry -/

/-- If `ψ : ℝ → ℝ` attains its maximum on `[0, T]` at `t₀ ∈ (0, T]`, then any derivative `d'` of
`ψ` within `(0, T]` at `t₀` is nonnegative. -/
private theorem nonneg_of_hasDerivWithinAt_Ioc_of_isMaxOn {ψ : ℝ → ℝ} {T t₀ d' : ℝ}
    (ht₀ : t₀ ∈ Ioc (0 : ℝ) T) (hmax : ∀ s ∈ Icc (0 : ℝ) T, ψ s ≤ ψ t₀)
    (hd : HasDerivWithinAt ψ d' (Ioc 0 T) t₀) : 0 ≤ d' := by
  have hsub : Ioo (0 : ℝ) t₀ ⊆ Ioc 0 T \ {t₀} := fun s hs =>
    ⟨⟨hs.1, hs.2.le.trans ht₀.2⟩, ne_of_lt hs.2⟩
  have hIoo_mem : Ioo (0 : ℝ) t₀ ∈ 𝓝[<] t₀ :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Iio t₀) (Ioi_mem_nhds ht₀.1)) fun _ hs =>
      ⟨hs.2, hs.1⟩
  have hle_nhds : 𝓝[<] t₀ ≤ 𝓝[Ioc 0 T \ {t₀}] t₀ := by
    rw [nhdsWithin_le_iff]
    exact Filter.mem_of_superset hIoo_mem hsub
  have hslope : Tendsto (slope ψ t₀) (𝓝[<] t₀) (𝓝 d') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left hle_nhds
  refine ge_of_tendsto hslope ?_
  filter_upwards [hIoo_mem] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax s ⟨hs.1.le, hs.2.le.trans ht₀.2⟩))
    (sub_nonpos.mpr hs.2.le)

private theorem closure_cylinder_eq {X : Type*} [TopologicalSpace X] {U : Set X} {T : ℝ}
    (hT : 0 < T) : closure (U ×ˢ Ioc (0 : ℝ) T) = closure U ×ˢ Icc (0 : ℝ) T := by
  rw [closure_prod_eq, closure_Ioc hT.ne]

private theorem parabolicBoundary_subset_closure {X : Type*} [TopologicalSpace X] {U : Set X}
    {T : ℝ} (hT : 0 < T) :
    closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T ⊆ closure (U ×ˢ Ioc (0 : ℝ) T) := by
  rw [closure_cylinder_eq hT]
  rintro ⟨x, t⟩ (⟨hx, ht⟩ | ⟨hx, ht⟩)
  · simp only [mem_singleton_iff] at ht
    subst ht
    exact ⟨hx, left_mem_Icc.mpr hT.le⟩
  · exact ⟨frontier_subset_closure hx, ht⟩

private theorem mem_cylinder_or_parabolicBoundary {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) {T : ℝ} (hT : 0 < T) {p : X × ℝ} (hp : p ∈ closure (U ×ˢ Ioc (0 : ℝ) T)) :
    p ∈ U ×ˢ Ioc (0 : ℝ) T ∨ p ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T := by
  rcases p with ⟨x, t⟩
  rw [closure_cylinder_eq hT] at hp
  rcases hp with ⟨hx, ht⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact Or.inr (Or.inl ⟨hx, rfl⟩)
  · by_cases hxU : x ∈ U
    · exact Or.inl ⟨hxU, ht_pos, ht.2⟩
    · refine Or.inr (Or.inr ⟨⟨hx, ?_⟩, ht⟩)
      rwa [hU.interior_eq]

private theorem isCompact_closure_cylinder {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U) {T : ℝ} (hT : 0 < T) :
    IsCompact (closure (U ×ˢ Ioc (0 : ℝ) T)) := by
  rw [closure_cylinder_eq hT]
  exact hUb.isCompact_closure.prod isCompact_Icc

private theorem isCompact_parabolicBoundary {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U) (T : ℝ) :
    IsCompact (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T) :=
  (hUb.isCompact_closure.prod isCompact_singleton).union
    ((hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod
      isCompact_Icc)

private theorem parabolicBoundary_nonempty {X : Type*} [TopologicalSpace X] {U : Set X}
    (hUne : U.Nonempty) (T : ℝ) :
    (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T).Nonempty := by
  rcases hUne with ⟨x₀, hx₀⟩
  exact ⟨(x₀, 0), Or.inl ⟨subset_closure hx₀, rfl⟩⟩

private theorem sSup_closure_eq_sSup_parabolicBoundary {X : Type*} [TopologicalSpace X]
    {U : Set X} {T : ℝ} (hT : 0 < T) {u : X × ℝ → ℝ} {q : X × ℝ}
    (hq : q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T)
    (hmax : ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u p ≤ u q) :
    sSup (u '' closure (U ×ˢ Ioc (0 : ℝ) T)) =
      sSup (u '' (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T)) := by
  have hg_cl : IsGreatest (u '' closure (U ×ˢ Ioc (0 : ℝ) T)) (u q) :=
    ⟨⟨q, parabolicBoundary_subset_closure hT hq, rfl⟩, by
      rintro _ ⟨p, hp, rfl⟩
      exact hmax p hp⟩
  have hg_bd : IsGreatest (u '' (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T)) (u q) :=
    ⟨⟨q, hq, rfl⟩, by
      rintro _ ⟨p, hp, rfl⟩
      exact hmax p (parabolicBoundary_subset_closure hT hp)⟩
  rw [hg_cl.csSup_eq, hg_bd.csSup_eq]

private theorem sInf_closure_eq_sInf_parabolicBoundary {X : Type*} [TopologicalSpace X]
    {U : Set X} {T : ℝ} (hT : 0 < T) {u : X × ℝ → ℝ} {q : X × ℝ}
    (hq : q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T)
    (hmin : ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u q ≤ u p) :
    sInf (u '' closure (U ×ˢ Ioc (0 : ℝ) T)) =
      sInf (u '' (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T)) := by
  have hl_cl : IsLeast (u '' closure (U ×ˢ Ioc (0 : ℝ) T)) (u q) :=
    ⟨⟨q, parabolicBoundary_subset_closure hT hq, rfl⟩, by
      rintro _ ⟨p, hp, rfl⟩
      exact hmin p hp⟩
  have hl_bd : IsLeast (u '' (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T)) (u q) :=
    ⟨⟨q, hq, rfl⟩, by
      rintro _ ⟨p, hp, rfl⟩
      exact hmin p (parabolicBoundary_subset_closure hT hp)⟩
  rw [hl_cl.csInf_eq, hl_bd.csInf_eq]

/-! ### Private subsolution maximum cores (`c = 0` and `c ≥ 0`) -/

private theorem subsolution_max_attained_on_parabolicBoundary {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) {T : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ}
    (hsymm : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ i j, a p i j = a p j i)
    (hpsd : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => u (x, t)) U)
    (hut : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (closure (U ×ˢ Ioc 0 T)))
    (hsub : ∀ p ∈ U ×ˢ Ioc 0 T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        ∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1) ≤ 0) :
    ∃ q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T,
      ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u p ≤ u q := by
  let Γ := closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T
  have hΓ_cpt : IsCompact Γ := isCompact_parabolicBoundary hUb T
  have hΓ_ne : Γ.Nonempty := parabolicBoundary_nonempty hUne T
  obtain ⟨q, hqΓ, hq_max⟩ :=
    hΓ_cpt.exists_isMaxOn hΓ_ne (huc.mono (parabolicBoundary_subset_closure hT))
  refine ⟨q, hqΓ, fun p hp => ?_⟩
  by_contra hlt_not
  have hlt : u q < u p := lt_of_not_ge hlt_not
  set ε : ℝ := (u p - u q) / (2 * (T + 1))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
  let uε : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun r => u r - ε * r.2
  have huε_cont : ContinuousOn uε (closure (U ×ˢ Ioc 0 T)) :=
    huc.sub (continuousOn_const.mul continuous_snd.continuousOn)
  have hcl_cpt : IsCompact (closure (U ×ˢ Ioc 0 T)) := isCompact_closure_cylinder hUb hT
  obtain ⟨r, hr_cl, hr_max⟩ :=
    hcl_cpt.exists_isMaxOn ⟨p, hp⟩ huε_cont
  have hp_time : p.2 ∈ Icc (0 : ℝ) T := ((closure_cylinder_eq hT).subset hp).2
  have hr_time : r.2 ∈ Icc (0 : ℝ) T := ((closure_cylinder_eq hT).subset hr_cl).2
  have hur_gt : u q < u r := by
    have h1 : uε p ≤ uε r := hr_max hp
    have h2 : ε * p.2 ≤ (u p - u q) / 2 := by
      have hpT : p.2 ≤ T + 1 := by linarith [hp_time.2]
      calc
        ε * p.2 ≤ ε * (T + 1) := mul_le_mul_of_nonneg_left hpT hε_pos.le
        _ = (u p - u q) / 2 := by
          simp only [ε]
          field_simp
    have h3 : 0 ≤ ε * r.2 := mul_nonneg hε_pos.le hr_time.1
    dsimp [uε] at h1
    linarith
  rcases mem_cylinder_or_parabolicBoundary hU hT hr_cl with hr_in | hr_bd
  · rcases r with ⟨x₀, t₀⟩
    have hx₀ : x₀ ∈ U := hr_in.1
    have ht₀ : t₀ ∈ Ioc 0 T := hr_in.2
    have hg_max : IsLocalMax (fun x => u (x, t₀)) x₀ := by
      refine Filter.eventually_of_mem (hU.mem_nhds hx₀) fun x hx => ?_
      have h := hr_max (a := (x, t₀)) (subset_closure ⟨hx, ht₀⟩)
      dsimp [uε] at h
      linarith
    have hg_reg : ContDiffAt ℝ 2 (fun x => u (x, t₀)) x₀ :=
      (hux t₀ ht₀).contDiffAt (hU.mem_nhds hx₀)
    have hL_nonneg := spatial_operator_nonneg_of_isLocalMax (hsymm (x₀, t₀) hr_in)
      (hpsd (x₀, t₀) hr_in) hg_reg hg_max (β := b (x₀, t₀))
    have ht_max : ∀ s ∈ Icc (0 : ℝ) T, uε (x₀, s) ≤ uε (x₀, t₀) := fun s hs =>
      hr_max (a := (x₀, s)) (by rw [closure_cylinder_eq hT]; exact ⟨subset_closure hx₀, hs⟩)
    have ht_diff : HasDerivWithinAt (fun s => u (x₀, s))
        (derivWithin (fun s => u (x₀, s)) (Ioc 0 T) t₀) (Ioc 0 T) t₀ :=
      ((hut x₀ hx₀).differentiableOn one_ne_zero t₀ ht₀).hasDerivWithinAt
    have huε_diff : HasDerivWithinAt (fun s => uε (x₀, s))
        (derivWithin (fun s => u (x₀, s)) (Ioc 0 T) t₀ - ε) (Ioc 0 T) t₀ :=
      (ht_diff.sub ((hasDerivWithinAt_id t₀ (Ioc 0 T)).const_mul ε)).congr_deriv (by ring)
    have ht_ge : 0 ≤ derivWithin (fun s => u (x₀, s)) (Ioc 0 T) t₀ - ε :=
      nonneg_of_hasDerivWithinAt_Ioc_of_isMaxOn ht₀ ht_max huε_diff
    have hpde := hsub (x₀, t₀) hr_in
    linarith
  · exact absurd (hq_max hr_bd) (not_le_of_gt hur_gt)

private theorem subsolution_max_le_posPart_on_parabolicBoundary {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) {T : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsymm : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ i j, a p i j = a p j i)
    (hpsd : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (hc_nonneg : ∀ p ∈ U ×ˢ Ioc 0 T, 0 ≤ c p)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => u (x, t)) U)
    (hut : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (closure (U ×ˢ Ioc 0 T)))
    (hsub : ∀ p ∈ U ×ˢ Ioc 0 T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) +
        c p * u p ≤ 0) :
    ∃ q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T,
      ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u p ≤ max (u q) 0 := by
  let Γ := closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T
  have hΓ_cpt : IsCompact Γ := isCompact_parabolicBoundary hUb T
  have hΓ_ne : Γ.Nonempty := parabolicBoundary_nonempty hUne T
  obtain ⟨q, hqΓ, hq_max⟩ :=
    hΓ_cpt.exists_isMaxOn hΓ_ne (huc.mono (parabolicBoundary_subset_closure hT))
  refine ⟨q, hqΓ, fun p hp => ?_⟩
  by_contra hlt_not
  set Mq : ℝ := max (u q) 0
  have hlt : Mq < u p := lt_of_not_ge hlt_not
  have hMq_nonneg : 0 ≤ Mq := le_max_right _ _
  set ε : ℝ := (u p - Mq) / (2 * (T + 1))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
  let uε : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun r => u r - ε * r.2
  have huε_cont : ContinuousOn uε (closure (U ×ˢ Ioc 0 T)) :=
    huc.sub (continuousOn_const.mul continuous_snd.continuousOn)
  have hcl_cpt : IsCompact (closure (U ×ˢ Ioc 0 T)) := isCompact_closure_cylinder hUb hT
  obtain ⟨r, hr_cl, hr_max⟩ :=
    hcl_cpt.exists_isMaxOn ⟨p, hp⟩ huε_cont
  have hp_time : p.2 ∈ Icc (0 : ℝ) T := ((closure_cylinder_eq hT).subset hp).2
  have hr_time : r.2 ∈ Icc (0 : ℝ) T := ((closure_cylinder_eq hT).subset hr_cl).2
  have hur_gt : Mq < u r := by
    have h1 : uε p ≤ uε r := hr_max hp
    have h2 : ε * p.2 ≤ (u p - Mq) / 2 := by
      have hpT : p.2 ≤ T + 1 := by linarith [hp_time.2]
      calc
        ε * p.2 ≤ ε * (T + 1) := mul_le_mul_of_nonneg_left hpT hε_pos.le
        _ = (u p - Mq) / 2 := by
          simp only [ε]
          field_simp
    have h3 : 0 ≤ ε * r.2 := mul_nonneg hε_pos.le hr_time.1
    dsimp [uε] at h1
    linarith
  rcases mem_cylinder_or_parabolicBoundary hU hT hr_cl with hr_in | hr_bd
  · rcases r with ⟨x₀, t₀⟩
    have hx₀ : x₀ ∈ U := hr_in.1
    have ht₀ : t₀ ∈ Ioc 0 T := hr_in.2
    have hg_max : IsLocalMax (fun x => u (x, t₀)) x₀ := by
      refine Filter.eventually_of_mem (hU.mem_nhds hx₀) fun x hx => ?_
      have h := hr_max (a := (x, t₀)) (subset_closure ⟨hx, ht₀⟩)
      dsimp [uε] at h
      linarith
    have hg_reg : ContDiffAt ℝ 2 (fun x => u (x, t₀)) x₀ :=
      (hux t₀ ht₀).contDiffAt (hU.mem_nhds hx₀)
    have hL_nonneg := spatial_operator_nonneg_of_isLocalMax (hsymm (x₀, t₀) hr_in)
      (hpsd (x₀, t₀) hr_in) hg_reg hg_max (β := b (x₀, t₀))
    have hc_term_nonneg : 0 ≤ c (x₀, t₀) * u (x₀, t₀) :=
      mul_nonneg (hc_nonneg (x₀, t₀) hr_in) (hMq_nonneg.trans hur_gt.le)
    have ht_max : ∀ s ∈ Icc (0 : ℝ) T, uε (x₀, s) ≤ uε (x₀, t₀) := fun s hs =>
      hr_max (a := (x₀, s)) (by rw [closure_cylinder_eq hT]; exact ⟨subset_closure hx₀, hs⟩)
    have ht_diff : HasDerivWithinAt (fun s => u (x₀, s))
        (derivWithin (fun s => u (x₀, s)) (Ioc 0 T) t₀) (Ioc 0 T) t₀ :=
      ((hut x₀ hx₀).differentiableOn one_ne_zero t₀ ht₀).hasDerivWithinAt
    have huε_diff : HasDerivWithinAt (fun s => uε (x₀, s))
        (derivWithin (fun s => u (x₀, s)) (Ioc 0 T) t₀ - ε) (Ioc 0 T) t₀ :=
      (ht_diff.sub ((hasDerivWithinAt_id t₀ (Ioc 0 T)).const_mul ε)).congr_deriv (by ring)
    have ht_ge : 0 ≤ derivWithin (fun s => u (x₀, s)) (Ioc 0 T) t₀ - ε :=
      nonneg_of_hasDerivWithinAt_Ioc_of_isMaxOn ht₀ ht_max huε_diff
    have hpde := hsub (x₀, t₀) hr_in
    linarith
  · have hle_Mq : u r ≤ Mq := (hq_max hr_bd).trans (le_max_left _ _)
    exact absurd hle_Mq (not_le_of_gt hur_gt)

private theorem psd_of_uniformlyParabolic {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {T θ : ℝ}
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ} (hθ : 0 < θ)
    (hpar : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j) :
    ∀ p ∈ U ×ˢ Ioc 0 T, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j := fun p hp ξ =>
  (mul_nonneg hθ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hpar p hp ξ)

/-! ### Public theorems -/

/-- **Weak maximum principle for second-order parabolic equations (`c = 0`)**
(`Parabolic-Weak-Maximum-Principle`,
Evans, *Partial Differential Equations*, 2nd ed., §7.1.4, Theorem 8, pp. 389–390).
On the parabolic cylinder `U_T = U × (0, T]` with `U ⊆ ℝⁿ` (`n > 0`) bounded, nonempty, and open,
and `T > 0`, let `Lu = -∑ i j, aⁱʲ ∂ᵢ∂ⱼu + ∑ i, bⁱ ∂ᵢu` have continuous symmetric coefficients
satisfying the uniform parabolicity condition `θ ∑ᵢ ξᵢ² ≤ ∑ᵢⱼ aⁱʲ ξᵢ ξⱼ` (`θ > 0`) on `U_T`. For
`u ∈ C²₁(U_T) ∩ C(Ū_T)`, let `Γ_T = (Ū × {0}) ∪ (∂U × [0, T])` be the parabolic boundary:
1. If `uₜ + Lu ≤ 0` in `U_T`, then `u` attains its maximum over `closure (U × (0, T])` on `Γ_T`,
   and `sSup (u '' closure (U × (0, T])) = sSup (u '' Γ_T)`.
2. If `uₜ + Lu ≥ 0` in `U_T`, then `u` attains its minimum over `closure (U × (0, T])` on `Γ_T`,
   and `sInf (u '' closure (U × (0, T])) = sInf (u '' Γ_T)`. -/
theorem weak_maximum_principle {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun p => a p i j) (U ×ˢ Ioc 0 T))
    (hb_cont : ∀ i, ContinuousOn (fun p => b p i) (U ×ˢ Ioc 0 T))
    (hsymm : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ i j, a p i j = a p j i)
    (hpar : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => u (x, t)) U)
    (hut : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (hux_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (U ×ˢ Ioc 0 T))
    (huxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (U ×ˢ Ioc 0 T))
    (hut_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2)
        (U ×ˢ Ioc 0 T))
    (huc : ContinuousOn u (closure (U ×ˢ Ioc 0 T))) :
    ((∀ p ∈ U ×ˢ Ioc 0 T,
        derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
          (∑ i : Fin n, ∑ j : Fin n,
            a p i j *
              fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          ∑ i : Fin n,
            b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1) ≤ 0) →
      (∃ q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T,
          ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u p ≤ u q) ∧
        sSup (u '' closure (U ×ˢ Ioc (0 : ℝ) T)) =
          sSup (u '' (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T))) ∧
    ((∀ p ∈ U ×ˢ Ioc 0 T,
        0 ≤ derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
          (∑ i : Fin n, ∑ j : Fin n,
            a p i j *
              fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          ∑ i : Fin n,
            b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) →
      (∃ q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T,
          ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u q ≤ u p) ∧
        sInf (u '' closure (U ×ˢ Ioc (0 : ℝ) T)) =
          sInf (u '' (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T))) := by
  have _ := hn; have _ := ha_cont; have _ := hb_cont
  have _ := hux_cont; have _ := huxx_cont; have _ := hut_cont
  have hpsd := psd_of_uniformlyParabolic hθ hpar
  constructor
  · intro hsub
    obtain ⟨q, hq, hmax⟩ := subsolution_max_attained_on_parabolicBoundary hU hUb hUne hT hsymm
      hpsd hux hut huc hsub
    exact ⟨⟨q, hq, hmax⟩, sSup_closure_eq_sSup_parabolicBoundary hT hq hmax⟩
  · intro hsup
    obtain ⟨q, hq, hmax⟩ := subsolution_max_attained_on_parabolicBoundary hU hUb hUne hT hsymm
      hpsd (u := fun p => -u p) (fun t ht => (hux t ht).neg) (fun x hx => (hut x hx).neg) huc.neg
      fun p hp => by
        have h := hsup p hp
        have hfn : (fun y => -u (y, p.2)) = -(fun y => u (y, p.2)) := rfl
        have hfn2 : fderiv ℝ (fun y => -u (y, p.2)) = -fderiv ℝ (fun y => u (y, p.2)) := by
          ext y v
          simp [fderiv_fun_neg]
        simp only [derivWithin.fun_neg, hfn2, fderiv_neg, neg_apply,
          fderiv_fun_neg, mul_neg, Finset.sum_neg_distrib]
        linarith
    have hmin : ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u q ≤ u p := fun p hp => by
      linarith [hmax p hp]
    exact ⟨⟨q, hq, hmin⟩, sInf_closure_eq_sInf_parabolicBoundary hT hq hmin⟩

/-- **Weak maximum principle for second-order parabolic equations with `c ≥ 0`**
(`Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order`,
Evans, *Partial Differential Equations*, 2nd ed., §7.1.4, Theorem 9, pp. 390–391).
Under the hypotheses of `weak_maximum_principle` together with a continuous coefficient `c ≥ 0` on
`U_T = U × (0, T]`, for `Lu = -∑ i j, aⁱʲ ∂ᵢ∂ⱼu + ∑ i, bⁱ ∂ᵢu + c u` and
`Γ_T = (Ū × {0}) ∪ (∂U × [0, T])`:
1. If `uₜ + Lu ≤ 0` in `U_T`, then `max_{Ū_T} u ≤ max_{Γ_T} u⁺` (`u⁺ = max(u, 0)`).
2. If `uₜ + Lu ≥ 0` in `U_T`, then `min_{Ū_T} u ≥ -max_{Γ_T} u⁻` (`u⁻ = max(-u, 0)`). -/
theorem weak_maximum_principle_nonneg_zeroth_order {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun p => a p i j) (U ×ˢ Ioc 0 T))
    (hb_cont : ∀ i, ContinuousOn (fun p => b p i) (U ×ˢ Ioc 0 T))
    (hc_cont : ContinuousOn c (U ×ˢ Ioc 0 T))
    (hsymm : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ i j, a p i j = a p j i)
    (hpar : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (hc_nonneg : ∀ p ∈ U ×ˢ Ioc 0 T, 0 ≤ c p)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => u (x, t)) U)
    (hut : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (hux_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (U ×ˢ Ioc 0 T))
    (huxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (U ×ˢ Ioc 0 T))
    (hut_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2)
        (U ×ˢ Ioc 0 T))
    (huc : ContinuousOn u (closure (U ×ˢ Ioc 0 T))) :
    ((∀ p ∈ U ×ˢ Ioc 0 T,
        derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
          (∑ i : Fin n, ∑ j : Fin n,
            a p i j *
              fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          (∑ i : Fin n,
            b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) +
          c p * u p ≤ 0) →
      (∃ q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T,
          ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u p ≤ max (u q) 0) ∧
        sSup (u '' closure (U ×ˢ Ioc (0 : ℝ) T)) ≤
          sSup ((fun p => max (u p) 0) ''
            (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T))) ∧
    ((∀ p ∈ U ×ˢ Ioc 0 T,
        0 ≤ derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
          (∑ i : Fin n, ∑ j : Fin n,
            a p i j *
              fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          (∑ i : Fin n,
            b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) +
          c p * u p) →
      (∃ q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T,
          ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), -max (-u q) 0 ≤ u p) ∧
        -sSup ((fun p => max (-u p) 0) ''
            (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T)) ≤
          sInf (u '' closure (U ×ˢ Ioc (0 : ℝ) T))) := by
  have _ := hn; have _ := ha_cont; have _ := hb_cont; have _ := hc_cont
  have _ := hux_cont; have _ := huxx_cont; have _ := hut_cont
  have hpsd := psd_of_uniformlyParabolic hθ hpar
  let Γ := closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T
  have hΓ_cpt : IsCompact Γ := isCompact_parabolicBoundary hUb T
  have hcl_ne : (closure (U ×ˢ Ioc (0 : ℝ) T)).Nonempty :=
    (parabolicBoundary_nonempty hUne T).mono (parabolicBoundary_subset_closure hT)
  constructor
  · intro hsub
    obtain ⟨q, hq, hmax⟩ := subsolution_max_le_posPart_on_parabolicBoundary hU hUb hUne hT hsymm
      hpsd hc_nonneg hux hut huc hsub
    refine ⟨⟨q, hq, hmax⟩, ?_⟩
    have hb_bd : BddAbove ((fun p => max (u p) 0) '' Γ) :=
      (hΓ_cpt.image_of_continuousOn
        ((huc.mono (parabolicBoundary_subset_closure hT)).sup continuousOn_const)).bddAbove
    have hq_le : max (u q) 0 ≤ sSup ((fun p => max (u p) 0) '' Γ) :=
      le_csSup hb_bd ⟨q, hq, rfl⟩
    refine csSup_le (hcl_ne.image u) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hmax p hp).trans hq_le
  · intro hsup
    obtain ⟨q, hq, hmax⟩ := subsolution_max_le_posPart_on_parabolicBoundary hU hUb hUne hT hsymm
      hpsd hc_nonneg (u := fun p => -u p) (fun t ht => (hux t ht).neg)
      (fun x hx => (hut x hx).neg) huc.neg fun p hp => by
        have h := hsup p hp
        have hfn2 : fderiv ℝ (fun y => -u (y, p.2)) = -fderiv ℝ (fun y => u (y, p.2)) := by
          ext y v
          simp [fderiv_fun_neg]
        simp only [derivWithin.fun_neg, hfn2, fderiv_neg, neg_apply,
          fderiv_fun_neg, mul_neg, Finset.sum_neg_distrib]
        linarith
    have hmin : ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), -max (-u q) 0 ≤ u p := fun p hp => by
      linarith [hmax p hp]
    refine ⟨⟨q, hq, hmin⟩, ?_⟩
    have hb_bd : BddAbove ((fun p => max (-u p) 0) '' Γ) :=
      (hΓ_cpt.image_of_continuousOn
        ((huc.neg.mono (parabolicBoundary_subset_closure hT)).sup continuousOn_const)).bddAbove
    have hq_le : max (-u q) 0 ≤ sSup ((fun p => max (-u p) 0) '' Γ) :=
      le_csSup hb_bd ⟨q, hq, rfl⟩
    refine le_csInf (hcl_ne.image u) ?_
    rintro _ ⟨p, hp, rfl⟩
    linarith [hmin p hp]

/-- **Classical comparison principle for second-order parabolic equations**
(`Parabolic-Classical-Comparison`,
Evans, *Partial Differential Equations*, 2nd ed., §7.1.4, corollary of Theorem 9, pp. 390–391).
Under the hypotheses of `weak_maximum_principle_nonneg_zeroth_order` (`c ≥ 0` on
`U_T = U × (0, T]`), if `u, v ∈ C²₁(U_T) ∩ C(Ū_T)` satisfy `uₜ + Lu ≤ vₜ + Lv` in `U_T` and
`u ≤ v` on the parabolic boundary `Γ_T = (Ū × {0}) ∪ (∂U × [0, T])`, then `u ≤ v` on
`closure (U × (0, T])`. -/
theorem classical_comparison {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun p => a p i j) (U ×ˢ Ioc 0 T))
    (hb_cont : ∀ i, ContinuousOn (fun p => b p i) (U ×ˢ Ioc 0 T))
    (hc_cont : ContinuousOn c (U ×ˢ Ioc 0 T))
    (hsymm : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ i j, a p i j = a p j i)
    (hpar : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (hc_nonneg : ∀ p ∈ U ×ˢ Ioc 0 T, 0 ≤ c p)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => u (x, t)) U)
    (hut : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (hux_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (U ×ˢ Ioc 0 T))
    (huxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (U ×ˢ Ioc 0 T))
    (hut_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2)
        (U ×ˢ Ioc 0 T))
    (huc : ContinuousOn u (closure (U ×ˢ Ioc 0 T)))
    (hvx : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => v (x, t)) U)
    (hvt : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => v (x, t)) (Ioc 0 T))
    (hvx_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => v (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (U ×ˢ Ioc 0 T))
    (hvxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (U ×ˢ Ioc 0 T))
    (hvt_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2)
        (U ×ˢ Ioc 0 T))
    (hvc : ContinuousOn v (closure (U ×ˢ Ioc 0 T)))
    (hpde : ∀ p ∈ U ×ˢ Ioc 0 T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        (∑ i : Fin n,
          b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) +
        c p * u p ≤
      derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        (∑ i : Fin n,
          b p i * fderiv ℝ (fun y => v (y, p.2)) p.1 (EuclideanSpace.single i 1)) +
        c p * v p)
    (hbd : ∀ p ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T, u p ≤ v p) :
    ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u p ≤ v p := by
  have _ := hn; have _ := ha_cont; have _ := hb_cont; have _ := hc_cont
  have _ := hux_cont; have _ := huxx_cont; have _ := hut_cont
  have _ := hvx_cont; have _ := hvxx_cont; have _ := hvt_cont
  have hpsd := psd_of_uniformlyParabolic hθ hpar
  have hsub_uv : ∀ p ∈ U ×ˢ Ioc 0 T,
      derivWithin (fun s => u (p.1, s) - v (p.1, s)) (Ioc 0 T) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2) - v (y, p.2))) p.1
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n,
          b p i * fderiv ℝ (fun y => u (y, p.2) - v (y, p.2)) p.1 (EuclideanSpace.single i 1)) +
        c p * (u p - v p) ≤ 0 := fun p hp => by
    have h := hpde p hp
    have hxU : p.1 ∈ U := hp.1
    have htIoc : p.2 ∈ Ioc 0 T := hp.2
    have hu_c2 : ContDiffAt ℝ 2 (fun y => u (y, p.2)) p.1 :=
      (hux p.2 htIoc).contDiffAt (hU.mem_nhds hxU)
    have hv_c2 : ContDiffAt ℝ 2 (fun y => v (y, p.2)) p.1 :=
      (hvx p.2 htIoc).contDiffAt (hU.mem_nhds hxU)
    have hu_d1 : DifferentiableAt ℝ (fun y => u (y, p.2)) p.1 := hu_c2.differentiableAt (by simp)
    have hv_d1 : DifferentiableAt ℝ (fun y => v (y, p.2)) p.1 := hv_c2.differentiableAt (by simp)
    have hu_d2 : DifferentiableAt ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 :=
      (hu_c2.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
    have hv_d2 : DifferentiableAt ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 :=
      (hv_c2.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
    have hut_d : DifferentiableWithinAt ℝ (fun s => u (p.1, s)) (Ioc 0 T) p.2 :=
      (hut p.1 hxU).differentiableOn one_ne_zero p.2 htIoc
    have hvt_d : DifferentiableWithinAt ℝ (fun s => v (p.1, s)) (Ioc 0 T) p.2 :=
      (hvt p.1 hxU).differentiableOn one_ne_zero p.2 htIoc
    have hfd_sub_ev : ∀ᶠ z in 𝓝 p.1,
        fderiv ℝ (fun y => u (y, p.2) - v (y, p.2)) z =
          fderiv ℝ (fun y => u (y, p.2)) z - fderiv ℝ (fun y => v (y, p.2)) z := by
      filter_upwards [hu_c2.eventually (by decide), hv_c2.eventually (by decide)] with z hzu hzv
      exact fderiv_fun_sub (hzu.differentiableAt (by simp)) (hzv.differentiableAt (by simp))
    have hfd2_sub : fderiv ℝ (fderiv ℝ (fun y => u (y, p.2) - v (y, p.2))) p.1 =
        fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 -
          fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 := by
      rw [Filter.EventuallyEq.fderiv_eq hfd_sub_ev, fderiv_fun_sub hu_d2 hv_d2]
    rw [derivWithin_fun_sub hut_d hvt_d, fderiv_fun_sub hu_d1 hv_d1, hfd2_sub]
    simp only [sub_apply, mul_sub, Finset.sum_sub_distrib]
    linarith
  obtain ⟨q, hq, hmax⟩ := subsolution_max_le_posPart_on_parabolicBoundary hU hUb hUne hT hsymm
    hpsd hc_nonneg (u := fun p => u p - v p)
    (fun t ht => (hux t ht).sub (hvx t ht))
    (fun x hx => (hut x hx).sub (hvt x hx))
    (huc.sub hvc) hsub_uv
  intro p hp
  have hle := hmax p hp
  have hq_nonpos : u q - v q ≤ 0 := sub_nonpos.mpr (hbd q hq)
  rw [max_eq_right hq_nonpos] at hle
  exact sub_nonpos.mp hle

end PDEBase.Parabolic

end

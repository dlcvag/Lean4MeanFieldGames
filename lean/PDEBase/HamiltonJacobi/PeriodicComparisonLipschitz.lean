/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.DoublingDerivatives
import PDEBase.HamiltonJacobi.PeriodicComparisonAux

/-!
# Comparison and uniqueness for periodic viscosity solutions when one is Lipschitz

Let `H` be `C²` on `ℝ^d × ℝ^d` and `ℤ^d`-periodic in `x`, and let `u`, `v` be continuous on
`[0, T] × ℝ^d` and `ℤ^d`-periodic in `x`, with `u` a viscosity subsolution and `v` a viscosity
supersolution of `w_t + H(x, D_x w) = 0` on `(0, T) × ℝ^d` and `u(0, ·) ≤ v(0, ·)`. If one of
`u`, `v` is Lipschitz in `x` on each time slice, then `u ≤ v` on `[0, T] × ℝ^d`. No growth
condition and no global Lipschitz bound on `H` is assumed: the Lipschitz function confines the
momenta of the doubling of variables to a ball, on which `H` is Lipschitz in `x` by periodicity.

The Hamiltonian enters the library's viscosity definitions as
`fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ E).symm p)`, the gradient being identified with
the functional `D_x φ`.

## Main declarations

* `PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_left`: comparison when the subsolution
  is spatially Lipschitz.
* `PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_right`: comparison when the supersolution
  is spatially Lipschitz, by negation.
* `PDEBase.HamiltonJacobi.periodic_viscosity_unique_of_lip_left`: two periodic viscosity solutions
  with the same initial datum agree when one is spatially Lipschitz.

The argument follows the doubling of variables of `PDEBase.HamiltonJacobi.ViscosityUniqueness`,
with the penalization `|x - y|² / (2α) + (t - s)² / (2α)`, a linear term in time and a barrier
`μ / (T - t)`. It is adapted from a formalization of arXiv:2612.09142, and uses the smooth test
functions of `PDEBase.HamiltonJacobi.isViscositySubsolution_iff_contDiffOn_infty`, since the
barrier is smooth only for `t < T`.
-/

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open PeriodicComparison

section PeriodicComparisonProof

variable {d : ℕ}

/-- There is an interior point of `(0, T) × ℝ^d` where `u > v`, if there is one in `[0, T] × ℝ^d`
and `u ≤ v` at time `0`. -/
private lemma exists_pos_interior_diff {T : ℝ} (hT : 0 < T) {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (u) (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn (v) (Icc 0 T ×ˢ univ))
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) ≤ v (0, x))
    {t_s : ℝ} (ht_s : t_s ∈ Icc 0 T) {x_s : EuclideanSpace ℝ (Fin d)}
        (hgt : v (t_s, x_s) < u (t_s, x_s)) :
    ∃ (t₁ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)), t₁ ∈ Ioo 0 T ∧ 0 < u (t₁, x₁) - v (t₁, x₁) := by
  have ht_ne0 : t_s ≠ 0 := by
    intro h0
    subst h0
    linarith [hinit x_s]
  have ht_pos : 0 < t_s := lt_of_le_of_ne ht_s.1 ht_ne0.symm
  by_cases ht_lt : t_s < T
  · exact ⟨t_s, x_s, ⟨ht_pos, ht_lt⟩, sub_pos.mpr hgt⟩
  · have ht_eq : t_s = T := le_antisymm ht_s.2 (not_lt.mp ht_lt)
    rw [ht_eq] at hgt
    have hdiff_cont : ContinuousOn (fun t : ℝ ↦ u (t, x_s) - v (t, x_s)) (Icc 0 T) :=
      (hu_cont.sub hv_cont).comp (f := fun t : ℝ ↦ (t, x_s))
        (continuous_id.prodMk (continuous_const (y := x_s))).continuousOn
        fun t ht ↦ ⟨ht, mem_univ _⟩
    have hδ_pos : 0 < (u (T, x_s) - v (T, x_s)) / 2 := half_pos (sub_pos.mpr hgt)
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousOn_iff.mp hdiff_cont T (right_mem_Icc.mpr hT.le)
      ((u (T, x_s) - v (T, x_s)) / 2) hδ_pos
    let t₁ : ℝ := max (T / 2) (T - min (T / 4) (r / 2))
    have hmin_pos : 0 < min (T / 4) (r / 2) := lt_min (by positivity) (by positivity)
    have ht₁_pos : 0 < t₁ := lt_max_of_lt_left (half_pos hT)
    have ht₁_lt : t₁ < T := max_lt (by linarith) (by linarith)
    have ht₁_dist : dist t₁ T < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt), neg_sub]
      have h1 : T - min (T / 4) (r / 2) ≤ t₁ := le_max_right _ _
      have h2 : min (T / 4) (r / 2) ≤ r / 2 := min_le_right _ _
      linarith
    have hres := hr t₁ ⟨ht₁_pos.le, ht₁_lt.le⟩ ht₁_dist
    rw [Real.dist_eq, abs_sub_lt_iff] at hres
    exact ⟨t₁, x_s, ⟨ht₁_pos, ht₁_lt⟩, by linarith [hres.2]⟩

/-- The doubled-variable objective
`u(t, x) - v(s, y) - (|x - y|² + (t - s)²) / (2α) - γ t - μ / (T - t) - μ / (T - s)`. -/
private def doubleVarObj (u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α γ μ T : ℝ)
    (q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  u (q.1.1, q.2.1) - v (q.1.2, q.2.2) -
    (1 / (2 * α)) * (‖q.2.1 - q.2.2‖ ^ 2 + (q.1.1 - q.1.2) ^ 2) -
    γ * q.1.1 - μ / (T - q.1.1) - μ / (T - q.1.2)

private lemma continuousOn_doubleVarObj {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {α γ μ T T₁ : ℝ}
    (hT₁ : T₁ < T)
    (hu_cont : ContinuousOn u (Icc 0 T₁ ×ˢ univ))
    (hv_cont : ContinuousOn v (Icc 0 T₁ ×ˢ univ)) :
    ContinuousOn (doubleVarObj u v α γ μ T) ((Icc 0 T₁ ×ˢ Icc 0 T₁) ×ˢ (univ ×ˢ univ)) := by
  have hu' : ContinuousOn
      (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ u (q.1.1, q.2.1))
      ((Icc 0 T₁ ×ˢ Icc 0 T₁) ×ˢ (univ ×ˢ univ)) :=
    hu_cont.comp (f := fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (q.1.1, q.2.1))
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd)).continuousOn
      fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
  have hv' : ContinuousOn
      (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ v (q.1.2, q.2.2))
      ((Icc 0 T₁ ×ˢ Icc 0 T₁) ×ˢ (univ ×ˢ univ)) :=
    hv_cont.comp (f := fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (q.1.2, q.2.2))
      ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)).continuousOn
      fun q hq ↦ ⟨hq.1.2, mem_univ _⟩
  have hq : Continuous (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (1 / (2 * α)) * (‖q.2.1 - q.2.2‖ ^ 2 + (q.1.1 - q.1.2) ^ 2)) :=
    (continuous_const (y := (1 / (2 * α)))).mul
      ((((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd)).norm.pow 2).add
        (((continuous_fst.comp continuous_fst).sub
          (continuous_snd.comp continuous_fst)).pow 2))
  have hlin : Continuous
      (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ γ * q.1.1) :=
    (continuous_const (y := γ)).mul (continuous_fst.comp continuous_fst)
  have hbt : ContinuousOn
      (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ μ / (T - q.1.1))
      ((Icc 0 T₁ ×ˢ Icc 0 T₁) ×ˢ (univ ×ˢ univ)) :=
    (continuousOn_const (c := μ)).div
      ((continuousOn_const (c := T)).sub
        (continuous_fst.comp continuous_fst).continuousOn)
      fun q hq ↦ sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hq.1.1.2 hT₁))
  have hbs : ContinuousOn
      (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ μ / (T - q.1.2))
      ((Icc 0 T₁ ×ˢ Icc 0 T₁) ×ˢ (univ ×ˢ univ)) :=
    (continuousOn_const (c := μ)).div
      ((continuousOn_const (c := T)).sub
        (continuous_snd.comp continuous_fst).continuousOn)
      fun q hq ↦ sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hq.1.2.2 hT₁))
  exact ((((hu'.sub hv').sub hq.continuousOn).sub hlin.continuousOn).sub hbt).sub hbs

/-- The objective of the doubling of variables attains a global maximum on `[0, T₁]²` in the
time variables, by periodicity and the penalization of large `|x - y|`. -/
private lemma exists_doubleVarObj_global_max {T T₁ t₁ δ₀ M α γ μ R : ℝ}
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    (hT₁_lt_T : T₁ < T) (ht₁ : t₁ ∈ Ioo 0 T) (ht₁_le : t₁ ≤ T₁) (hδ₀_pos : 0 < δ₀)
    (hR : 0 < R) (hR_sq : 4 * M + 1 ≤ R ^ 2) (hα : 0 < α) (hα_le1 : α ≤ 1)
    (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (hu_cont : ContinuousOn (u) (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn (v) (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x)))
    (hv_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (t, x)))
    (huv_bd : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d), u (t, x) - v (s, y) ≤
        2 * M)
    (hΦ_pt₁ : δ₀ / 2 ≤
      doubleVarObj u v α γ μ T ((t₁, t₁), (x₁ - floorShift x₁, x₁ - floorShift x₁))) :
    ∃ (tM sM : ℝ) (xM yM : EuclideanSpace ℝ (Fin d)),
      tM ∈ Icc 0 T₁ ∧ sM ∈ Icc 0 T₁ ∧
      δ₀ / 2 ≤ doubleVarObj u v α γ μ T ((tM, sM), (xM, yM)) ∧
      ∀ t ∈ Icc 0 T₁, ∀ s ∈ Icc 0 T₁, ∀ x y : EuclideanSpace ℝ (Fin d),
        doubleVarObj u v α γ μ T ((t, s), (x, y)) ≤
          doubleVarObj u v α γ μ T ((tM, sM), (xM, yM)) := by
  let K : Set ((ℝ × ℝ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
    (Icc 0 T₁ ×ˢ Icc 0 T₁) ×ˢ
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d) ×ˢ closedBall
          (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d + R))
  have hK_cpt : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let x₁' : EuclideanSpace ℝ (Fin d) := x₁ - floorShift x₁
  have hx₁'_cube : x₁' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d) := by
    rw [mem_closedBall, dist_zero_right]
    exact norm_sub_floorShift_le x₁
  have hx₁'_ball : x₁' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d + R) := by
    rw [mem_closedBall, dist_zero_right]
    have h := norm_sub_floorShift_le x₁
    linarith
  have hpt₁_mem : ((t₁, t₁), (x₁', x₁')) ∈ K :=
    ⟨⟨⟨ht₁.1.le, ht₁_le⟩, ⟨ht₁.1.le, ht₁_le⟩⟩, ⟨hx₁'_cube, hx₁'_ball⟩⟩
  have hK_ne : K.Nonempty := ⟨_, hpt₁_mem⟩
  have hIcc_sub : ∀ {t : ℝ}, t ∈ Icc 0 T₁ → t ∈ Icc 0 T := fun ht ↦ ⟨ht.1, ht.2.trans hT₁_lt_T.le⟩
  have hu_cont₁ : ContinuousOn (u) (Icc 0 T₁ ×ˢ univ) :=
    hu_cont.mono (prod_mono (Icc_subset_Icc_right hT₁_lt_T.le) Subset.rfl)
  have hv_cont₁ : ContinuousOn (v) (Icc 0 T₁ ×ˢ univ) :=
    hv_cont.mono (prod_mono (Icc_subset_Icc_right hT₁_lt_T.le) Subset.rfl)
  have hK_sub : K ⊆ (Icc 0 T₁ ×ˢ Icc 0 T₁) ×ˢ (univ ×ˢ univ) :=
    fun q hq ↦ ⟨hq.1, ⟨mem_univ _, mem_univ _⟩⟩
  have hΦ_cont : ContinuousOn (doubleVarObj u v α γ μ T) K :=
    (continuousOn_doubleVarObj hT₁_lt_T hu_cont₁ hv_cont₁).mono hK_sub
  obtain ⟨⟨⟨tM, sM⟩, ⟨xM, yM⟩⟩, hmem_K, hmax_K⟩ := hK_cpt.exists_isMaxOn hK_ne hΦ_cont
  have hΦ_max_ge : δ₀ / 2 ≤ doubleVarObj u v α γ μ T ((tM, sM), (xM, yM)) :=
    hΦ_pt₁.trans (@hmax_K ((t₁, t₁), (x₁', x₁')) hpt₁_mem)
  refine ⟨tM, sM, xM, yM, hmem_K.1.1, hmem_K.1.2, hΦ_max_ge, ?_⟩
  intro t ht s hs x y
  by_cases hR_lt : R < ‖x - y‖
  · have hinv_ge : 1 / 2 ≤ 1 / (2 * α) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hR_lt_sq : R ^ 2 < ‖x - y‖ ^ 2 := by nlinarith
    have hpen : 2 * M + 1 / 2 ≤ (1 / (2 * α)) * ‖x - y‖ ^ 2 := by
      have h1 : (1 / 2 : ℝ) * (4 * M + 1) ≤ (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by linarith
      have h2 : (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤ (1 / (2 * α)) * ‖x - y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_ge (sq_nonneg _)
      linarith
    have huv_xy := huv_bd t (hIcc_sub ht) s (hIcc_sub hs) x y
    have hnn1 : 0 ≤ (1 / (2 * α)) * (t - s) ^ 2 := by positivity
    have hnn2 : 0 ≤ γ * t := mul_nonneg hγ ht.1
    have hnn3 : 0 ≤ μ / (T - t) := div_nonneg hμ (sub_pos.mpr (ht.2.trans_lt hT₁_lt_T)).le
    have hnn4 : 0 ≤ μ / (T - s) := div_nonneg hμ (sub_pos.mpr (hs.2.trans_lt hT₁_lt_T)).le
    have hneg : doubleVarObj u v α γ μ T ((t, s), (x, y)) ≤ -(1 / 2) := by
      dsimp [doubleVarObj]; linarith
    linarith [hΦ_max_ge, hδ₀_pos]
  · have hxy_le : ‖x - y‖ ≤ R := not_lt.mp hR_lt
    let x' : EuclideanSpace ℝ (Fin d) := x - floorShift x
    let y' : EuclideanSpace ℝ (Fin d) := y - floorShift x
    have hx'_cube : x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d) := by
      rw [mem_closedBall, dist_zero_right]
      exact norm_sub_floorShift_le x
    have hy'_ball : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d + R) := by
      have hdiff_eq : y' - x' = y - x := by dsimp [x', y']; abel
      have hx'n : ‖x'‖ ≤ Real.sqrt d := norm_sub_floorShift_le x
      rw [mem_closedBall, dist_zero_right]
      calc ‖y'‖ = ‖x' + (y - x)‖ := by rw [← hdiff_eq, add_sub_cancel]
        _ ≤ ‖x'‖ + ‖y - x‖ := norm_add_le _ _
        _ = ‖x'‖ + ‖x - y‖ := by rw [norm_sub_rev y x]
        _ ≤ Real.sqrt d + R := add_le_add hx'n hxy_le
    have heq_obj : doubleVarObj u v α γ μ T ((t, s), (x', y')) =
        doubleVarObj u v α γ μ T ((t, s), (x, y)) := by
      have hu_eq : u (t, x') = u (t, x) := apply_sub_floorShift (hu_per t (hIcc_sub ht)) x
      have hv_eq : v (s, y') = v (s, y) := apply_sub_latticeOf (hv_per s (hIcc_sub hs)) y _
      have hdiff_eq : x' - y' = x - y := by dsimp [x', y']; abel
      dsimp [doubleVarObj]
      rw [hu_eq, hv_eq, hdiff_eq]
    rw [← heq_obj]
    exact @hmax_K ((t, s), (x', y')) ⟨⟨ht, hs⟩, ⟨hx'_cube, hy'_ball⟩⟩


/-- At a maximum point of the doubled objective, the viscosity inequalities for `u` and `v`
contradict the Lipschitz bound on `u` and the choice of `γ`. -/
private lemma contradiction_at_doubleVarObj_max
    {T T₁ δ₀ M ρu ρv L_H C_L γ μ α tM sM : ℝ} {xM yM : EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hT₁_lt_T : T₁ < T) (hδ₀ : 0 < δ₀) (hρu : 0 < ρu) (hρv : 0 < ρv)
    (hLH : 0 ≤ L_H) (hCL : 0 ≤ C_L) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 < α)
    (hα_ρu : 4 * M * α < ρu ^ 2) (hα_ρv : 4 * M * α < ρv ^ 2)
    (hT₁_bar : 2 * M + 2 ≤ μ / (T - T₁)) (hLH_err : 2 * L_H * C_L * α < γ)
    (hHc : Continuous (Function.uncurry H))
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hu_sub : IsViscositySubsolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) u)
    (hv_sup : IsViscositySupersolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) ≤ v (0, x))
    (hu_lip : ∀ t ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d), |u (t, x) - u (t, y)| ≤ C_L *
        ‖x - y‖)
    (huv_bd : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d), u (t, x) - v (s, y) ≤
        2 * M)
    (huc_u : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
      |t₁ - t₂| < ρu → ‖x₁ - x₂‖ < ρu → |u (t₁, x₁) - u (t₂, x₂)| < δ₀ / 8)
    (huc_v : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
      |t₁ - t₂| < ρv → ‖x₁ - x₂‖ < ρv → |v (t₁, x₁) - v (t₂, x₂)| < δ₀ / 8)
    (hH_lip : ∀ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ 2 * C_L → ∀ x y : EuclideanSpace ℝ (Fin d),
        |H x p - H y p| ≤ L_H * ‖x - y‖)
    (htM_Icc₁ : tM ∈ Icc 0 T₁) (hsM_Icc₁ : sM ∈ Icc 0 T₁)
    (hΦ_max_ge : δ₀ / 2 ≤ doubleVarObj u v α γ μ T ((tM, sM), (xM, yM)))
    (hmax_all : ∀ t ∈ Icc 0 T₁, ∀ s ∈ Icc 0 T₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      doubleVarObj u v α γ μ T ((t, s), (x, y)) ≤
        doubleVarObj u v α γ μ T ((tM, sM), (xM, yM))) :
    False := by
  have hT_pos : 0 < T := lt_of_le_of_lt (htM_Icc₁.1.trans htM_Icc₁.2) hT₁_lt_T
  have htM_Icc : tM ∈ Icc 0 T := ⟨htM_Icc₁.1, htM_Icc₁.2.trans hT₁_lt_T.le⟩
  have hsM_Icc : sM ∈ Icc 0 T := ⟨hsM_Icc₁.1, hsM_Icc₁.2.trans hT₁_lt_T.le⟩
  have hpen_bd : (1 / (2 * α)) * (‖xM - yM‖ ^ 2 + (tM - sM) ^ 2) ≤ 2 * M := by
    have huv := huv_bd tM htM_Icc sM hsM_Icc xM yM
    have hnn1 : 0 ≤ γ * tM := mul_nonneg hγ.le htM_Icc₁.1
    have hnn2 : 0 ≤ μ / (T - tM) := div_nonneg hμ.le (sub_pos.mpr (htM_Icc₁.2.trans_lt hT₁_lt_T)).le
    have hnn3 : 0 ≤ μ / (T - sM) := div_nonneg hμ.le (sub_pos.mpr (hsM_Icc₁.2.trans_lt hT₁_lt_T)).le
    dsimp [doubleVarObj] at hΦ_max_ge
    linarith only [hΦ_max_ge, hδ₀, huv, hnn1, hnn2, hnn3]
  have hsq_lt : ∀ {r ρ : ℝ}, 0 ≤ r → 0 ≤ ρ → 4 * M * α < ρ ^ 2 →
      (1 / (2 * α)) * r ^ 2 ≤ 2 * M → r < ρ := fun {r ρ} hr hρ hMρ hbd ↦ by
    have hsq2 : r ^ 2 ≤ 4 * M * α := by
      have h1 : r ^ 2 = (2 * α) * ((1 / (2 * α)) * r ^ 2) := by field_simp [hα.ne']
      rw [h1]
      nlinarith only [hα, hbd]
    have hsq3 : r ^ 2 < ρ ^ 2 := hsq2.trans_lt hMρ
    nlinarith only [hr, hρ, hsq3]
  have hpx : (1 / (2 * α)) * ‖xM - yM‖ ^ 2 ≤ 2 * M := by
    have h1 : (1 / (2 * α)) * ‖xM - yM‖ ^ 2 ≤ (1 / (2 * α)) * (‖xM - yM‖ ^ 2 + (tM - sM) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    exact h1.trans hpen_bd
  have hpt : (1 / (2 * α)) * |tM - sM| ^ 2 ≤ 2 * M := by
    rw [sq_abs]
    have h1 : (1 / (2 * α)) * (tM - sM) ^ 2 ≤ (1 / (2 * α)) * (‖xM - yM‖ ^ 2 + (tM - sM) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
    exact h1.trans hpen_bd
  have hxy_lt_u : ‖xM - yM‖ < ρu := hsq_lt (norm_nonneg _) hρu.le hα_ρu hpx
  have hxy_lt_v : ‖xM - yM‖ < ρv := hsq_lt (norm_nonneg _) hρv.le hα_ρv hpx
  have hts_lt_u : |tM - sM| < ρu := hsq_lt (abs_nonneg _) hρu.le hα_ρu hpt
  have hts_lt_v : |tM - sM| < ρv := hsq_lt (abs_nonneg _) hρv.le hα_ρv hpt
  have hgrad_bd : ‖xM - yM‖ / α ≤ 2 * C_L := by
    have hcmp := hmax_all tM htM_Icc₁ sM hsM_Icc₁ yM yM
    dsimp [doubleVarObj] at hcmp
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hcmp
    have h1 : (1 / (2 * α)) * ‖xM - yM‖ ^ 2 ≤ u (tM, xM) - u (tM, yM) := by linarith only [hcmp]
    have h2 : u (tM, xM) - u (tM, yM) ≤ C_L * ‖xM - yM‖ :=
      (le_abs_self _).trans (hu_lip tM htM_Icc xM yM)
    have h3 : (1 / (2 * α)) * ‖xM - yM‖ ^ 2 ≤ C_L * ‖xM - yM‖ := h1.trans h2
    by_cases hxy0 : ‖xM - yM‖ = 0
    · simp [hxy0]; linarith only [hCL]
    · have hxy_pos : 0 < ‖xM - yM‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy0)
      have h4 : (1 / (2 * α)) * ‖xM - yM‖ ≤ C_L := by
        rw [sq, ← mul_assoc] at h3
        exact le_of_mul_le_mul_right h3 hxy_pos
      have h5 : ‖xM - yM‖ / α = 2 * ((1 / (2 * α)) * ‖xM - yM‖) := by field_simp [hα.ne']
      linarith only [h4, h5]
  have hnn_γt : 0 ≤ γ * tM := mul_nonneg hγ.le htM_Icc₁.1
  have hnn_t : 0 ≤ μ / (T - tM) := div_nonneg hμ.le (sub_pos.mpr (htM_Icc₁.2.trans_lt hT₁_lt_T)).le
  have hnn_s : 0 ≤ μ / (T - sM) := div_nonneg hμ.le (sub_pos.mpr (hsM_Icc₁.2.trans_lt hT₁_lt_T)).le
  have hnn_q : 0 ≤ (1 / (2 * α)) * (‖xM - yM‖ ^ 2 + (tM - sM) ^ 2) := by positivity
  have htM_ne_T₁ : tM ≠ T₁ := by
    intro h_eq
    have huv := huv_bd tM htM_Icc sM hsM_Icc xM yM
    have hbar : 2 * M + 2 ≤ μ / (T - tM) := h_eq ▸ hT₁_bar
    dsimp [doubleVarObj] at hΦ_max_ge
    linarith only [hΦ_max_ge, hδ₀, huv, hnn_q, hnn_γt, hnn_s, hbar]
  have hsM_ne_T₁ : sM ≠ T₁ := by
    intro h_eq
    have huv := huv_bd tM htM_Icc sM hsM_Icc xM yM
    have hbar : 2 * M + 2 ≤ μ / (T - sM) := h_eq ▸ hT₁_bar
    dsimp [doubleVarObj] at hΦ_max_ge
    linarith only [hΦ_max_ge, hδ₀, huv, hnn_q, hnn_γt, hnn_t, hbar]
  have htM_ne0 : tM ≠ 0 := by
    intro h0
    have hv_diff : |v (0, xM) - v (sM, yM)| < δ₀ / 8 := by
      refine huc_v 0 (left_mem_Icc.mpr hT_pos.le) sM hsM_Icc xM yM ?_ hxy_lt_v
      simpa [h0] using hts_lt_v
    have huv_est : u (0, xM) - v (sM, yM) < δ₀ / 8 := by
      linarith only [hinit xM, (abs_lt.mp hv_diff).2]
    have hnn1 : 0 ≤ (1 / (2 * α)) * (‖xM - yM‖ ^ 2 + (0 - sM) ^ 2) := by positivity
    have hnn2 : 0 ≤ μ / (T - 0) := by positivity
    rw [h0] at hΦ_max_ge
    dsimp [doubleVarObj] at hΦ_max_ge
    linarith only [hΦ_max_ge, hδ₀, huv_est, hnn1, hnn2, hnn_s]
  have hsM_ne0 : sM ≠ 0 := by
    intro h0
    have hu_diff : |u (tM, xM) - u (0, yM)| < δ₀ / 8 := by
      refine huc_u tM htM_Icc 0 (left_mem_Icc.mpr hT_pos.le) xM yM ?_ hxy_lt_u
      simpa [h0] using hts_lt_u
    have huv_est : u (tM, xM) - v (0, yM) < δ₀ / 8 := by
      linarith only [hinit yM, (abs_lt.mp hu_diff).2]
    have hnn1 : 0 ≤ (1 / (2 * α)) * (‖xM - yM‖ ^ 2 + (tM - 0) ^ 2) := by positivity
    have hnn4 : 0 ≤ μ / (T - 0) := by positivity
    rw [h0] at hΦ_max_ge
    dsimp [doubleVarObj] at hΦ_max_ge
    linarith only [hΦ_max_ge, hδ₀, huv_est, hnn1, hnn_γt, hnn_t, hnn4]
  have htM_Ioo : tM ∈ Ioo 0 T₁ := ⟨lt_of_le_of_ne htM_Icc₁.1 htM_ne0.symm,
    lt_of_le_of_ne htM_Icc₁.2 htM_ne_T₁⟩
  have hsM_Ioo : sM ∈ Ioo 0 T₁ := ⟨lt_of_le_of_ne hsM_Icc₁.1 hsM_ne0.symm,
    lt_of_le_of_ne hsM_Icc₁.2 hsM_ne_T₁⟩
  let cφ : ℝ :=
    u (tM, xM) - (1 / (2 * α)) * (‖xM - yM‖ ^ 2 + (tM - sM) ^ 2) - γ * tM - μ / (T - tM)
  let cψ : ℝ := v (sM, yM) + (1 / (2 * α)) * (‖xM - yM‖ ^ 2 + (tM - sM) ^ 2) + μ / (T - sM)
  have hT_tM : T - tM ≠ 0 := (sub_pos.mpr (htM_Ioo.2.trans hT₁_lt_T)).ne'
  have hT_sM : T - sM ≠ 0 := (sub_pos.mpr (hsM_Ioo.2.trans hT₁_lt_T)).ne'
  have hg : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ↦
      (q.2.1, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm q.2.2)) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
          (continuous_snd.comp continuous_snd))
  have hHcont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ↦
          H q.2.1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm q.2.2))
      (Ioo 0 T ×ˢ univ ×ˢ univ) :=
    (hHc.comp hg).continuousOn
  have hu_cont' : ContinuousOn u (Ioo 0 T ×ˢ univ) :=
    hu_cont.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hv_cont' : ContinuousOn v (Ioo 0 T ×ˢ univ) :=
    hv_cont.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  have htM_I : tM ∈ Ioo 0 T := ⟨htM_Ioo.1, htM_Ioo.2.trans hT₁_lt_T⟩
  have hsM_I : sM ∈ Ioo 0 T := ⟨hsM_Ioo.1, hsM_Ioo.2.trans hT₁_lt_T⟩
  have hφ_max : IsLocalMaxOn (fun p ↦ u p - subTest cφ α γ μ T sM yM p)
      (Ioo 0 T ×ˢ univ) (tM, xM) := by
    have hnhds : Ioo 0 T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ∈
        𝓝[Ioo 0 T ×ˢ univ] (tM, xM) :=
      nhdsWithin_le_nhds ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htM_Ioo, mem_univ xM⟩)
    filter_upwards [hnhds] with q hq
    have hcmp := hmax_all q.1 (Ioo_subset_Icc_self hq.1) sM hsM_Icc₁ q.2 yM
    dsimp [doubleVarObj, subTest, cφ] at hcmp ⊢
    try simp only [Prod.mk.eta] at hcmp
    linarith only [hcmp]
  have hψ_min : IsLocalMinOn (fun p ↦ v p - supTest cψ α μ T tM xM p)
      (Ioo 0 T ×ˢ univ) (sM, yM) := by
    have hnhds : Ioo 0 T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ∈
        𝓝[Ioo 0 T ×ˢ univ] (sM, yM) :=
      nhdsWithin_le_nhds ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hsM_Ioo, mem_univ yM⟩)
    filter_upwards [hnhds] with q hq
    have hcmp := hmax_all tM htM_Icc₁ q.1 (Ioo_subset_Icc_self hq.1) xM q.2
    dsimp [doubleVarObj, supTest, cψ] at hcmp ⊢
    try simp only [Prod.mk.eta] at hcmp
    linarith only [hcmp]
  have hsub_ineq :=
    ((isViscositySubsolution_iff_contDiffOn_infty isOpen_Ioo hHcont hu_cont').mp hu_sub)
      (subTest cφ α γ μ T sM yM) (contDiffOn_subTest cφ α γ μ T sM yM) tM htM_I xM hφ_max
  have hsup_ineq :=
    ((isViscositySupersolution_iff_contDiffOn_infty isOpen_Ioo hHcont hv_cont').mp hv_sup)
      (supTest cψ α μ T tM xM) (contDiffOn_supTest cψ α μ T tM xM) sM hsM_I yM hψ_min
  obtain ⟨hφ_t, hφ_x⟩ := subTest_fderiv cφ α γ μ T sM yM tM xM hα.ne' hT_tM
  obtain ⟨hψ_t, hψ_x⟩ := supTest_fderiv cψ α μ T tM xM sM yM hα.ne' hT_sM
  rw [hφ_t, hφ_x] at hsub_ineq
  rw [hψ_t, hψ_x] at hsup_ineq
  let pM : EuclideanSpace ℝ (Fin d) := (1 / α) • (xM - yM)
  have hsymm : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (innerSL ℝ pM) =
      pM := by
    rw [← toDual_eq_innerSL]
    exact LinearIsometryEquiv.symm_apply_apply _ _
  change (tM - sM) / α + γ + μ / (T - tM) ^ 2 +
    H xM ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (innerSL ℝ pM)) ≤
        0 at hsub_ineq
  change 0 ≤ (tM - sM) / α - μ / (T - sM) ^ 2 +
    H yM ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (innerSL ℝ pM)) at hsup_ineq
  rw [hsymm] at hsub_ineq hsup_ineq
  have hpM_norm : ‖pM‖ ≤ 2 * C_L := by
    have h1 : ‖pM‖ = ‖xM - yM‖ / α := by
      dsimp [pM]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hα), one_div, inv_mul_eq_div]
    rwa [h1]
  have hH_diff : H yM pM - H xM pM ≤ L_H * ‖xM - yM‖ := by
    have h1 := (le_abs_self _).trans (hH_lip pM hpM_norm yM xM)
    rwa [norm_sub_rev] at h1
  have h_bar_pos : 0 < μ / (T - tM) ^ 2 + μ / (T - sM) ^ 2 := by positivity
  have h_err_lt : L_H * ‖xM - yM‖ < γ := by
    have hxy_le : ‖xM - yM‖ ≤ 2 * C_L * α := by
      have h1 : ‖xM - yM‖ = (‖xM - yM‖ / α) * α := by field_simp [hα.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right hgrad_bd hα.le
    have hmul : L_H * ‖xM - yM‖ ≤ 2 * L_H * C_L * α := by
      have h1 := mul_le_mul_of_nonneg_left hxy_le hLH
      linarith only [h1]
    exact hmul.trans_lt hLH_err
  linarith only [hsub_ineq, hsup_ineq, hH_diff, h_bar_pos, h_err_lt]

end PeriodicComparisonProof

section Theorems

/-- **Periodic viscosity comparison, Lipschitz subsolution.** Let `H : E → E → ℝ` be `C²` and
`ℤ^d`-periodic in its first argument, and let `u, v : ℝ × E → ℝ` be continuous on `[0, T] × E`
and `ℤ^d`-periodic in space at each time. If `u` is a viscosity subsolution and `v` a viscosity
supersolution of `w_t + H(x, D_x w) = 0` on `(0, T) × E`, `u(0, ·) ≤ v(0, ·)`, and `u(t, ·)` is
`C_L`-Lipschitz for every `t ∈ [0, T]`, then `u ≤ v` on `[0, T] × E`. -/
theorem periodic_viscosity_le_of_lip_left {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
    (hH_per : ∀ p : EuclideanSpace ℝ (Fin d), AnalysisBase.Domains.IsPeriodic (fun x => H x p))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x)))
    (hv_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (t, x)))
    (hu_sub : IsViscositySubsolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) u)
    (hv_sup : IsViscositySupersolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) ≤ v (0, x))
    {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hu_lip : ∀ t ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u (t, x) - u (t, y)| ≤ C_L * ‖x - y‖) :
    ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ v (t, x) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨t_s, ht_s, x_s, hgt⟩
  obtain ⟨t₁, x₁, ht₁, hδ₀_pos⟩ :=
    exists_pos_interior_diff hT hu_cont hv_cont hinit ht_s hgt
  let δ₀ : ℝ := u (t₁, x₁) - v (t₁, x₁)
  obtain ⟨Mu, hMu, hu_bd⟩ := exists_bound_of_periodic_continuousOn hu_cont hu_per
  obtain ⟨Mv, hMv, hv_bd⟩ := exists_bound_of_periodic_continuousOn hv_cont hv_per
  let M : ℝ := max Mu Mv
  have hM : 0 ≤ M := le_max_of_le_left hMu
  have huv_bd : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d), u (t, x) -
      v (s, y) ≤ 2 * M :=
    fun t ht s hs x y ↦ by
    have h1 := (abs_le.mp ((hu_bd t ht x).trans (le_max_left Mu Mv))).2
    have h2 := (abs_le.mp ((hv_bd s hs y).trans (le_max_right Mu Mv))).1
    linarith only [h1, h2]
  obtain ⟨ρu, hρu, huc_u⟩ :=
    uniformContinuousOn_of_periodic_continuousOn hu_cont hu_per (δ₀ / 8) (by positivity)
  obtain ⟨ρv, hρv, huc_v⟩ :=
    uniformContinuousOn_of_periodic_continuousOn hv_cont hv_per (δ₀ / 8) (by positivity)
  let ρ : ℝ := min ρu ρv
  have hρ : 0 < ρ := lt_min hρu hρv
  obtain ⟨L_H, hLH, hH_lip⟩ :=
    exists_spatial_lip_H_on_ball hH_cd hH_per (R := 2 * C_L) (by positivity)
  let γ : ℝ := δ₀ / (4 * T)
  have hγ : 0 < γ := by positivity
  let μ : ℝ := δ₀ * (T - t₁) / 8
  have hμ : 0 < μ := by
    have hTt₁ : 0 < T - t₁ := sub_pos.mpr ht₁.2
    positivity
  let T₁ : ℝ := max ((t₁ + T) / 2) (T - μ / (2 * M + 2))
  have ht₁_le_T₁ : t₁ ≤ T₁ := le_trans (by linarith only [ht₁.2]) (le_max_left _ _)
  have hT₁_lt_T : T₁ < T := by
    refine max_lt (by linarith only [ht₁.2]) ?_
    have hsub : 0 < μ / (2 * M + 2) := by positivity
    linarith only [hsub]
  have hT₁_bar : 2 * M + 2 ≤ μ / (T - T₁) := by
    have hTt₁ : 0 < T - T₁ := sub_pos.mpr hT₁_lt_T
    rw [le_div_iff₀ hTt₁]
    have hle : T - μ / (2 * M + 2) ≤ T₁ := le_max_right _ _
    have h1 : T - T₁ ≤ μ / (2 * M + 2) := by linarith only [hle]
    have h2 : (2 * M + 2) * (T - T₁) ≤ (2 * M + 2) * (μ / (2 * M + 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
    rwa [mul_div_cancel₀ _ hne] at h2
  let R : ℝ := Real.sqrt (4 * M + 1) + 1
  have hR_pos : 0 < R := by positivity
  have hR_sq : 4 * M + 1 ≤ R ^ 2 := by
    have hsq : Real.sqrt (4 * M + 1) ^ 2 = 4 * M + 1 := Real.sq_sqrt (by positivity)
    have hr : Real.sqrt (4 * M + 1) ≤ R := by dsimp [R]; linarith only []
    have hsqrt_nn : 0 ≤ Real.sqrt (4 * M + 1) := Real.sqrt_nonneg _
    nlinarith only [hsq, hr, hsqrt_nn]
  let α : ℝ := min 1 (min (ρ ^ 2 / (8 * M + 1)) (γ / (4 * L_H * C_L + 1)))
  have hα : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_ρ : α ≤ ρ ^ 2 / (8 * M + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hα_γ : α ≤ γ / (4 * L_H * C_L + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hMρ : 4 * M * α < ρ ^ 2 := by
    have h1 : 4 * M * α ≤ 4 * M * (ρ ^ 2 / (8 * M + 1)) :=
      mul_le_mul_of_nonneg_left hα_ρ (by positivity)
    have h2 : 4 * M * (ρ ^ 2 / (8 * M + 1)) < ρ ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith only [hM, sq_pos_of_pos hρ]
    exact h1.trans_lt h2
  have hMρu : 4 * M * α < ρu ^ 2 :=
    hMρ.trans_le (pow_le_pow_left₀ hρ.le (min_le_left ρu ρv) 2)
  have hMρv : 4 * M * α < ρv ^ 2 :=
    hMρ.trans_le (pow_le_pow_left₀ hρ.le (min_le_right ρu ρv) 2)
  have hLHγ : 2 * L_H * C_L * α < γ := by
    have h1 : 2 * L_H * C_L * α ≤ 2 * L_H * C_L * (γ / (4 * L_H * C_L + 1)) :=
      mul_le_mul_of_nonneg_left hα_γ (by positivity)
    have h2 : 2 * L_H * C_L * (γ / (4 * L_H * C_L + 1)) < γ := by
      have hLHC : 0 ≤ L_H * C_L := mul_nonneg hLH hCL
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith only [hLHC, hγ]
    exact h1.trans_lt h2
  have hΦ_pt₁ : δ₀ / 2 ≤
      doubleVarObj u v α γ μ T ((t₁, t₁), (x₁ - floorShift x₁, x₁ - floorShift x₁)) := by
    have hu₁ : u (t₁, x₁ - floorShift x₁) = u (t₁, x₁) :=
      apply_sub_floorShift (hu_per t₁ ⟨ht₁.1.le, ht₁.2.le⟩) x₁
    have hv₁ : v (t₁, x₁ - floorShift x₁) = v (t₁, x₁) :=
      apply_sub_floorShift (hv_per t₁ ⟨ht₁.1.le, ht₁.2.le⟩) x₁
    have hγt : γ * t₁ ≤ δ₀ / 4 := by
      have h1 : γ * t₁ ≤ γ * T := mul_le_mul_of_nonneg_left ht₁.2.le hγ.le
      have h2 : γ * T = δ₀ / 4 := by dsimp [γ]; field_simp [hT.ne']
      linarith only [h1, h2]
    have hμt : μ / (T - t₁) + μ / (T - t₁) = δ₀ / 4 := by
      have hne : T - t₁ ≠ 0 := (sub_pos.mpr ht₁.2).ne'
      dsimp [μ]; field_simp [hne]; ring
    dsimp [doubleVarObj]
    rw [hu₁, hv₁, sub_self, norm_zero, zero_pow two_ne_zero, sub_self, zero_pow two_ne_zero,
      add_zero, mul_zero, sub_zero]
    dsimp [δ₀] at hγt hμt ⊢
    linarith only [hδ₀_pos, hγt, hμt]
  obtain ⟨tM, sM, xM, yM, htM_Icc₁, hsM_Icc₁, hΦ_max_ge, hmax_all⟩ :=
    exists_doubleVarObj_global_max hT₁_lt_T ht₁ ht₁_le_T₁ hδ₀_pos hR_pos hR_sq hα hα_le1
      hγ.le hμ.le hu_cont hv_cont hu_per hv_per huv_bd hΦ_pt₁
  exact contradiction_at_doubleVarObj_max hT₁_lt_T hδ₀_pos hρu hρv hLH hCL hγ hμ hα hMρu hMρv
    hT₁_bar hLHγ hH_cd.continuous hu_cont hv_cont hu_sub hv_sup hinit hu_lip huv_bd huc_u huc_v
    hH_lip htM_Icc₁ hsM_Icc₁ hΦ_max_ge hmax_all

/-- Two viscosity inequalities for `H` transform into those of `H'` along equal Hamiltonians. -/
private lemma isViscositySubsolution_congr {d : ℕ} {I : Set ℝ}
    {H H' : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u u' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hH : ∀ t x p, H t x p = H' t x p)
    (hu : ∀ q, u q = u' q) :
    IsViscositySubsolution I H u ↔ IsViscositySubsolution I H' u' := by
  have h1 : H = H' := funext fun t ↦ funext fun x ↦ funext fun p ↦ hH t x p
  have h2 : u = u' := funext hu
  subst h1
  subst h2
  exact Iff.rfl

/-- The supersolution form of `isViscositySubsolution_congr`. -/
private lemma isViscositySupersolution_congr {d : ℕ} {I : Set ℝ}
    {H H' : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u u' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hH : ∀ t x p, H t x p = H' t x p)
    (hu : ∀ q, u q = u' q) :
    IsViscositySupersolution I H u ↔ IsViscositySupersolution I H' u' := by
  have h1 : H = H' := funext fun t ↦ funext fun x ↦ funext fun p ↦ hH t x p
  have h2 : u = u' := funext hu
  subst h1
  subst h2
  exact Iff.rfl

/-- **Periodic viscosity comparison, Lipschitz supersolution.** The statement of
`periodic_viscosity_le_of_lip_left`, with the supersolution `v` spatially `C_L`-Lipschitz in place
of the subsolution. It follows by negation: `-v` is a subsolution for `-H(x, -p)`. -/
theorem periodic_viscosity_le_of_lip_right {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
    (hH_per : ∀ p : EuclideanSpace ℝ (Fin d), AnalysisBase.Domains.IsPeriodic (fun x => H x p))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x)))
    (hv_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (t, x)))
    (hu_sub : IsViscositySubsolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) u)
    (hv_sup : IsViscositySupersolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) ≤ v (0, x))
    {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hv_lip : ∀ t ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |v (t, x) - v (t, y)| ≤ C_L * ‖x - y‖) :
    ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ v (t, x) := by
  let H' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x p ↦ -H x (-p)
  have hH'_cd : ContDiff ℝ 2 (Function.uncurry H') := by
    have hmap : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (q.1, -q.2)) := contDiff_fst.prodMk contDiff_snd.neg
    exact (hH_cd.comp hmap).neg
  have hH'_per : ∀ p : EuclideanSpace ℝ (Fin d),
      AnalysisBase.Domains.IsPeriodic (fun x => H' x p) :=
    fun p k x ↦ congrArg Neg.neg (hH_per (-p) k x)
  let u' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ -v q
  let v' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ -u q
  have hu'_sub : IsViscositySubsolution (Ioo 0 T)
      (fun _ x p ↦ H' x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) u' :=
    (isViscositySubsolution_congr (fun t x p ↦ by simp [H', map_neg]) (fun q ↦ rfl)).mp
      ((isViscositySupersolution_iff_neg (Ioo 0 T) _ v).mp hv_sup)
  have hv'_sup : IsViscositySupersolution (Ioo 0 T)
      (fun _ x p ↦ H' x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) v' :=
    (isViscositySupersolution_iff_neg (Ioo 0 T) _ v').mpr
      ((isViscositySubsolution_congr (fun t x p ↦ by simp [H', map_neg])
        (fun q ↦ by simp [v'])).mp hu_sub)
  have hcmp := periodic_viscosity_le_of_lip_left hT hH'_cd hH'_per
    (u := u') (v := v') hv_cont.neg hu_cont.neg
    (fun t ht k x ↦ congrArg Neg.neg (hv_per t ht k x))
    (fun t ht k x ↦ congrArg Neg.neg (hu_per t ht k x))
    hu'_sub hv'_sup (fun x ↦ neg_le_neg (hinit x)) hCL
    (fun t ht x y ↦ by
      dsimp [u']
      rw [neg_sub_neg, abs_sub_comm]
      exact hv_lip t ht x y)
  intro t ht x
  exact neg_le_neg_iff.mp (hcmp t ht x)

/-- **Periodic viscosity uniqueness.** Let `H` be `C²` and `ℤ^d`-periodic in `x`, and let `u`, `v`
be continuous `ℤ^d`-periodic viscosity solutions of `w_t + H(x, D_x w) = 0` on `(0, T) × E`,
continuous on `[0, T] × E`, with `u(0, ·) = v(0, ·)`. If `u(t, ·)` is `C_L`-Lipschitz for every
`t ∈ [0, T]`, then `v = u` on `[0, T] × E`. -/
theorem periodic_viscosity_unique_of_lip_left {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
    (hH_per : ∀ p : EuclideanSpace ℝ (Fin d), AnalysisBase.Domains.IsPeriodic (fun x => H x p))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x)))
    (hv_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (t, x)))
    (hu_sol : IsViscositySolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) u)
    (hv_sol : IsViscositySolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = v (0, x))
    {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hu_lip : ∀ t ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u (t, x) - u (t, y)| ≤ C_L * ‖x - y‖) :
    ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), v (t, x) = u (t, x) := by
  have h1 := periodic_viscosity_le_of_lip_left hT hH_cd hH_per hu_cont hv_cont hu_per hv_per
    hu_sol.1 hv_sol.2 (fun x ↦ (hinit x).le) hCL hu_lip
  have h2 := periodic_viscosity_le_of_lip_right hT hH_cd hH_per hv_cont hu_cont hv_per hu_per
    hv_sol.1 hu_sol.2 (fun x ↦ (hinit x).symm.le) hCL hu_lip
  intro t ht x
  exact le_antisymm (h2 t ht x) (h1 t ht x)

end Theorems

end PDEBase.HamiltonJacobi

end

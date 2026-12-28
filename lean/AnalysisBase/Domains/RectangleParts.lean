/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.RectangleCalculus

/-!
# Integration by parts on a closed rectangle

This module proves integration by parts on a non-degenerate closed rectangle
`Icc a b ×ˢ Icc c d` in `ℝ × ℝ` (`a < b`, `c < d`) for `C¹` functions and for continuous fluxes
that are differentiable in one coordinate on the open interior `Ioo a b ×ˢ Ioo c d`, together with
the zero-boundary corollaries and the vanishing criterion for nonnegative continuous functions with
zero integral. These results are used in the uniqueness proof of Theorem 1.2 (`uniq. assoc. prob.`,
lines 631–659) of Almadeh, Bakaryan, Gomes, and Üçer, *Ranking Mean-Field Planning Games*
(`almadehRankingMeanFieldPlanning2026`, `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`).

Unlike `AnalysisBase.Domains.box_integration_by_parts_zero_boundary`, which requires `ContDiffAt`
at every point of the closed box (hence a `C¹` extension to an open neighborhood), all results here
work directly with `ContDiffOn ℝ 1` on `Icc a b ×ˢ Icc c d` and within-rectangle partial
derivatives `fderivWithin`, via Fubini's theorem and Mathlib's one-variable integration by parts
(`intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt`).
-/

open MeasureTheory Set Filter
open scoped Topology

namespace AnalysisBase.Domains

private theorem open_rect_subset_closed_rect (a b c d : ℝ) :
    Ioo a b ×ˢ Ioo c d ⊆ Icc a b ×ˢ Icc c d :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

private theorem integrableOn_open_rect_of_continuousOn {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume :=
  (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (open_rect_subset_closed_rect a b c d)

private theorem integrableOn_mul_continuousOn_open_rect {a b c d : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (fun z => f z * g z) (Ioo a b ×ˢ Ioo c d) volume := by
  have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg
  have hmeas : AEStronglyMeasurable g (volume.restrict (Ioo a b ×ˢ Ioo c d)) :=
    (hg.mono (open_rect_subset_closed_rect a b c d)).aestronglyMeasurable
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hbdd : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Ioo c d), ‖g z‖ ≤ C := by
    refine ae_restrict_of_forall_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z hz => ?_
    exact hC z (open_rect_subset_closed_rect a b c d hz)
  have hmul := hf.bdd_mul hmeas hbdd
  simpa only [IntegrableOn, mul_comm] using hmul

private theorem volume_restrict_open_rect (a b c d : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c d) =
      (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

private theorem intervalIntegrable_of_integrableOn_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact hf

private theorem setIntegral_Ioo_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in Ioo a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- **Frontier of a closed rectangle** (`almadehRankingMeanFieldPlanning2026`, Theorem 1.2,
`uniq. assoc. prob.`, lines 631–659). The topological frontier `frontier (Icc a b ×ˢ Icc c d)` of
the closed rectangle `[a, b] × [c, d]` equals the set difference
`(Icc a b ×ˢ Icc c d) \ (Ioo a b ×ˢ Ioo c d)`. -/
theorem rect_frontier_eq (a b c d : ℝ) :
    frontier (Icc a b ×ˢ Icc c d) = (Icc a b ×ˢ Icc c d) \ (Ioo a b ×ˢ Ioo c d) := by
  rw [frontier, (isClosed_Icc.prod isClosed_Icc).closure_eq, interior_prod_eq, interior_Icc,
    interior_Icc]

private theorem mem_frontier_rect_left {a b c d x : ℝ} (hab : a < b) (hx : x ∈ Icc c d) :
    (a, x) ∈ frontier (Icc a b ×ˢ Icc c d) := by
  rw [rect_frontier_eq]
  exact ⟨⟨⟨le_rfl, hab.le⟩, hx⟩, fun h => lt_irrefl a h.1.1⟩

private theorem mem_frontier_rect_right {a b c d x : ℝ} (hab : a < b) (hx : x ∈ Icc c d) :
    (b, x) ∈ frontier (Icc a b ×ˢ Icc c d) := by
  rw [rect_frontier_eq]
  exact ⟨⟨⟨hab.le, le_rfl⟩, hx⟩, fun h => lt_irrefl b h.1.2⟩

private theorem mem_frontier_rect_bottom {a b c d t : ℝ} (hcd : c < d) (ht : t ∈ Icc a b) :
    (t, c) ∈ frontier (Icc a b ×ˢ Icc c d) := by
  rw [rect_frontier_eq]
  exact ⟨⟨ht, ⟨le_rfl, hcd.le⟩⟩, fun h => lt_irrefl c h.2.1⟩

private theorem mem_frontier_rect_top {a b c d t : ℝ} (hcd : c < d) (ht : t ∈ Icc a b) :
    (t, d) ∈ frontier (Icc a b ×ˢ Icc c d) := by
  rw [rect_frontier_eq]
  exact ⟨⟨ht, ⟨hcd.le, le_rfl⟩⟩, fun h => lt_irrefl d h.2.2⟩

/-! ### 1. Weak-flux integration by parts with boundary terms -/

/-- **Weak-flux integration by parts in the first variable on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 633–637). If `G` is
continuous on `[a, b] × [c, d]` (`a < b`, `c < d`), every interior vertical slice `s ↦ G (s, x)`
has derivative `G' (t, x)` at `t ∈ (a, b)`, `G'` is integrable on `(a, b) × (c, d)`, and `g` is
`C¹` on `[a, b] × [c, d]`, then both bulk integrands are integrable on `(a, b) × (c, d)`, the
boundary difference is interval-integrable on `c..d`, and
`∫ G' * g = -∫ G * g_t + ∫ x in c..d, (G (b, x) * g (b, x) - G (a, x) * g (a, x))`. -/
theorem rect_ibp_weak_fst {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {G G' g : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Icc a b ×ˢ Icc c d))
    (hG_deriv : ∀ t ∈ Ioo a b, ∀ x ∈ Ioo c d, HasDerivAt (fun s => G (s, x)) (G' (t, x)) t)
    (hG'_int : IntegrableOn G' (Ioo a b ×ˢ Ioo c d) volume)
    (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (fun z => G' z * g z) (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => G z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0))
        (Ioo a b ×ˢ Ioo c d) volume ∧
      IntervalIntegrable (fun x => G (b, x) * g (b, x) - G (a, x) * g (a, x)) volume c d ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, G' z * g z) =
        -(∫ z in Ioo a b ×ˢ Ioo c d,
            G z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0)) +
          ∫ x in c..d, (G (b, x) * g (b, x) - G (a, x) * g (a, x)) := by
  let R := Icc a b ×ˢ Icc c d
  let Ω := Ioo a b ×ˢ Ioo c d
  have hgt_cont : ContinuousOn (fun z => fderivWithin ℝ g R z (1, 0)) R :=
    (rect_continuousOn_partials hab hcd hg).1
  have hG'g_int : IntegrableOn (fun z => G' z * g z) Ω volume :=
    integrableOn_mul_continuousOn_open_rect hG'_int hg.continuousOn
  have hGgt_int : IntegrableOn (fun z => G z * fderivWithin ℝ g R z (1, 0)) Ω volume :=
    integrableOn_open_rect_of_continuousOn (hG.mul hgt_cont)
  have hbdry_cont : ContinuousOn (fun x => G (b, x) * g (b, x) - G (a, x) * g (a, x)) (Icc c d) :=
    ((hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => ⟨⟨hab.le, le_rfl⟩, hx⟩).mul
      (hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx =>
        ⟨⟨hab.le, le_rfl⟩, hx⟩)).sub
    ((hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => ⟨⟨le_rfl, hab.le⟩, hx⟩).mul
      (hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx =>
        ⟨⟨le_rfl, hab.le⟩, hx⟩))
  have hbdry_int : IntervalIntegrable
      (fun x => G (b, x) * g (b, x) - G (a, x) * g (a, x)) volume c d :=
    hbdry_cont.intervalIntegrable_of_Icc hcd.le
  refine ⟨hG'g_int, hGgt_int, hbdry_int, ?_⟩
  have hG'_prod : Integrable G' ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact hG'_int
  have hG'g_prod : Integrable (fun z => G' z * g z)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact hG'g_int
  have hGgt_prod : Integrable (fun z => G z * fderivWithin ℝ g R z (1, 0))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact hGgt_int
  have h_ae_slice : ∀ᵐ x ∂volume.restrict (Ioo c d),
      IntegrableOn (fun t => G' (t, x)) (Ioo a b) volume :=
    hG'_prod.prod_left_ae
  have h_slice_eq : ∀ᵐ x ∂volume.restrict (Ioo c d),
      (∫ t in Ioo a b, G' (t, x) * g (t, x)) =
        -(∫ t in Ioo a b, G (t, x) * fderivWithin ℝ g R (t, x) (1, 0)) +
          (G (b, x) * g (b, x) - G (a, x) * g (a, x)) := by
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet, h_ae_slice] with x hx hx_int
    have hG_slice : ContinuousOn (fun t => G (t, x)) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      exact hG.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, Ioo_subset_Icc_self hx⟩
    have hg_slice : ContinuousOn (fun t => g (t, x)) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      exact hg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, Ioo_subset_Icc_self hx⟩
    have hgt_slice : IntervalIntegrable
        (fun t => fderivWithin ℝ g R (t, x) (1, 0)) volume a b :=
      (hgt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, Ioo_subset_Icc_self hx⟩).intervalIntegrable_of_Icc hab.le
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hG_slice hg_slice
      (fun t ht => by
        rw [min_eq_left hab.le, max_eq_right hab.le] at ht
        exact hG_deriv t ht x hx)
      (fun t ht => by
        rw [min_eq_left hab.le, max_eq_right hab.le] at ht
        exact (rect_hasDerivAt_interior hab hcd hg ht hx).1)
      (intervalIntegrable_of_integrableOn_Ioo hab.le hx_int) hgt_slice
    rw [setIntegral_Ioo_eq_intervalIntegral hab.le, setIntegral_Ioo_eq_intervalIntegral hab.le]
    linarith
  have hLHS : (∫ z in Ω, G' z * g z) =
      ∫ x in Ioo c d, ∫ t in Ioo a b, G' (t, x) * g (t, x) := by
    rw [volume_restrict_open_rect]
    exact integral_prod_symm _ hG'g_prod
  have hRHS1 : (∫ z in Ω, G z * fderivWithin ℝ g R z (1, 0)) =
      ∫ x in Ioo c d, ∫ t in Ioo a b, G (t, x) * fderivWithin ℝ g R (t, x) (1, 0) := by
    rw [volume_restrict_open_rect]
    exact integral_prod_symm _ hGgt_prod
  have hRHS1_int : IntegrableOn
      (fun x => -(∫ t in Ioo a b, G (t, x) * fderivWithin ℝ g R (t, x) (1, 0))) (Ioo c d) volume :=
    hGgt_prod.integral_prod_right.neg
  have hbdry_int_Ioo : IntegrableOn
      (fun x => G (b, x) * g (b, x) - G (a, x) * g (a, x)) (Ioo c d) volume :=
    (hbdry_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [hLHS, integral_congr_ae h_slice_eq, integral_add hRHS1_int hbdry_int_Ioo,
    integral_neg, ← hRHS1, setIntegral_Ioo_eq_intervalIntegral hcd.le]

/-- **Weak-flux integration by parts in the second variable on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 633–637). If `G` is
continuous on `[a, b] × [c, d]` (`a < b`, `c < d`), every interior horizontal slice `y ↦ G (t, y)`
has derivative `G' (t, x)` at `x ∈ (c, d)`, `G'` is integrable on `(a, b) × (c, d)`, and `g` is
`C¹` on `[a, b] × [c, d]`, then both bulk integrands are integrable on `(a, b) × (c, d)`, the
boundary difference is interval-integrable on `a..b`, and
`∫ G' * g = -∫ G * g_x + ∫ t in a..b, (G (t, d) * g (t, d) - G (t, c) * g (t, c))`. -/
theorem rect_ibp_weak_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {G G' g : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Icc a b ×ˢ Icc c d))
    (hG_deriv : ∀ t ∈ Ioo a b, ∀ x ∈ Ioo c d, HasDerivAt (fun y => G (t, y)) (G' (t, x)) x)
    (hG'_int : IntegrableOn G' (Ioo a b ×ˢ Ioo c d) volume)
    (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (fun z => G' z * g z) (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => G z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1))
        (Ioo a b ×ˢ Ioo c d) volume ∧
      IntervalIntegrable (fun t => G (t, d) * g (t, d) - G (t, c) * g (t, c)) volume a b ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, G' z * g z) =
        -(∫ z in Ioo a b ×ˢ Ioo c d,
            G z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1)) +
          ∫ t in a..b, (G (t, d) * g (t, d) - G (t, c) * g (t, c)) := by
  let R := Icc a b ×ˢ Icc c d
  let Ω := Ioo a b ×ˢ Ioo c d
  have hgx_cont : ContinuousOn (fun z => fderivWithin ℝ g R z (0, 1)) R :=
    (rect_continuousOn_partials hab hcd hg).2
  have hG'g_int : IntegrableOn (fun z => G' z * g z) Ω volume :=
    integrableOn_mul_continuousOn_open_rect hG'_int hg.continuousOn
  have hGgx_int : IntegrableOn (fun z => G z * fderivWithin ℝ g R z (0, 1)) Ω volume :=
    integrableOn_open_rect_of_continuousOn (hG.mul hgx_cont)
  have hbdry_cont : ContinuousOn (fun t => G (t, d) * g (t, d) - G (t, c) * g (t, c)) (Icc a b) :=
    ((hG.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, ⟨hcd.le, le_rfl⟩⟩).mul
      (hg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht =>
        ⟨ht, ⟨hcd.le, le_rfl⟩⟩)).sub
    ((hG.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, ⟨le_rfl, hcd.le⟩⟩).mul
      (hg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht =>
        ⟨ht, ⟨le_rfl, hcd.le⟩⟩))
  have hbdry_int : IntervalIntegrable
      (fun t => G (t, d) * g (t, d) - G (t, c) * g (t, c)) volume a b :=
    hbdry_cont.intervalIntegrable_of_Icc hab.le
  refine ⟨hG'g_int, hGgx_int, hbdry_int, ?_⟩
  have hG'_prod : Integrable G' ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact hG'_int
  have hG'g_prod : Integrable (fun z => G' z * g z)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact hG'g_int
  have hGgx_prod : Integrable (fun z => G z * fderivWithin ℝ g R z (0, 1))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact hGgx_int
  have h_ae_slice : ∀ᵐ t ∂volume.restrict (Ioo a b),
      IntegrableOn (fun x => G' (t, x)) (Ioo c d) volume :=
    hG'_prod.prod_right_ae
  have h_slice_eq : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∫ x in Ioo c d, G' (t, x) * g (t, x)) =
        -(∫ x in Ioo c d, G (t, x) * fderivWithin ℝ g R (t, x) (0, 1)) +
          (G (t, d) * g (t, d) - G (t, c) * g (t, c)) := by
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet, h_ae_slice] with t ht ht_int
    have hG_slice : ContinuousOn (fun x => G (t, x)) (uIcc c d) := by
      rw [uIcc_of_le hcd.le]
      exact hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => ⟨Ioo_subset_Icc_self ht, hx⟩
    have hg_slice : ContinuousOn (fun x => g (t, x)) (uIcc c d) := by
      rw [uIcc_of_le hcd.le]
      exact hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => ⟨Ioo_subset_Icc_self ht, hx⟩
    have hgx_slice : IntervalIntegrable
        (fun x => fderivWithin ℝ g R (t, x) (0, 1)) volume c d :=
      (hgx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => ⟨Ioo_subset_Icc_self ht, hx⟩).intervalIntegrable_of_Icc hcd.le
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hG_slice hg_slice
      (fun x hx => by
        rw [min_eq_left hcd.le, max_eq_right hcd.le] at hx
        exact hG_deriv t ht x hx)
      (fun x hx => by
        rw [min_eq_left hcd.le, max_eq_right hcd.le] at hx
        exact (rect_hasDerivAt_interior hab hcd hg ht hx).2.2.2.1)
      (intervalIntegrable_of_integrableOn_Ioo hcd.le ht_int) hgx_slice
    rw [setIntegral_Ioo_eq_intervalIntegral hcd.le, setIntegral_Ioo_eq_intervalIntegral hcd.le]
    linarith
  have hLHS : (∫ z in Ω, G' z * g z) =
      ∫ t in Ioo a b, ∫ x in Ioo c d, G' (t, x) * g (t, x) := by
    rw [volume_restrict_open_rect]
    exact integral_prod _ hG'g_prod
  have hRHS1 : (∫ z in Ω, G z * fderivWithin ℝ g R z (0, 1)) =
      ∫ t in Ioo a b, ∫ x in Ioo c d, G (t, x) * fderivWithin ℝ g R (t, x) (0, 1) := by
    rw [volume_restrict_open_rect]
    exact integral_prod _ hGgx_prod
  have hRHS1_int : IntegrableOn
      (fun t => -(∫ x in Ioo c d, G (t, x) * fderivWithin ℝ g R (t, x) (0, 1))) (Ioo a b) volume :=
    hGgx_prod.integral_prod_left.neg
  have hbdry_int_Ioo : IntegrableOn
      (fun t => G (t, d) * g (t, d) - G (t, c) * g (t, c)) (Ioo a b) volume :=
    (hbdry_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [hLHS, integral_congr_ae h_slice_eq, integral_add hRHS1_int hbdry_int_Ioo,
    integral_neg, ← hRHS1, setIntegral_Ioo_eq_intervalIntegral hab.le]

/-! ### 2. `C¹` integration by parts with boundary terms -/

/-- **`C¹` integration by parts in the first variable on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 633–637). For
`f, g ∈ C¹([a, b] × [c, d])` (`a < b`, `c < d`), both bulk integrands are integrable on
`(a, b) × (c, d)`, the boundary difference is interval-integrable on `c..d`, and
`∫ f_t * g = -∫ f * g_t + ∫ x in c..d, (f (b, x) * g (b, x) - f (a, x) * g (a, x))`. -/
theorem rect_ibp_fst {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d))
    (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (1, 0) * g z)
        (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => f z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0))
        (Ioo a b ×ˢ Ioo c d) volume ∧
      IntervalIntegrable (fun x => f (b, x) * g (b, x) - f (a, x) * g (a, x)) volume c d ∧
      (∫ z in Ioo a b ×ˢ Ioo c d,
          fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (1, 0) * g z) =
        -(∫ z in Ioo a b ×ˢ Ioo c d,
            f z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0)) +
          ∫ x in c..d, (f (b, x) * g (b, x) - f (a, x) * g (a, x)) :=
  rect_ibp_weak_fst hab hcd hf.continuousOn
    (fun _ ht _ hx => (rect_hasDerivAt_interior hab hcd hf ht hx).1)
    (integrableOn_open_rect_of_continuousOn (rect_continuousOn_partials hab hcd hf).1)
    hg

/-- **`C¹` integration by parts in the second variable on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 633–637). For
`f, g ∈ C¹([a, b] × [c, d])` (`a < b`, `c < d`), both bulk integrands are integrable on
`(a, b) × (c, d)`, the boundary difference is interval-integrable on `a..b`, and
`∫ f_x * g = -∫ f * g_x + ∫ t in a..b, (f (t, d) * g (t, d) - f (t, c) * g (t, c))`. -/
theorem rect_ibp_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d))
    (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (0, 1) * g z)
        (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => f z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1))
        (Ioo a b ×ˢ Ioo c d) volume ∧
      IntervalIntegrable (fun t => f (t, d) * g (t, d) - f (t, c) * g (t, c)) volume a b ∧
      (∫ z in Ioo a b ×ˢ Ioo c d,
          fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (0, 1) * g z) =
        -(∫ z in Ioo a b ×ˢ Ioo c d,
            f z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1)) +
          ∫ t in a..b, (f (t, d) * g (t, d) - f (t, c) * g (t, c)) :=
  rect_ibp_weak_snd hab hcd hf.continuousOn
    (fun _ ht _ hx => (rect_hasDerivAt_interior hab hcd hf ht hx).2.2.2.1)
    (integrableOn_open_rect_of_continuousOn (rect_continuousOn_partials hab hcd hf).2)
    hg

/-! ### 3. Zero-boundary integration by parts and self-IBP -/

/-- **Zero-boundary weak-flux integration by parts in the first variable**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 633–637). If `G` is
continuous on `[a, b] × [c, d]` (`a < b`, `c < d`), every interior vertical slice `s ↦ G (s, x)`
has derivative `G' (t, x)` at `t ∈ (a, b)`, `G'` is integrable on `(a, b) × (c, d)`, and `g` is
`C¹` on `[a, b] × [c, d]` and vanishes on `frontier ([a, b] × [c, d])`, then both integrands are
integrable on `(a, b) × (c, d)` and `∫ G' * g = -∫ G * g_t`. -/
theorem rect_ibp_weak_zero_boundary_fst {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {G G' g : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Icc a b ×ˢ Icc c d))
    (hG_deriv : ∀ t ∈ Ioo a b, ∀ x ∈ Ioo c d, HasDerivAt (fun s => G (s, x)) (G' (t, x)) t)
    (hG'_int : IntegrableOn G' (Ioo a b ×ˢ Ioo c d) volume)
    (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d))
    (hg_bdry : ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0) :
    IntegrableOn (fun z => G' z * g z) (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => G z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0))
        (Ioo a b ×ˢ Ioo c d) volume ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, G' z * g z) =
        -(∫ z in Ioo a b ×ˢ Ioo c d,
            G z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0)) := by
  obtain ⟨h1, h2, -, heq⟩ := rect_ibp_weak_fst hab hcd hG hG_deriv hG'_int hg
  have hbdry_zero :
      (∫ x in c..d, (G (b, x) * g (b, x) - G (a, x) * g (a, x))) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      dsimp only
      rw [uIcc_of_le hcd.le] at hx
      rw [hg_bdry _ (mem_frontier_rect_right hab hx), hg_bdry _ (mem_frontier_rect_left hab hx)]
      ring
  rw [hbdry_zero, add_zero] at heq
  exact ⟨h1, h2, heq⟩

/-- **Zero-boundary weak-flux integration by parts in the second variable**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 633–637). If `G` is
continuous on `[a, b] × [c, d]` (`a < b`, `c < d`), every interior horizontal slice `y ↦ G (t, y)`
has derivative `G' (t, x)` at `x ∈ (c, d)`, `G'` is integrable on `(a, b) × (c, d)`, and `g` is
`C¹` on `[a, b] × [c, d]` and vanishes on `frontier ([a, b] × [c, d])`, then both integrands are
integrable on `(a, b) × (c, d)` and `∫ G' * g = -∫ G * g_x`. -/
theorem rect_ibp_weak_zero_boundary_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {G G' g : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Icc a b ×ˢ Icc c d))
    (hG_deriv : ∀ t ∈ Ioo a b, ∀ x ∈ Ioo c d, HasDerivAt (fun y => G (t, y)) (G' (t, x)) x)
    (hG'_int : IntegrableOn G' (Ioo a b ×ˢ Ioo c d) volume)
    (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d))
    (hg_bdry : ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0) :
    IntegrableOn (fun z => G' z * g z) (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => G z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1))
        (Ioo a b ×ˢ Ioo c d) volume ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, G' z * g z) =
        -(∫ z in Ioo a b ×ˢ Ioo c d,
            G z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1)) := by
  obtain ⟨h1, h2, -, heq⟩ := rect_ibp_weak_snd hab hcd hG hG_deriv hG'_int hg
  have hbdry_zero :
      (∫ t in a..b, (G (t, d) * g (t, d) - G (t, c) * g (t, c))) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      dsimp only
      rw [uIcc_of_le hab.le] at ht
      rw [hg_bdry _ (mem_frontier_rect_top hcd ht), hg_bdry _ (mem_frontier_rect_bottom hcd ht)]
      ring
  rw [hbdry_zero, add_zero] at heq
  exact ⟨h1, h2, heq⟩

/-- **Zero-boundary `C¹` integration by parts in the first variable**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 633–637). For
`f, g ∈ C¹([a, b] × [c, d])` (`a < b`, `c < d`) with `g = 0` on `frontier ([a, b] × [c, d])`,
both integrands are integrable on `(a, b) × (c, d)` and `∫ f_t * g = -∫ f * g_t`. -/
theorem rect_ibp_zero_boundary_fst {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d))
    (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d))
    (hg_bdry : ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0) :
    IntegrableOn (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (1, 0) * g z)
        (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => f z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0))
        (Ioo a b ×ˢ Ioo c d) volume ∧
      (∫ z in Ioo a b ×ˢ Ioo c d,
          fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (1, 0) * g z) =
        -(∫ z in Ioo a b ×ˢ Ioo c d,
            f z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0)) :=
  rect_ibp_weak_zero_boundary_fst hab hcd hf.continuousOn
    (fun _ ht _ hx => (rect_hasDerivAt_interior hab hcd hf ht hx).1)
    (integrableOn_open_rect_of_continuousOn (rect_continuousOn_partials hab hcd hf).1)
    hg hg_bdry

/-- **Zero-boundary `C¹` integration by parts in the second variable**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 633–637). For
`f, g ∈ C¹([a, b] × [c, d])` (`a < b`, `c < d`) with `g = 0` on `frontier ([a, b] × [c, d])`,
both integrands are integrable on `(a, b) × (c, d)` and `∫ f_x * g = -∫ f * g_x`. -/
theorem rect_ibp_zero_boundary_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d))
    (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d))
    (hg_bdry : ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0) :
    IntegrableOn (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (0, 1) * g z)
        (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => f z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1))
        (Ioo a b ×ˢ Ioo c d) volume ∧
      (∫ z in Ioo a b ×ˢ Ioo c d,
          fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (0, 1) * g z) =
        -(∫ z in Ioo a b ×ˢ Ioo c d,
            f z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1)) :=
  rect_ibp_weak_zero_boundary_snd hab hcd hf.continuousOn
    (fun _ ht _ hx => (rect_hasDerivAt_interior hab hcd hf ht hx).2.2.2.1)
    (integrableOn_open_rect_of_continuousOn (rect_continuousOn_partials hab hcd hf).2)
    hg hg_bdry

/-- **Self integration by parts in the first variable with zero boundary values**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 637–639). If `g` is
`C¹` on `[a, b] × [c, d]` (`a < b`, `c < d`) and vanishes on `frontier ([a, b] × [c, d])`, then
`g_t * g` is integrable on `(a, b) × (c, d)` and `∫ g_t * g = 0`. -/
theorem rect_ibp_self_fst {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d))
    (hg_bdry : ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0) :
    IntegrableOn (fun z => fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0) * g z)
        (Ioo a b ×ˢ Ioo c d) volume ∧
      (∫ z in Ioo a b ×ˢ Ioo c d,
          fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0) * g z) = 0 := by
  obtain ⟨hint, -, heq⟩ := rect_ibp_zero_boundary_fst hab hcd hg hg hg_bdry
  have hcomm : (∫ z in Ioo a b ×ˢ Ioo c d,
      g z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0)) =
      ∫ z in Ioo a b ×ˢ Ioo c d,
        fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0) * g z := by
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => ?_
    ring
  rw [hcomm] at heq
  exact ⟨hint, by linarith⟩

/-- **Self integration by parts in the second variable with zero boundary values**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 637–639). If `g` is
`C¹` on `[a, b] × [c, d]` (`a < b`, `c < d`) and vanishes on `frontier ([a, b] × [c, d])`, then
`g_x * g` is integrable on `(a, b) × (c, d)` and `∫ g_x * g = 0`. -/
theorem rect_ibp_self_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d))
    (hg_bdry : ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0) :
    IntegrableOn (fun z => fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1) * g z)
        (Ioo a b ×ˢ Ioo c d) volume ∧
      (∫ z in Ioo a b ×ˢ Ioo c d,
          fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1) * g z) = 0 := by
  obtain ⟨hint, -, heq⟩ := rect_ibp_zero_boundary_snd hab hcd hg hg hg_bdry
  have hcomm : (∫ z in Ioo a b ×ˢ Ioo c d,
      g z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1)) =
      ∫ z in Ioo a b ×ˢ Ioo c d,
        fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1) * g z := by
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => ?_
    ring
  rw [hcomm] at heq
  exact ⟨hint, by linarith⟩

/-! ### 4. Vanishing of nonnegative continuous functions with zero integral -/

/-- **Nonnegative continuous function on a closed rectangle with zero integral vanishes**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 645–650). If `f` is
continuous and nonnegative on `[a, b] × [c, d]` (`a < b`, `c < d`), and its integral over the open
rectangle `(a, b) × (c, d)` is zero, then `f` vanishes at every point of `[a, b] × [c, d]`. -/
theorem rect_eq_zero_of_integral_eq_zero {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hf_nonneg : ∀ z ∈ Icc a b ×ˢ Icc c d, 0 ≤ f z)
    (hf_int : (∫ z in Ioo a b ×ˢ Ioo c d, f z) = 0) :
    ∀ z ∈ Icc a b ×ˢ Icc c d, f z = 0 := by
  have hint : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume :=
    integrableOn_open_rect_of_continuousOn hf_cont
  have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioo a b ×ˢ Ioo c d)] f :=
    ae_restrict_of_forall_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z hz =>
      hf_nonneg z (open_rect_subset_closed_rect a b c d hz)
  have hae_zero : f =ᵐ[volume.restrict (Ioo a b ×ˢ Ioo c d)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hint).mp hf_int
  have heq_open : EqOn f 0 (Ioo a b ×ˢ Ioo c d) :=
    Measure.eqOn_open_of_ae_eq hae_zero (isOpen_Ioo.prod isOpen_Ioo)
      (hf_cont.mono (open_rect_subset_closed_rect a b c d)) continuousOn_const
  have hcl : Icc a b ×ˢ Icc c d ⊆ closure (Ioo a b ×ˢ Ioo c d) := by
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]
  exact heq_open.of_subset_closure hf_cont continuousOn_const
    (open_rect_subset_closed_rect a b c d) hcl

end AnalysisBase.Domains

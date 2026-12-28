/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Classical calculus on a closed rectangle

This module proves the first- and second-order calculus facts on a non-degenerate closed rectangle
`Icc a b ×ˢ Icc c d` in `ℝ × ℝ` (`a < b`, `c < d`) used in Lemma 2.4 (`Linking Lemma`,
lines 494–627) and Theorem 1.2 (`uniq. assoc. prob.`, lines 631–659) of Almadeh, Bakaryan, Gomes,
and Üçer, *Ranking Mean-Field Planning Games* (`almadehRankingMeanFieldPlanning2026`,
`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`):

1. `rect_uniqueDiffOn`, `rect_continuousOn_partials`, `rect_hasDerivWithinAt_slices`, and
   `rect_hasDerivAt_interior`: unique differentiability on the closed rectangle, continuity of
   within-rectangle partial derivatives up to the boundary, one-dimensional slice derivatives
   within `[a, b]` and `[c, d]`, and identification with ambient and two-sided derivatives on the
   open interior `(a, b) × (c, d)`.
2. `rect_contDiffOn_partials` and `rect_mixed_partials_symm`: `C¹` regularity of first partial
   derivatives and symmetry `(f_t)_x = (f_x)_t` up to the boundary for `C²` functions on the
   closed rectangle.
3. `rect_ftc_slice_snd` and `rect_ftc_slice_fst`: fundamental theorem of calculus along horizontal
   and vertical slices of the closed rectangle, bundled with explicit `IntervalIntegrable`
   witnesses.
4. `rect_c1_integral_snd`, `rect_c2_integral_snd`, `rect_c1_integral_fst`, and
   `rect_c2_integral_fst`: joint `C¹` and `C²` regularity and partial derivatives up to the
   boundary for the parametric slice integrals `(t, x) ↦ ∫ y in c..x, g (t, y)` and
   `(t, x) ↦ ∫ s in a..t, g (s, x)`.
5. `rect_is_const_of_partials_eq_zero`: constancy on the closed rectangle of a `C¹` function whose
   partial derivatives vanish on the open interior.
6. `rect_contDiffOn_two_of_partials`: converse `C²` criterion on the closed rectangle from `C¹`
   regularity of `f` and of its two within-rectangle partial derivatives.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace AnalysisBase.Domains

private theorem clm_eq_fst_snd (L : (ℝ × ℝ) →L[ℝ] ℝ) :
    L = L (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + L (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  ext <;> simp

private theorem prod_dist_fst_le (p q : ℝ × ℝ) : dist p.1 q.1 ≤ dist p q := by
  rw [Prod.dist_eq]
  exact le_max_left _ _

private theorem prod_dist_snd_le (p q : ℝ × ℝ) : dist p.2 q.2 ≤ dist p q := by
  rw [Prod.dist_eq]
  exact le_max_right _ _

private theorem dist_le_of_mem_uIcc_left {s a b : ℝ} (hs : s ∈ uIcc a b) :
    dist s a ≤ dist b a := by
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith [hs.2]
  · rw [uIcc_of_ge hba] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hba)]
    linarith [hs.1]

private theorem closure_interior_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    closure (interior (Icc a b ×ˢ Icc c d)) = Icc a b ×ˢ Icc c d := by
  rw [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq,
    closure_Ioo hab.ne, closure_Ioo hcd.ne]

private theorem closure_open_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    closure (Ioo a b ×ˢ Ioo c d) = Icc a b ×ˢ Icc c d := by
  rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]

/-! ### 1. Unique differentiability, partial continuity, and slice derivatives -/

/-- **Unique differentiability on a closed rectangle** (`almadehRankingMeanFieldPlanning2026`,
Lemma 2.4, `Linking Lemma`, lines 494–627). For `a < b` and `c < d`, the closed rectangle
`[a, b] × [c, d]` has `UniqueDiffOn`, ensuring that within-rectangle Fréchet and directional
derivatives are uniquely determined at all interior, edge, and corner points. Thin restatement of
`(uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)` generalizing `[0, T] × [0, 1]`. -/
theorem rect_uniqueDiffOn {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    UniqueDiffOn ℝ (Icc a b ×ˢ Icc c d) :=
  (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)

/-- **Continuity of within-rectangle partial derivatives** (`almadehRankingMeanFieldPlanning2026`,
Lemma 2.4, `Linking Lemma`, lines 497–551 and 580–602). If `f` is `C¹` on the closed rectangle
`[a, b] × [c, d]` (`a < b`, `c < d`), then both directional derivatives within the closed
rectangle along `(1, 0)` and `(0, 1)` are continuous on `[a, b] × [c, d]`. The paper writes
`C¹(Ω̄)` on `[0, T] × [0, 1]`; `ContDiffOn ℝ 1` on `[a, b] × [c, d]` expresses the same regularity
without assuming anything about `f` outside the closed rectangle. -/
theorem rect_continuousOn_partials {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (1, 0))
        (Icc a b ×ˢ Icc c d) ∧
      ContinuousOn (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (0, 1))
        (Icc a b ×ˢ Icc c d) := by
  have hU := rect_uniqueDiffOn hab hcd
  have hfd : ContinuousOn (fderivWithin ℝ f (Icc a b ×ˢ Icc c d)) (Icc a b ×ˢ Icc c d) :=
    hf.continuousOn_fderivWithin hU le_rfl
  exact ⟨hfd.clm_apply continuousOn_const, hfd.clm_apply continuousOn_const⟩

/-- **One-dimensional slice derivatives on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, lines 514–517, 554–572, and
605–612). For `f` of class `C¹` on `[a, b] × [c, d]` (`a < b`, `c < d`) and any point
`(t, x) ∈ [a, b] × [c, d]` (including edge and corner points), the coordinate slices
`s ↦ f (s, x)` and `y ↦ f (t, y)` have derivatives within `[a, b]` at `t` and within `[c, d]` at
`x` equal to the within-rectangle partial derivatives along `(1, 0)` and `(0, 1)`, and `derivWithin`
agrees with these values. -/
theorem rect_hasDerivWithinAt_slices {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d))
    {t x : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc c d) :
    HasDerivWithinAt (fun s => f (s, x))
        (fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (1, 0)) (Icc a b) t ∧
      derivWithin (fun s => f (s, x)) (Icc a b) t =
        fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (1, 0) ∧
      HasDerivWithinAt (fun y => f (t, y))
        (fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (0, 1)) (Icc c d) x ∧
      derivWithin (fun y => f (t, y)) (Icc c d) x =
        fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (0, 1) := by
  have hdf : DifferentiableWithinAt ℝ f (Icc a b ×ˢ Icc c d) (t, x) :=
    (hf.differentiableOn one_ne_zero) (t, x) ⟨ht, hx⟩
  have h1 : HasDerivWithinAt (fun s => f (s, x))
      (fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (1, 0)) (Icc a b) t := by
    have hcurve : HasDerivWithinAt (fun s : ℝ => (s, x)) (1, 0) (Icc a b) t :=
      (hasDerivWithinAt_id t (Icc a b)).prodMk (hasDerivWithinAt_const t (Icc a b) x)
    have hmaps : MapsTo (fun s : ℝ => (s, x)) (Icc a b) (Icc a b ×ˢ Icc c d) :=
      fun s hs => ⟨hs, hx⟩
    exact hdf.hasFDerivWithinAt.comp_hasDerivWithinAt t hcurve hmaps
  have h2 : HasDerivWithinAt (fun y => f (t, y))
      (fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (0, 1)) (Icc c d) x := by
    have hcurve : HasDerivWithinAt (fun y : ℝ => (t, y)) (0, 1) (Icc c d) x :=
      (hasDerivWithinAt_const x (Icc c d) t).prodMk (hasDerivWithinAt_id x (Icc c d))
    have hmaps : MapsTo (fun y : ℝ => (t, y)) (Icc c d) (Icc a b ×ˢ Icc c d) :=
      fun y hy => ⟨ht, hy⟩
    exact hdf.hasFDerivWithinAt.comp_hasDerivWithinAt x hcurve hmaps
  exact ⟨h1, h1.derivWithin (uniqueDiffOn_Icc hab t ht),
    h2, h2.derivWithin (uniqueDiffOn_Icc hcd x hx)⟩

/-- **Interior partial and slice derivatives on an open rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, lines 528–550 and 589–593).
For `f` of class `C¹` on `[a, b] × [c, d]` (`a < b`, `c < d`) and an interior point
`(t, x) ∈ (a, b) × (c, d)`, the slices `s ↦ f (s, x)` and `y ↦ f (t, y)` have two-sided
derivatives `HasDerivAt` at `t` and `x`, and the within-rectangle partial derivatives coincide
with both the ambient directional derivatives `fderiv ℝ f (t, x) (1, 0)`,
`fderiv ℝ f (t, x) (0, 1)` and the scalar derivatives `deriv (fun s => f (s, x)) t`,
`deriv (fun y => f (t, y)) x`. -/
theorem rect_hasDerivAt_interior {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d))
    {t x : ℝ} (ht : t ∈ Ioo a b) (hx : x ∈ Ioo c d) :
    HasDerivAt (fun s => f (s, x))
        (fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (1, 0)) t ∧
      fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (1, 0) = fderiv ℝ f (t, x) (1, 0) ∧
      fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (1, 0) = deriv (fun s => f (s, x)) t ∧
      HasDerivAt (fun y => f (t, y))
        (fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (0, 1)) x ∧
      fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (0, 1) = fderiv ℝ f (t, x) (0, 1) ∧
      fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (0, 1) = deriv (fun y => f (t, y)) x := by
  have hmem : (t, x) ∈ Icc a b ×ˢ Icc c d := ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hx⟩
  have hnhds : Icc a b ×ˢ Icc c d ∈ 𝓝 (t, x) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (Icc_mem_nhds hx.1 hx.2)
  have hfd_eq : fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) = fderiv ℝ f (t, x) :=
    fderivWithin_of_mem_nhds hnhds
  obtain ⟨hs_w, -, hy_w, -⟩ :=
    rect_hasDerivWithinAt_slices hab hcd hf hmem.1 hmem.2
  have hs : HasDerivAt (fun s => f (s, x))
      (fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (1, 0)) t :=
    hs_w.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hy : HasDerivAt (fun y => f (t, y))
      (fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, x) (0, 1)) x :=
    hy_w.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  exact ⟨hs, congrArg (fun L => L (1, 0)) hfd_eq, hs.deriv.symm,
    hy, congrArg (fun L => L (0, 1)) hfd_eq, hy.deriv.symm⟩

/-! ### 2. `C²` regularity of first partials and symmetry of mixed partials -/

/-- **`C¹` regularity of partial derivatives of a `C²` function on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, lines 497–507, 551, and
586–593). If `f` is `C²` on `[a, b] × [c, d]` (`a < b`, `c < d`), then both within-rectangle
partial derivatives along `(1, 0)` and `(0, 1)` are `C¹` on `[a, b] × [c, d]`. -/
theorem rect_contDiffOn_partials {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d)) :
    ContDiffOn ℝ 1 (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (1, 0))
        (Icc a b ×ˢ Icc c d) ∧
      ContDiffOn ℝ 1 (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (0, 1))
        (Icc a b ×ˢ Icc c d) := by
  have hU := rect_uniqueDiffOn hab hcd
  have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ f (Icc a b ×ˢ Icc c d)) (Icc a b ×ˢ Icc c d) :=
    hf.fderivWithin hU (m := 1) (by norm_num)
  exact ⟨hfd.clm_apply contDiffOn_const, hfd.clm_apply contDiffOn_const⟩

/-- **Symmetry of mixed partial derivatives up to the boundary of a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, lines 528–532). For `f` of
class `C²` on `[a, b] × [c, d]` (`a < b`, `c < d`), the mixed partial derivatives `(f_t)_x` and
`(f_x)_t` within `[a, b] × [c, d]` agree at every point `z ∈ [a, b] × [c, d]`, including edges
and corners, by second-derivative symmetry on the dense open interior `(a, b) × (c, d)` and
continuity up to its closure (`ContDiffWithinAt.isSymmSndFDerivWithinAt`). -/
theorem rect_mixed_partials_symm {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d))
    {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc c d) :
    fderivWithin ℝ (fun w => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) w (1, 0))
        (Icc a b ×ˢ Icc c d) z (0, 1) =
      fderivWithin ℝ (fun w => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) w (0, 1))
        (Icc a b ×ˢ Icc c d) z (1, 0) := by
  let R := Icc a b ×ˢ Icc c d
  have hU : UniqueDiffOn ℝ R := rect_uniqueDiffOn hab hcd
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ f R) R z :=
    ((hf.fderivWithin hU (m := 1) (by norm_num)).differentiableOn one_ne_zero) z hz
  change fderivWithin ℝ (fun w => (fderivWithin ℝ f R w) (1, 0)) R z (0, 1) =
    fderivWithin ℝ (fun w => (fderivWithin ℝ f R w) (0, 1)) R z (1, 0)
  rw [fderivWithin_clm_apply (hU z hz) hd (differentiableWithinAt_const _),
    fderivWithin_clm_apply (hU z hz) hd (differentiableWithinAt_const _)]
  simp only [fderivWithin_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  have hz_cl : z ∈ closure (interior R) := by
    rw [closure_interior_rect hab hcd]
    exact hz
  exact ((hf z hz).isSymmSndFDerivWithinAt (by simp) hU hz_cl hz).eq (0, 1) (1, 0)

/-! ### 3. Fundamental theorem of calculus along slices -/

/-- **Fundamental theorem of calculus on a horizontal slice of a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, lines 544–548, 594–597, and
616–624). If `f` is `C¹` on `[a, b] × [c, d]` (`a < b`, `c < d`), then for any `t ∈ [a, b]` and
`x₁, x₂ ∈ [c, d]`, the horizontal slice of `f_x` is interval-integrable on `x₁..x₂` and
`f (t, x₂) - f (t, x₁) = ∫ y in x₁..x₂, f_x (t, y)`. Taking `x₁ = c` and `x₂ = x` gives
`f (t, x) - f (t, c) = ∫ y in c..x, f_x (t, y)` as used in the paper on `[0, T] × [0, 1]`. -/
theorem rect_ftc_slice_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d))
    {t x₁ x₂ : ℝ} (ht : t ∈ Icc a b) (hx₁ : x₁ ∈ Icc c d) (hx₂ : x₂ ∈ Icc c d) :
    IntervalIntegrable
        (fun y => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, y) (0, 1)) volume x₁ x₂ ∧
      f (t, x₂) - f (t, x₁) =
        ∫ y in x₁..x₂, fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, y) (0, 1) := by
  have hsub : uIcc x₁ x₂ ⊆ Icc c d := uIcc_subset_Icc hx₁ hx₂
  have hfx_cont : ContinuousOn
      (fun y => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, y) (0, 1)) (Icc c d) :=
    (rect_continuousOn_partials hab hcd hf).2.comp
      (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ht, hy⟩
  have hint : IntervalIntegrable
      (fun y => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, y) (0, 1)) volume x₁ x₂ :=
    (hfx_cont.mono hsub).intervalIntegrable
  have hf_cont : ContinuousOn (fun y => f (t, y)) (uIcc x₁ x₂) :=
    hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨ht, hsub hy⟩
  have hderiv : ∀ y ∈ Ioo (min x₁ x₂) (max x₁ x₂),
      HasDerivWithinAt (fun r => f (t, r))
        (fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (t, y) (0, 1)) (Ioi y) y := by
    intro y hy
    have hy_Ioo : y ∈ Ioo c d :=
      ⟨lt_of_le_of_lt (le_min hx₁.1 hx₂.1) hy.1, lt_of_lt_of_le hy.2 (max_le hx₁.2 hx₂.2)⟩
    have hw := (rect_hasDerivWithinAt_slices hab hcd hf ht (Ioo_subset_Icc_self hy_Ioo)).2.2.1
    exact (hw.hasDerivAt (Icc_mem_nhds hy_Ioo.1 hy_Ioo.2)).hasDerivWithinAt
  exact ⟨hint, (intervalIntegral.integral_eq_sub_of_hasDeriv_right hf_cont hderiv hint).symm⟩

/-- **Fundamental theorem of calculus on a vertical slice of a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, lines 598–601 and 610–615).
If `f` is `C¹` on `[a, b] × [c, d]` (`a < b`, `c < d`), then for any `t₁, t₂ ∈ [a, b]` and
`x ∈ [c, d]` (including the lateral boundary points `x = c` and `x = d`), the vertical slice of
`f_t` is interval-integrable on `t₁..t₂` and `f (t₂, x) - f (t₁, x) = ∫ s in t₁..t₂, f_t (s, x)`.
Taking `t₁ = a` and `t₂ = t` gives `f (t, x) - f (a, x) = ∫ s in a..t, f_t (s, x)`. -/
theorem rect_ftc_slice_fst {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d))
    {t₁ t₂ x : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (hx : x ∈ Icc c d) :
    IntervalIntegrable
        (fun s => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (s, x) (1, 0)) volume t₁ t₂ ∧
      f (t₂, x) - f (t₁, x) =
        ∫ s in t₁..t₂, fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (s, x) (1, 0) := by
  have hsub : uIcc t₁ t₂ ⊆ Icc a b := uIcc_subset_Icc ht₁ ht₂
  have hft_cont : ContinuousOn
      (fun s => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (s, x) (1, 0)) (Icc a b) :=
    (rect_continuousOn_partials hab hcd hf).1.comp
      (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hx⟩
  have hint : IntervalIntegrable
      (fun s => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (s, x) (1, 0)) volume t₁ t₂ :=
    (hft_cont.mono hsub).intervalIntegrable
  have hf_cont : ContinuousOn (fun s => f (s, x)) (uIcc t₁ t₂) :=
    hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨hsub hs, hx⟩
  have hderiv : ∀ s ∈ Ioo (min t₁ t₂) (max t₁ t₂),
      HasDerivWithinAt (fun r => f (r, x))
        (fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (s, x) (1, 0)) (Ioi s) s := by
    intro s hs
    have hs_Ioo : s ∈ Ioo a b :=
      ⟨lt_of_le_of_lt (le_min ht₁.1 ht₂.1) hs.1, lt_of_lt_of_le hs.2 (max_le ht₁.2 ht₂.2)⟩
    have hw := (rect_hasDerivWithinAt_slices hab hcd hf (Ioo_subset_Icc_self hs_Ioo) hx).1
    exact (hw.hasDerivAt (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)).hasDerivWithinAt
  exact ⟨hint, (intervalIntegral.integral_eq_sub_of_hasDeriv_right hf_cont hderiv hint).symm⟩

/-! ### 4. Differentiation of parametric slice integrals up to the boundary -/

private theorem rect_contDiffOn_two_of_partials_aux {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d))
    (hft : ContDiffOn ℝ 1 (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (1, 0))
      (Icc a b ×ˢ Icc c d))
    (hfx : ContDiffOn ℝ 1 (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (0, 1))
      (Icc a b ×ˢ Icc c d)) :
    ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d) := by
  let R := Icc a b ×ˢ Icc c d
  have hU : UniqueDiffOn ℝ R := rect_uniqueDiffOn hab hcd
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hU]
  refine ⟨hf.differentiableOn one_ne_zero, by simp, ?_⟩
  have hfun : fderivWithin ℝ f R = fun z =>
      fderivWithin ℝ f R z (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fderivWithin ℝ f R z (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun z => clm_eq_fst_snd (fderivWithin ℝ f R z)
  rw [hfun]
  exact (hft.smul contDiffOn_const).add (hfx.smul contDiffOn_const)

private theorem continuousOn_rect_integral_snd {a b c d : ℝ} (_hab : a < b) (hcd : c < d)
    {h : ℝ × ℝ → ℝ} (hh : ContinuousOn h (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun z : ℝ × ℝ => ∫ y in c..z.2, h (z.1, y)) (Icc a b ×ˢ Icc c d) := by
  let R := Icc a b ×ˢ Icc c d
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hR_comp.exists_bound_of_continuousOn hh
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hdc_pos : 0 < d - c := sub_pos.mpr hcd
  have hh_uc : UniformContinuousOn h R := hR_comp.uniformContinuousOn_of_continuous hh
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hUC⟩ :=
    Metric.uniformContinuousOn_iff.mp hh_uc (ε / (2 * (d - c))) (by positivity)
  refine ⟨min δ₁ (ε / (2 * M')), lt_min hδ₁ (by positivity), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩ hdist
  have ht_dist : dist t t₀ < δ₁ :=
    lt_of_le_of_lt (prod_dist_fst_le (t, x) (t₀, x₀)) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hx_dist : |x - x₀| < ε / (2 * M') := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (prod_dist_snd_le (t, x) (t₀, x₀))
      (lt_of_lt_of_le hdist (min_le_right _ _))
  have hc_mem : c ∈ Icc c d := left_mem_Icc.mpr hcd.le
  have hcont_t : ContinuousOn (fun y => h (t, y)) (Icc c d) :=
    hh.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ht, hy⟩
  have hcont_t₀ : ContinuousOn (fun y => h (t₀, y)) (Icc c d) :=
    hh.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ht₀, hy⟩
  have hint_t_cx₀ : IntervalIntegrable (fun y => h (t, y)) volume c x₀ :=
    (hcont_t.mono (uIcc_subset_Icc hc_mem hx₀)).intervalIntegrable
  have hint_t_x₀x : IntervalIntegrable (fun y => h (t, y)) volume x₀ x :=
    (hcont_t.mono (uIcc_subset_Icc hx₀ hx)).intervalIntegrable
  have hint_t₀_cx₀ : IntervalIntegrable (fun y => h (t₀, y)) volume c x₀ :=
    (hcont_t₀.mono (uIcc_subset_Icc hc_mem hx₀)).intervalIntegrable
  have hsplit : (∫ y in c..x, h (t, y)) - (∫ y in c..x₀, h (t₀, y)) =
      (∫ y in c..x₀, (h (t, y) - h (t₀, y))) + ∫ y in x₀..x, h (t, y) := by
    rw [intervalIntegral.integral_sub hint_t_cx₀ hint_t₀_cx₀,
      ← intervalIntegral.integral_add_adjacent_intervals hint_t_cx₀ hint_t_x₀x]
    ring
  rw [dist_eq_norm, hsplit]
  have h1 : ‖∫ y in c..x₀, (h (t, y) - h (t₀, y))‖ ≤ ε / 2 := by
    have hbnd : ∀ y ∈ Set.uIoc c x₀, ‖h (t, y) - h (t₀, y)‖ ≤ ε / (2 * (d - c)) := by
      intro y hy
      have hy_cd : y ∈ Icc c d := uIcc_subset_Icc hc_mem hx₀ (uIoc_subset_uIcc hy)
      have hd_ty : dist (t, y) (t₀, y) < δ₁ := by
        simpa [Prod.dist_eq] using ht_dist
      rw [← dist_eq_norm]
      exact (hUC (t, y) ⟨ht, hy_cd⟩ (t₀, y) ⟨ht₀, hy_cd⟩ hd_ty).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    have hx₀c : |x₀ - c| ≤ d - c := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx₀.1)]
      linarith [hx₀.2]
    calc
      ‖∫ y in c..x₀, (h (t, y) - h (t₀, y))‖ ≤ ε / (2 * (d - c)) * |x₀ - c| := hle
      _ ≤ ε / (2 * (d - c)) * (d - c) := by gcongr
      _ = ε / 2 := by field_simp [hdc_pos.ne']
  have h2 : ‖∫ y in x₀..x, h (t, y)‖ < ε / 2 := by
    have hbnd : ∀ y ∈ Set.uIoc x₀ x, ‖h (t, y)‖ ≤ M' := by
      intro y hy
      have hy_cd : y ∈ Icc c d := uIcc_subset_Icc hx₀ hx (uIoc_subset_uIcc hy)
      exact (hM (t, y) ⟨ht, hy_cd⟩).trans (le_max_left M 1)
    calc
      ‖∫ y in x₀..x, h (t, y)‖ ≤ M' * |x - x₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbnd
      _ < M' * (ε / (2 * M')) := mul_lt_mul_of_pos_left hx_dist hM'_pos
      _ = ε / 2 := by field_simp [hM'_pos.ne']
  calc
    ‖(∫ y in c..x₀, (h (t, y) - h (t₀, y))) + ∫ y in x₀..x, h (t, y)‖
        ≤ ‖∫ y in c..x₀, (h (t, y) - h (t₀, y))‖ + ‖∫ y in x₀..x, h (t, y)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
    _ = ε := add_halves ε

private theorem hasFDerivWithinAt_rect_integral_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d))
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ Icc a b ×ˢ Icc c d) :
    HasFDerivWithinAt (fun z : ℝ × ℝ => ∫ y in c..z.2, g (z.1, y))
      ((∫ y in c..z₀.2, fderivWithin ℝ g (Icc a b ×ˢ Icc c d) (z₀.1, y) (1, 0)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        g z₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Icc a b ×ˢ Icc c d) z₀ := by
  rcases z₀ with ⟨t₀, x₀⟩
  rcases hz₀ with ⟨ht₀, hx₀⟩
  let R := Icc a b ×ˢ Icc c d
  let gt : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ g R z (1, 0)
  let L₀ : (ℝ × ℝ) →L[ℝ] ℝ :=
    (∫ y in c..x₀, gt (t₀, y)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      g (t₀, x₀) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hg_cont : ContinuousOn g R := hg.continuousOn
  have hgt_cont : ContinuousOn gt R := (rect_continuousOn_partials hab hcd hg).1
  have hg_uc : UniformContinuousOn g R := hR_comp.uniformContinuousOn_of_continuous hg_cont
  have hgt_uc : UniformContinuousOn gt R := hR_comp.uniformContinuousOn_of_continuous hgt_cont
  have hdc_pos : 0 < d - c := sub_pos.mpr hcd
  have hc_mem : c ∈ Icc c d := left_mem_Icc.mpr hcd.le
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hgt_near⟩ :=
    Metric.uniformContinuousOn_iff.mp hgt_uc (ε / (2 * (d - c))) (by positivity)
  obtain ⟨δ₂, hδ₂, hg_near⟩ :=
    Metric.uniformContinuousOn_iff.mp hg_uc (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨t, x⟩ hdist ⟨ht, hx⟩
  have hdist₁ : dist (t, x) (t₀, x₀) < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : dist (t, x) (t₀, x₀) < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hcont_gt₀ : ContinuousOn (fun y => gt (t₀, y)) (Icc c d) :=
    hgt_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ht₀, hy⟩
  have hcont_t : ContinuousOn (fun y => g (t, y)) (Icc c d) :=
    hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ht, hy⟩
  have hcont_t₀ : ContinuousOn (fun y => g (t₀, y)) (Icc c d) :=
    hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ht₀, hy⟩
  have hint_t_cx₀ : IntervalIntegrable (fun y => g (t, y)) volume c x₀ :=
    (hcont_t.mono (uIcc_subset_Icc hc_mem hx₀)).intervalIntegrable
  have hint_t_x₀x : IntervalIntegrable (fun y => g (t, y)) volume x₀ x :=
    (hcont_t.mono (uIcc_subset_Icc hx₀ hx)).intervalIntegrable
  have hint_t₀_cx₀ : IntervalIntegrable (fun y => g (t₀, y)) volume c x₀ :=
    (hcont_t₀.mono (uIcc_subset_Icc hc_mem hx₀)).intervalIntegrable
  have hint_gt₀_cx₀ : IntervalIntegrable (fun y => gt (t₀, y)) volume c x₀ :=
    (hcont_gt₀.mono (uIcc_subset_Icc hc_mem hx₀)).intervalIntegrable
  have hdecomp :
      (∫ y in c..x, g (t, y)) - (∫ y in c..x₀, g (t₀, y)) - L₀ ((t, x) - (t₀, x₀)) =
        (∫ y in c..x₀, (g (t, y) - g (t₀, y) - (t - t₀) * gt (t₀, y))) +
          ∫ y in x₀..x, (g (t, y) - g (t₀, x₀)) := by
    have hL : L₀ ((t, x) - (t₀, x₀)) =
        (t - t₀) * (∫ y in c..x₀, gt (t₀, y)) + (x - x₀) * g (t₀, x₀) := by
      simp [L₀, mul_comm]
    rw [hL, intervalIntegral.integral_sub (hint_t_cx₀.sub hint_t₀_cx₀)
        (hint_gt₀_cx₀.const_mul (t - t₀)),
      intervalIntegral.integral_sub hint_t_cx₀ hint_t₀_cx₀,
      intervalIntegral.integral_const_mul (t - t₀),
      intervalIntegral.integral_sub hint_t_x₀x intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul,
      ← intervalIntegral.integral_add_adjacent_intervals hint_t_cx₀ hint_t_x₀x]
    ring
  rw [hdecomp]
  have hnorm_t : ‖t - t₀‖ ≤ ‖(t, x) - (t₀, x₀)‖ := by
    change ‖((t, x) - (t₀, x₀)).1‖ ≤ ‖(t, x) - (t₀, x₀)‖
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hnorm_x : |x - x₀| ≤ ‖(t, x) - (t₀, x₀)‖ := by
    rw [← Real.norm_eq_abs]
    change ‖((t, x) - (t₀, x₀)).2‖ ≤ ‖(t, x) - (t₀, x₀)‖
    rw [Prod.norm_def]
    exact le_max_right _ _
  have h1 : ‖∫ y in c..x₀, (g (t, y) - g (t₀, y) - (t - t₀) * gt (t₀, y))‖ ≤
      ε / 2 * ‖(t, x) - (t₀, x₀)‖ := by
    have hbnd : ∀ y ∈ Set.uIoc c x₀,
        ‖g (t, y) - g (t₀, y) - (t - t₀) * gt (t₀, y)‖ ≤
          ε / (2 * (d - c)) * ‖t - t₀‖ := by
      intro y hy
      have hy_cd : y ∈ Icc c d := uIcc_subset_Icc hc_mem hx₀ (uIoc_subset_uIcc hy)
      let ψ : ℝ → ℝ := fun s => g (s, y) - (s - t₀) * gt (t₀, y)
      have hψ_deriv : ∀ s ∈ uIcc t₀ t,
          HasDerivWithinAt ψ (gt (s, y) - gt (t₀, y)) (uIcc t₀ t) s := by
        intro s hs
        have hs_ab : s ∈ Icc a b := uIcc_subset_Icc ht₀ ht hs
        have hg_s : HasDerivWithinAt (fun r => g (r, y)) (gt (s, y)) (uIcc t₀ t) s :=
          ((rect_hasDerivWithinAt_slices hab hcd hg hs_ab hy_cd).1).mono
            (uIcc_subset_Icc ht₀ ht)
        have hlin_s : HasDerivWithinAt (fun r => (r - t₀) * gt (t₀, y)) (gt (t₀, y))
            (uIcc t₀ t) s := by
          simpa using
            ((hasDerivWithinAt_id s (uIcc t₀ t)).sub_const t₀).mul_const (gt (t₀, y))
        exact hg_s.sub hlin_s
      have hψ_bnd : ∀ s ∈ uIcc t₀ t, ‖gt (s, y) - gt (t₀, y)‖ ≤ ε / (2 * (d - c)) := by
        intro s hs
        have hs_ab : s ∈ Icc a b := uIcc_subset_Icc ht₀ ht hs
        have hst₀ : dist (s, y) (t₀, y) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact lt_of_le_of_lt (dist_le_of_mem_uIcc_left hs)
            (lt_of_le_of_lt (prod_dist_fst_le (t, x) (t₀, x₀)) hdist₁)
        rw [← dist_eq_norm]
        exact (hgt_near (s, y) ⟨hs_ab, hy_cd⟩ (t₀, y) ⟨ht₀, hy_cd⟩ hst₀).le
      have hmvt := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le
        hψ_deriv hψ_bnd left_mem_uIcc right_mem_uIcc
      have hψ_eq : ψ t - ψ t₀ = g (t, y) - g (t₀, y) - (t - t₀) * gt (t₀, y) := by
        simp only [ψ]
        ring
      rwa [hψ_eq] at hmvt
    have hx₀c : |x₀ - c| ≤ d - c := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx₀.1)]
      linarith [hx₀.2]
    calc
      ‖∫ y in c..x₀, (g (t, y) - g (t₀, y) - (t - t₀) * gt (t₀, y))‖
          ≤ ε / (2 * (d - c)) * ‖t - t₀‖ * |x₀ - c| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbnd
      _ ≤ ε / (2 * (d - c)) * ‖(t, x) - (t₀, x₀)‖ * (d - c) := by gcongr
      _ = ε / 2 * ‖(t, x) - (t₀, x₀)‖ := by field_simp [hdc_pos.ne']
  have h2 : ‖∫ y in x₀..x, (g (t, y) - g (t₀, x₀))‖ ≤ ε / 2 * ‖(t, x) - (t₀, x₀)‖ := by
    have hbnd : ∀ y ∈ Set.uIoc x₀ x, ‖g (t, y) - g (t₀, x₀)‖ ≤ ε / 2 := by
      intro y hy
      have hy_uIcc : y ∈ uIcc x₀ x := uIoc_subset_uIcc hy
      have hy_cd : y ∈ Icc c d := uIcc_subset_Icc hx₀ hx hy_uIcc
      have hd_ty : dist (t, y) (t₀, x₀) < δ₂ := by
        rw [Prod.dist_eq]
        refine max_lt (lt_of_le_of_lt (prod_dist_fst_le (t, x) (t₀, x₀)) hdist₂) ?_
        exact lt_of_le_of_lt (dist_le_of_mem_uIcc_left hy_uIcc)
          (lt_of_le_of_lt (prod_dist_snd_le (t, x) (t₀, x₀)) hdist₂)
      rw [← dist_eq_norm]
      exact (hg_near (t, y) ⟨ht, hy_cd⟩ (t₀, x₀) ⟨ht₀, hx₀⟩ hd_ty).le
    calc
      ‖∫ y in x₀..x, (g (t, y) - g (t₀, x₀))‖ ≤ ε / 2 * |x - x₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbnd
      _ ≤ ε / 2 * ‖(t, x) - (t₀, x₀)‖ := by gcongr
  calc
    ‖(∫ y in c..x₀, (g (t, y) - g (t₀, y) - (t - t₀) * gt (t₀, y))) +
        ∫ y in x₀..x, (g (t, y) - g (t₀, x₀))‖
        ≤ ‖∫ y in c..x₀, (g (t, y) - g (t₀, y) - (t - t₀) * gt (t₀, y))‖ +
            ‖∫ y in x₀..x, (g (t, y) - g (t₀, x₀))‖ := norm_add_le _ _
    _ ≤ ε / 2 * ‖(t, x) - (t₀, x₀)‖ + ε / 2 * ‖(t, x) - (t₀, x₀)‖ := add_le_add h1 h2
    _ = ε * ‖(t, x) - (t₀, x₀)‖ := by ring

/-- **Joint `C¹` regularity and partial derivatives of a horizontal parametric integral**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, lines 502, 514–517, 535–537,
and 579–585). If `g` is `C¹` on `[a, b] × [c, d]` (`a < b`, `c < d`), then
`Φ (t, x) = ∫ y in c..x, g (t, y)` is `C¹` on `[a, b] × [c, d]`, and for every
`z = (t, x) ∈ [a, b] × [c, d]` (including boundary points), both `y ↦ g (t, y)` and
`y ↦ g_t (t, y)` are interval-integrable on `c..x`, `Φ_x z = g z`, and
`Φ_t (t, x) = ∫ y in c..x, g_t (t, y)`. -/
theorem rect_c1_integral_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => ∫ y in c..z.2, g (z.1, y)) (Icc a b ×ˢ Icc c d) ∧
      (∀ z ∈ Icc a b ×ˢ Icc c d,
        IntervalIntegrable (fun y => g (z.1, y)) volume c z.2 ∧
        IntervalIntegrable
          (fun y => fderivWithin ℝ g (Icc a b ×ˢ Icc c d) (z.1, y) (1, 0)) volume c z.2 ∧
        fderivWithin ℝ (fun w : ℝ × ℝ => ∫ y in c..w.2, g (w.1, y))
          (Icc a b ×ˢ Icc c d) z (0, 1) = g z ∧
        fderivWithin ℝ (fun w : ℝ × ℝ => ∫ y in c..w.2, g (w.1, y))
          (Icc a b ×ˢ Icc c d) z (1, 0) =
          ∫ y in c..z.2, fderivWithin ℝ g (Icc a b ×ˢ Icc c d) (z.1, y) (1, 0)) := by
  let R := Icc a b ×ˢ Icc c d
  let Φ : ℝ × ℝ → ℝ := fun z => ∫ y in c..z.2, g (z.1, y)
  let gt : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ g R z (1, 0)
  have hU : UniqueDiffOn ℝ R := rect_uniqueDiffOn hab hcd
  have hgt_cont : ContinuousOn gt R := (rect_continuousOn_partials hab hcd hg).1
  have hfd_eq : ∀ z ∈ R, fderivWithin ℝ Φ R z =
      (∫ y in c..z.2, gt (z.1, y)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        g z • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    fun z hz => (hasFDerivWithinAt_rect_integral_snd hab hcd hg hz).fderivWithin (hU z hz)
  have hΦ_c1 : ContDiffOn ℝ 1 Φ R := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hU]
    refine ⟨fun z hz =>
      (hasFDerivWithinAt_rect_integral_snd hab hcd hg hz).differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    have hcont_L : ContinuousOn (fun z : ℝ × ℝ =>
        (∫ y in c..z.2, gt (z.1, y)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          g z • ContinuousLinearMap.snd ℝ ℝ ℝ) R :=
      ((continuousOn_rect_integral_snd hab hcd hgt_cont).smul continuousOn_const).add
        (hg.continuousOn.smul continuousOn_const)
    exact hcont_L.congr hfd_eq
  refine ⟨hΦ_c1, fun z hz => ?_⟩
  have hc_mem : c ∈ Icc c d := left_mem_Icc.mpr hcd.le
  have hsub : uIcc c z.2 ⊆ Icc c d := uIcc_subset_Icc hc_mem hz.2
  have hg_int : IntervalIntegrable (fun y => g (z.1, y)) volume c z.2 :=
    ((hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨hz.1, hy⟩).mono hsub).intervalIntegrable
  have hgt_int : IntervalIntegrable (fun y => gt (z.1, y)) volume c z.2 :=
    ((hgt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨hz.1, hy⟩).mono hsub).intervalIntegrable
  have hzx : fderivWithin ℝ Φ R z (0, 1) = g z := by
    rw [hfd_eq z hz]
    simp
  have hzt : fderivWithin ℝ Φ R z (1, 0) = ∫ y in c..z.2, gt (z.1, y) := by
    rw [hfd_eq z hz]
    simp
  exact ⟨hg_int, hgt_int, hzx, hzt⟩

/-- **`C²` regularity of a horizontal parametric integral on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, lines 502, 535–551, and 586).
If `g` is `C¹` on `[a, b] × [c, d]` (`a < b`, `c < d`) and `(t, x) ↦ ∫ y in c..x, g_t (t, y)` is
also `C¹` on `[a, b] × [c, d]`, then `(t, x) ↦ ∫ y in c..x, g (t, y)` is `C²` on
`[a, b] × [c, d]`. In Lemma 2.4 (line 551), `g` itself is only `C¹`, while the associated PDE
identifies `∫_0^x g_t (t, y) dy` with a `C¹` expression, yielding `u ∈ C²(Ω̄)`. -/
theorem rect_c2_integral_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d))
    (hgt : ContDiffOn ℝ 1
      (fun z : ℝ × ℝ =>
        ∫ y in c..z.2, fderivWithin ℝ g (Icc a b ×ˢ Icc c d) (z.1, y) (1, 0))
      (Icc a b ×ˢ Icc c d)) :
    ContDiffOn ℝ 2 (fun z : ℝ × ℝ => ∫ y in c..z.2, g (z.1, y)) (Icc a b ×ˢ Icc c d) := by
  obtain ⟨hΦ, hparts⟩ := rect_c1_integral_snd hab hcd hg
  refine rect_contDiffOn_two_of_partials_aux hab hcd hΦ ?_ ?_
  · exact hgt.congr fun z hz => (hparts z hz).2.2.2
  · exact hg.congr fun z hz => (hparts z hz).2.2.1

/-- **Joint `C¹` regularity and partial derivatives of a vertical parametric integral**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, lines 503, 514–517, 535–537,
and 579–585). Symmetric counterpart of `rect_c1_integral_snd` with the two coordinates exchanged:
if `g` is `C¹` on `[a, b] × [c, d]` (`a < b`, `c < d`), then `Ψ (t, x) = ∫ s in a..t, g (s, x)`
is `C¹` on `[a, b] × [c, d]`, with explicit `IntervalIntegrable` witnesses on `a..t`,
`Ψ_t z = g z`, and `Ψ_x (t, x) = ∫ s in a..t, g_x (s, x)` on `[a, b] × [c, d]`. -/
theorem rect_c1_integral_fst {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => ∫ s in a..z.1, g (s, z.2)) (Icc a b ×ˢ Icc c d) ∧
      (∀ z ∈ Icc a b ×ˢ Icc c d,
        IntervalIntegrable (fun s => g (s, z.2)) volume a z.1 ∧
        IntervalIntegrable
          (fun s => fderivWithin ℝ g (Icc a b ×ˢ Icc c d) (s, z.2) (0, 1)) volume a z.1 ∧
        fderivWithin ℝ (fun w : ℝ × ℝ => ∫ s in a..w.1, g (s, w.2))
          (Icc a b ×ˢ Icc c d) z (1, 0) = g z ∧
        fderivWithin ℝ (fun w : ℝ × ℝ => ∫ s in a..w.1, g (s, w.2))
          (Icc a b ×ˢ Icc c d) z (0, 1) =
          ∫ s in a..z.1, fderivWithin ℝ g (Icc a b ×ˢ Icc c d) (s, z.2) (0, 1)) := by
  let R := Icc a b ×ˢ Icc c d
  let R' := Icc c d ×ˢ Icc a b
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hmaps_symm : MapsTo e.symm R' R := fun w hw => ⟨hw.2, hw.1⟩
  have hmaps_e : MapsTo e R R' := fun z hz => ⟨hz.2, hz.1⟩
  have hg' : ContDiffOn ℝ 1 (g ∘ e.symm) R' :=
    hg.comp e.symm.contDiff.contDiffOn hmaps_symm
  obtain ⟨hΦ', hparts'⟩ := rect_c1_integral_snd hcd hab hg'
  have hΨ_eq : (fun z : ℝ × ℝ => ∫ s in a..z.1, g (s, z.2)) =
      (fun w : ℝ × ℝ => ∫ s in a..w.2, (g ∘ e.symm) (w.1, s)) ∘ e := rfl
  have hΨ_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => ∫ s in a..z.1, g (s, z.2)) R := by
    rw [hΨ_eq]
    exact hΦ'.comp e.contDiff.contDiffOn hmaps_e
  have hU : UniqueDiffOn ℝ R := rect_uniqueDiffOn hab hcd
  have hU' : UniqueDiffOn ℝ R' := rect_uniqueDiffOn hcd hab
  have hg'_part : ∀ w ∈ R',
      fderivWithin ℝ (g ∘ e.symm) R' w (1, 0) =
        fderivWithin ℝ g R (e.symm w) (0, 1) := by
    intro w hw
    have hd : DifferentiableWithinAt ℝ g R (e.symm w) :=
      (hg.differentiableOn one_ne_zero) (e.symm w) (hmaps_symm hw)
    have hcomp := fderivWithin_comp w hd e.symm.differentiableWithinAt hmaps_symm (hU' w hw)
    rw [hcomp, ContinuousLinearMap.comp_apply, e.symm.fderivWithin (hU' w hw)]
    rfl
  refine ⟨hΨ_c1, fun z hz => ?_⟩
  obtain ⟨hint1, hint2, hdx', hdt'⟩ := hparts' (e z) (hmaps_e hz)
  have hint2_congr : EqOn
      (fun s => fderivWithin ℝ (g ∘ e.symm) R' ((e z).1, s) (1, 0))
      (fun s => fderivWithin ℝ g R (s, z.2) (0, 1)) (uIcc a z.1) := by
    intro s hs
    have hs_ab : s ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hz.1 hs
    exact hg'_part (z.2, s) ⟨hz.2, hs_ab⟩
  have hint2' : IntervalIntegrable
      (fun s => fderivWithin ℝ g R (s, z.2) (0, 1)) volume a z.1 :=
    hint2.congr (hint2_congr.mono uIoc_subset_uIcc)
  have hdΦ' : DifferentiableWithinAt ℝ
      (fun w : ℝ × ℝ => ∫ s in a..w.2, (g ∘ e.symm) (w.1, s)) R' (e z) :=
    (hΦ'.differentiableOn one_ne_zero) (e z) (hmaps_e hz)
  have hcomp_Ψ : fderivWithin ℝ (fun w : ℝ × ℝ => ∫ s in a..w.1, g (s, w.2)) R z =
      (fderivWithin ℝ (fun w : ℝ × ℝ => ∫ s in a..w.2, (g ∘ e.symm) (w.1, s)) R' (e z)).comp
        (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    rw [hΨ_eq, fderivWithin_comp z hdΦ' e.differentiableWithinAt hmaps_e (hU z hz),
      e.fderivWithin (hU z hz)]
  have hΨ_t : fderivWithin ℝ (fun w : ℝ × ℝ => ∫ s in a..w.1, g (s, w.2)) R z (1, 0) = g z := by
    rw [hcomp_Ψ, ContinuousLinearMap.comp_apply]
    exact hdx'
  have hΨ_x : fderivWithin ℝ (fun w : ℝ × ℝ => ∫ s in a..w.1, g (s, w.2)) R z (0, 1) =
      ∫ s in a..z.1, fderivWithin ℝ g R (s, z.2) (0, 1) := by
    rw [hcomp_Ψ, ContinuousLinearMap.comp_apply]
    change fderivWithin ℝ (fun w : ℝ × ℝ => ∫ s in a..w.2, (g ∘ e.symm) (w.1, s)) R' (e z)
        (1, 0) = _
    rw [hdt']
    exact intervalIntegral.integral_congr hint2_congr
  exact ⟨hint1, hint2', hΨ_t, hΨ_x⟩

/-- **`C²` regularity of a vertical parametric integral on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, lines 503, 551, and 586).
Symmetric counterpart of `rect_c2_integral_snd`: if `g` is `C¹` on `[a, b] × [c, d]` (`a < b`,
`c < d`) and `(t, x) ↦ ∫ s in a..t, g_x (s, x)` is `C¹` on `[a, b] × [c, d]`, then
`(t, x) ↦ ∫ s in a..t, g (s, x)` is `C²` on `[a, b] × [c, d]`. -/
theorem rect_c2_integral_fst {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d))
    (hgx : ContDiffOn ℝ 1
      (fun z : ℝ × ℝ =>
        ∫ s in a..z.1, fderivWithin ℝ g (Icc a b ×ˢ Icc c d) (s, z.2) (0, 1))
      (Icc a b ×ˢ Icc c d)) :
    ContDiffOn ℝ 2 (fun z : ℝ × ℝ => ∫ s in a..z.1, g (s, z.2)) (Icc a b ×ˢ Icc c d) := by
  obtain ⟨hΨ, hparts⟩ := rect_c1_integral_fst hab hcd hg
  refine rect_contDiffOn_two_of_partials_aux hab hcd hΨ ?_ ?_
  · exact hg.congr fun z hz => (hparts z hz).2.2.1
  · exact hgx.congr fun z hz => (hparts z hz).2.2.2

/-! ### 5. Constancy on a closed rectangle from zero interior partials -/

/-- **Constancy on a closed rectangle from vanishing interior partial derivatives**
(`almadehRankingMeanFieldPlanning2026`, Theorem 1.2, `uniq. assoc. prob.`, lines 650–659). If `f`
is `C¹` on `[a, b] × [c, d]` (`a < b`, `c < d`) and both partial derivatives vanish on the open
rectangle `(a, b) × (c, d)`, then `f` is constant on the entire closed rectangle
`[a, b] × [c, d]`. By continuity of the partial derivatives (`rect_continuousOn_partials`) and
density of `(a, b) × (c, d)` in `[a, b] × [c, d]` (requiring `a < b` and `c < d`), `fderivWithin`
vanishes on `[a, b] × [c, d]`, where `Convex.is_const_of_fderivWithin_eq_zero` applies. -/
theorem rect_is_const_of_partials_eq_zero {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d))
    (hft : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (1, 0) = 0)
    (hfx : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (0, 1) = 0)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ Icc a b ×ˢ Icc c d) (hz₂ : z₂ ∈ Icc a b ×ˢ Icc c d) :
    f z₁ = f z₂ := by
  let R := Icc a b ×ˢ Icc c d
  obtain ⟨hct, hcx⟩ := rect_continuousOn_partials hab hcd hf
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ R := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hcl : R ⊆ closure (Ioo a b ×ˢ Ioo c d) := (closure_open_rect hab hcd).symm.subset
  have hft_R : EqOn (fun z => fderivWithin ℝ f R z (1, 0)) (fun _ => 0) R :=
    Set.EqOn.of_subset_closure hft hct continuousOn_const hsub hcl
  have hfx_R : EqOn (fun z => fderivWithin ℝ f R z (0, 1)) (fun _ => 0) R :=
    Set.EqOn.of_subset_closure hfx hcx continuousOn_const hsub hcl
  have hfd_zero : ∀ z ∈ R, fderivWithin ℝ f R z = 0 := by
    intro z hz
    have hft0 : fderivWithin ℝ f R z (1, 0) = 0 := hft_R hz
    have hfx0 : fderivWithin ℝ f R z (0, 1) = 0 := hfx_R hz
    rw [clm_eq_fst_snd (fderivWithin ℝ f R z), hft0, hfx0]
    simp
  exact ((convex_Icc a b).prod (convex_Icc c d)).is_const_of_fderivWithin_eq_zero
    (hf.differentiableOn one_ne_zero) hfd_zero hz₁ hz₂

/-! ### 6. Converse `C²` criterion on a closed rectangle -/

/-- **Converse `C²` criterion on a closed rectangle** (`almadehRankingMeanFieldPlanning2026`,
Lemma 2.4, `Linking Lemma`, lines 551 and 580–586). A function `f` that is `C¹` on
`[a, b] × [c, d]` (`a < b`, `c < d`) and whose two within-rectangle partial derivatives along
`(1, 0)` and `(0, 1)` are both `C¹` on `[a, b] × [c, d]` is `C²` on `[a, b] × [c, d]`. -/
theorem rect_contDiffOn_two_of_partials {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d))
    (hft : ContDiffOn ℝ 1 (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (1, 0))
      (Icc a b ×ˢ Icc c d))
    (hfx : ContDiffOn ℝ 1 (fun z => fderivWithin ℝ f (Icc a b ×ˢ Icc c d) z (0, 1))
      (Icc a b ×ˢ Icc c d)) :
    ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d) :=
  rect_contDiffOn_two_of_partials_aux hab hcd hf hft hfx

end AnalysisBase.Domains

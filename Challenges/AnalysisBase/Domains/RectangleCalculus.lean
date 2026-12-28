/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: classical calculus on a closed rectangle

Targets from `AnalysisBase.Domains.RectangleCalculus`: partial derivatives within a
non-degenerate closed rectangle `[a, b] × [c, d]`, slice derivatives, the fundamental theorem
of calculus on slices, parametric integrals and the vanishing-gradient criterion, used in
Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*
(`almadehRankingMeanFieldPlanning2026`). Each statement is the proved one, with `sorry` for its
proof.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace AnalysisBase.Domains

/-- **Unique differentiability on a closed rectangle** (`almadehRankingMeanFieldPlanning2026`,
Lemma 2.4, `Linking Lemma`, lines 494–627). For `a < b` and `c < d`, the closed rectangle
`[a, b] × [c, d]` has `UniqueDiffOn`, ensuring that within-rectangle Fréchet and directional
derivatives are uniquely determined at all interior, edge, and corner points. Thin restatement of
`(uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)` generalizing `[0, T] × [0, 1]`. -/
theorem rect_uniqueDiffOn {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    UniqueDiffOn ℝ (Icc a b ×ˢ Icc c d) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
    ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d) := by
  sorry

end AnalysisBase.Domains

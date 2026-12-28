/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: integration by parts on a closed rectangle

Targets from `AnalysisBase.Domains.RectangleParts`: integration by parts on a non-degenerate
closed rectangle `[a, b] × [c, d]`, used in the uniqueness proof of Theorem 1.2 of Almadeh,
Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*
(`almadehRankingMeanFieldPlanning2026`). Each statement is the proved one, with `sorry` for its
proof.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace AnalysisBase.Domains

/-- **Frontier of a closed rectangle** (`almadehRankingMeanFieldPlanning2026`, Theorem 1.2,
`uniq. assoc. prob.`, lines 631–659). The topological frontier `frontier (Icc a b ×ˢ Icc c d)` of
the closed rectangle `[a, b] × [c, d]` equals the set difference
`(Icc a b ×ˢ Icc c d) \ (Ioo a b ×ˢ Ioo c d)`. -/
theorem rect_frontier_eq (a b c d : ℝ) :
    frontier (Icc a b ×ˢ Icc c d) = (Icc a b ×ˢ Icc c d) \ (Ioo a b ×ˢ Ioo c d) := by
  sorry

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
  sorry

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
  sorry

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
          ∫ x in c..d, (f (b, x) * g (b, x) - f (a, x) * g (a, x)) := by
  sorry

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
          ∫ t in a..b, (f (t, d) * g (t, d) - f (t, c) * g (t, c)) := by
  sorry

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
  sorry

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
  sorry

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
            f z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (1, 0)) := by
  sorry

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
            f z * fderivWithin ℝ g (Icc a b ×ˢ Icc c d) z (0, 1)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end AnalysisBase.Domains

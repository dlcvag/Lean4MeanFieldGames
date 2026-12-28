/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: potentials of closed vector fields on a closed rectangle

Targets from `AnalysisBase.Domains.RectanglePotential`: the explicit potential of a `C¹`
vector field `(Q, P)` with `P_t = Q_x` on a non-degenerate closed rectangle, its `C²`
regularity, uniqueness up to constants and the Poincaré lemma, used in the Linking Lemma of
Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*
(`almadehRankingMeanFieldPlanning2026`). Each statement is the proved one, with `sorry` for its
proof.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace AnalysisBase.Domains

/-- **Explicit potential of a compatible `C¹` field on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, `potential function`,
lines 574–585). Let `a < b` and `c < d`, and let `P, Q : ℝ × ℝ → ℝ` be `C¹` on the closed
rectangle `R = [a, b] × [c, d]` with `P_t = Q_x` on the open rectangle `(a, b) × (c, d)`. Then
`φ (t, x) = (∫ y in c..x, P (t, y)) + ∫ s in a..t, Q (s, c)` is `C¹` on `R`, satisfies
`φ (a, c) = 0`, has interval-integrable integrands at every `(t, x) ∈ R`, and satisfies
`φ_x = P` and `φ_t = Q` on all of `R`.

Where the paper invokes the Poincaré lemma on the simply connected rectangle `Ω = (0, T) × (0, 1)`
for the divergence-free field `(m, -m D_p H(x, u_x))`, here `P = m` and `Q = m D_p H(x, u_x)` so
that `div (P, -Q) = P_t - Q_x = 0` is equivalent to `P_t = Q_x`, and the explicit integral formula
produces the potential on an arbitrary non-degenerate closed rectangle `[a, b] × [c, d]` with
boundary regularity included. -/
theorem rect_potential_c1_and_partials {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (Icc a b ×ˢ Icc c d))
    (hQ : ContDiffOn ℝ 1 Q (Icc a b ×ˢ Icc c d))
    (hcompat : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ P (Icc a b ×ˢ Icc c d) z (1, 0) =
        fderivWithin ℝ Q (Icc a b ×ˢ Icc c d) z (0, 1)) :
    ContDiffOn ℝ 1
        (fun z : ℝ × ℝ => (∫ y in c..z.2, P (z.1, y)) + ∫ s in a..z.1, Q (s, c))
        (Icc a b ×ˢ Icc c d) ∧
      ((∫ y in c..c, P (a, y)) + ∫ s in a..a, Q (s, c)) = 0 ∧
      (∀ z ∈ Icc a b ×ˢ Icc c d,
        IntervalIntegrable (fun y => P (z.1, y)) volume c z.2 ∧
        IntervalIntegrable (fun s => Q (s, c)) volume a z.1 ∧
        fderivWithin ℝ
          (fun w : ℝ × ℝ => (∫ y in c..w.2, P (w.1, y)) + ∫ s in a..w.1, Q (s, c))
          (Icc a b ×ˢ Icc c d) z (0, 1) = P z ∧
        fderivWithin ℝ
          (fun w : ℝ × ℝ => (∫ y in c..w.2, P (w.1, y)) + ∫ s in a..w.1, Q (s, c))
          (Icc a b ×ˢ Icc c d) z (1, 0) = Q z) := by
  sorry

/-- **`C²` regularity of the explicit rectangle potential**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, `potential function`,
lines 578–586). Under the hypotheses of `rect_potential_c1_and_partials`, the explicit potential
`φ (t, x) = (∫ y in c..x, P (t, y)) + ∫ s in a..t, Q (s, c)` is `C²` on the closed rectangle
`[a, b] × [c, d]`, since `φ` is `C¹` and its two within-rectangle partial derivatives `Q` and `P`
are `C¹` on `[a, b] × [c, d]` (`rect_contDiffOn_two_of_partials`). -/
theorem rect_potential_contDiffOn_two {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (Icc a b ×ˢ Icc c d))
    (hQ : ContDiffOn ℝ 1 Q (Icc a b ×ˢ Icc c d))
    (hcompat : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ P (Icc a b ×ˢ Icc c d) z (1, 0) =
        fderivWithin ℝ Q (Icc a b ×ˢ Icc c d) z (0, 1)) :
    ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => (∫ y in c..z.2, P (z.1, y)) + ∫ s in a..z.1, Q (s, c))
      (Icc a b ×ˢ Icc c d) := by
  sorry

/-- **Uniqueness up to a constant of a potential on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, `potential function`,
lines 578–585). If `φ₁` and `φ₂` are `C¹` on the closed rectangle `R = [a, b] × [c, d]`
(`a < b`, `c < d`) and have the same within-rectangle partial derivatives on the open rectangle
`(a, b) × (c, d)`, then `φ₁` and `φ₂` differ by a constant on all of `R`, specifically
`φ₁ z - φ₂ z = φ₁ (a, c) - φ₂ (a, c)` for every `z ∈ R`. Proved directly from
`rect_is_const_of_partials_eq_zero` applied to `φ₁ - φ₂`. -/
theorem rect_potential_unique_up_to_const {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {φ₁ φ₂ : ℝ × ℝ → ℝ}
    (hφ₁ : ContDiffOn ℝ 1 φ₁ (Icc a b ×ˢ Icc c d))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Icc a b ×ˢ Icc c d))
    (ht : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ φ₁ (Icc a b ×ˢ Icc c d) z (1, 0) =
        fderivWithin ℝ φ₂ (Icc a b ×ˢ Icc c d) z (1, 0))
    (hx : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ φ₁ (Icc a b ×ˢ Icc c d) z (0, 1) =
        fderivWithin ℝ φ₂ (Icc a b ×ˢ Icc c d) z (0, 1)) :
    (∃ C : ℝ, ∀ z ∈ Icc a b ×ˢ Icc c d, φ₁ z = φ₂ z + C) ∧
      (∀ z ∈ Icc a b ×ˢ Icc c d, φ₁ z - φ₂ z = φ₁ (a, c) - φ₂ (a, c)) := by
  sorry

/-- **Poincaré lemma on a closed rectangle** (`almadehRankingMeanFieldPlanning2026`, Lemma 2.4,
`Linking Lemma`, `potential function`, lines 574–586). Let `a < b` and `c < d`, and let
`P, Q : ℝ × ℝ → ℝ` be `C¹` on the closed rectangle `R = [a, b] × [c, d]` satisfying `P_t = Q_x` on
the open rectangle `(a, b) × (c, d)`. Then there exists a `C²` function `φ : ℝ × ℝ → ℝ` on `R`
such that `φ (a, c) = 0`, `φ_x = P` and `φ_t = Q` on all of `R`, and `φ` is unique on `R` among
all `C¹` functions on `R` vanishing at `(a, c)` with `(ψ_x, ψ_t) = (P, Q)` on `(a, b) × (c, d)`.

This combines `rect_potential_c1_and_partials`, `rect_potential_contDiffOn_two`, and
`rect_potential_unique_up_to_const` into the exact existence-and-uniqueness form invoked at lines
578–586 of the paper. -/
theorem rect_poincare_lemma {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (Icc a b ×ˢ Icc c d))
    (hQ : ContDiffOn ℝ 1 Q (Icc a b ×ˢ Icc c d))
    (hcompat : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ P (Icc a b ×ˢ Icc c d) z (1, 0) =
        fderivWithin ℝ Q (Icc a b ×ˢ Icc c d) z (0, 1)) :
    ∃ φ : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 φ (Icc a b ×ˢ Icc c d) ∧
      φ (a, c) = 0 ∧
      (∀ z ∈ Icc a b ×ˢ Icc c d,
        fderivWithin ℝ φ (Icc a b ×ˢ Icc c d) z (0, 1) = P z ∧
        fderivWithin ℝ φ (Icc a b ×ˢ Icc c d) z (1, 0) = Q z) ∧
      (∀ ψ : ℝ × ℝ → ℝ,
        ContDiffOn ℝ 1 ψ (Icc a b ×ˢ Icc c d) →
        ψ (a, c) = 0 →
        (∀ z ∈ Ioo a b ×ˢ Ioo c d,
          fderivWithin ℝ ψ (Icc a b ×ˢ Icc c d) z (0, 1) = P z ∧
          fderivWithin ℝ ψ (Icc a b ×ˢ Icc c d) z (1, 0) = Q z) →
        ∀ z ∈ Icc a b ×ˢ Icc c d, ψ z = φ z) := by
  sorry

end AnalysisBase.Domains

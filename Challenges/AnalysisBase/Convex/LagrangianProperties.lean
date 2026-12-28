/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Spec.Convex.Lagrangian

/-!
# Challenge: concavity, convexity and saddle points of the Lagrangian

Targets for `AnalysisBase.Convex.Lagrangian` that use `lagrangian`: concavity and upper
semicontinuity of `p* ↦ L(u, p*)`, convexity of `u ↦ L(u, p*)`, and the saddle-point
characterizations of primal and dual optimality (Ekeland and Témam 1999, Chapter III,
Section 3, Lemma 3.1 and Propositions 3.1 and 3.2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology

namespace AnalysisBase.Convex

/-- **Concavity and Upper Semicontinuity of the Lagrangian in the Dual Variable**
(`Lagrangian-Concave-And-Upper-Semicontinuous`, Ekeland and Témam 1999, Chapter III, Section 3,
Lemma 3.1, first part, p. 55): for any perturbation function `Φ : V × Y → EReal` and any `u : V`,
the map `p* ↦ L(u, p*)` is concave (meaning `-L(u, ·)` has convex real epigraph, Footnote 1, p. 55)
and upper semicontinuous in both the dual norm topology on `StrongDual ℝ Y` and the weak-star
topology on `WeakDual ℝ Y`. -/
theorem lagrangian_concave_and_upperSemicontinuous {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (u : V) :
    Convex ℝ {q : StrongDual ℝ Y × ℝ | -lagrangian Φ u q.1 ≤ (q.2 : EReal)} ∧
      UpperSemicontinuous (lagrangian Φ u) ∧
      UpperSemicontinuous (fun w : WeakDual ℝ Y => lagrangian Φ u w.toStrongDual) := by
  sorry

/-- **Convexity of the Lagrangian in the Primal Variable** (`Lagrangian-Convex-First`,
Ekeland and Témam 1999, Chapter III, Section 3, Lemma 3.1, second part, p. 55): if
`Φ : V × Y → EReal` is convex (in the extended-real sense that its epigraph in `(V × Y) × ℝ` is
convex), then for every `p* : StrongDual ℝ Y`, the map `u ↦ L(u, p*)` has convex real epigraph in
`V × ℝ`. -/
theorem lagrangian_convex_fst {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal)
    (hΦc : Convex ℝ {z : (V × Y) × ℝ | Φ z.1 ≤ (z.2 : EReal)})
    (pstar : StrongDual ℝ Y) :
    Convex ℝ {q : V × ℝ | lagrangian Φ q.1 pstar ≤ (q.2 : EReal)} := by
  sorry

/-- **Saddle-Point Characterization of Primal-Dual Optimality**
(`Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal`, Ekeland and Témam 1999, Chapter III, Section 3,
Proposition 3.1, p. 57): for `Φ ∈ Γ₀(V × Y)`, a pair `(ubar, pstarbar) ∈ V × StrongDual ℝ Y` is a
global saddle point of `lagrangian Φ` on `V × StrongDual ℝ Y` if and only if `ubar` solves the
primal problem `𝒫`, `pstarbar` solves the dual problem `𝒫*`, and `inf 𝒫 = sup 𝒫*`. -/
theorem isSaddlePointOn_lagrangian_iff {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (hΦl : LowerSemicontinuous Φ)
    (ubar : V) (pstarbar : StrongDual ℝ Y) :
    IsSaddlePointOn Set.univ Set.univ (lagrangian Φ) ubar pstarbar ↔
      Φ (ubar, 0) = (⨅ u : V, Φ (u, 0)) ∧
        -conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) =
          (⨆ pstar : StrongDual ℝ Y, -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar)) ∧
        (⨅ u : V, Φ (u, 0)) =
          (⨆ pstar : StrongDual ℝ Y, -conjugate Φ ((0 : StrongDual ℝ V).coprod pstar)) := by
  sorry

/-- **Primal Optimality via Saddle Points under Stability**
(`Lagrangian-Primal-Optimal-Iff-Saddle-Point`, Ekeland and Témam 1999, Chapter III, Section 3,
Proposition 3.2, pp. 57–58): if `Φ ∈ Γ₀(V × Y)` and the primal problem `𝒫` is stable
(`∂h(0)` is nonempty for `h(p) = ⨅ u, Φ(u, p)`), then `ubar ∈ V` solves `𝒫` if and only if there
exists `pstarbar ∈ StrongDual ℝ Y` such that `(ubar, pstarbar)` is a global saddle point of
`lagrangian Φ`. -/
theorem primal_optimal_iff_exists_saddlePoint_of_stable {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (hΦl : LowerSemicontinuous Φ)
    (h_stable : (subdifferential (fun p : Y => ⨅ u : V, Φ (u, p)) 0).Nonempty)
    (ubar : V) :
    Φ (ubar, 0) = (⨅ u : V, Φ (u, 0)) ↔
      ∃ pstarbar : StrongDual ℝ Y,
        IsSaddlePointOn Set.univ Set.univ (lagrangian Φ) ubar pstarbar := by
  sorry

end AnalysisBase.Convex

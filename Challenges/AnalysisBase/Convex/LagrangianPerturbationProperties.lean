/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Spec.Convex.Lagrangian

/-!
# Challenge: the perturbation function of a Lagrangian

Targets for `AnalysisBase.Convex.PerturbationLagrangian` that use `lagrangianPerturbation`:
convexity and lower semicontinuity of the perturbation function, equality of the perturbation and
Lagrangian dual problems, and continuity at `0` exactly when some superlevel set is bounded
(Ekeland and Témam 1999, Chapter VI, Section 4, Lemmas 4.1 to 4.3 and Proposition 4.1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology

namespace AnalysisBase.Convex

/-- **Lemma VI.4.1** (Ekeland and Témam 1999, Chapter VI, Section 4.1, printed p. 182): for every
`u : V`, the perturbation slice `p ↦ Φ(u, p)` is convex (in the book's sense that its real epigraph
in `Y × ℝ` is convex, Proposition I.2.1, p. 9, which remains free of junk values even when `B = ∅`
and `Φ(u, ·) = ⊥`) and lower semicontinuous on `Y`. -/
theorem lagrangianPerturbation_convex_lsc_right {V Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Set V) (B : Set (StrongDual ℝ Y)) (L : V → StrongDual ℝ Y → ℝ) (u : V) :
    Convex ℝ {q : Y × ℝ | lagrangianPerturbation A B L u q.1 ≤ (q.2 : EReal)} ∧
      LowerSemicontinuous (lagrangianPerturbation A B L u) := by
  sorry

/-- **Lemma VI.4.2** (Ekeland and Témam 1999, Chapter VI, Section 4.1, equations (4.3)–(4.5),
printed p. 182): if `A ⊆ V` is closed and convex and `u ↦ L(u, p*)` is convex and lower
semicontinuous on `A` for every `p* ∈ B` (correcting the book's typographical `E` in (4.4) to `B`,
as used in the book's proof), then `(u, p) ↦ Φ(u, p)` is convex (via its real epigraph in
`(V × Y) × ℝ`) and lower semicontinuous on `V × Y`. -/
theorem lagrangianPerturbation_convex_lsc {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} {B : Set (StrongDual ℝ Y)} (L : V → StrongDual ℝ Y → ℝ)
    (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hL_conv : ∀ pStar ∈ B, ConvexOn ℝ A (fun u => L u pStar))
    (hL_lsc : ∀ pStar ∈ B, LowerSemicontinuousOn (fun u => L u pStar) A) :
    Convex ℝ {q : (V × Y) × ℝ | lagrangianPerturbation A B L q.1.1 q.1.2 ≤ (q.2 : EReal)} ∧
      LowerSemicontinuous (fun x : V × Y => lagrangianPerturbation A B L x.1 x.2) := by
  sorry

/-- **Proposition VI.4.1** (Ekeland and Témam 1999, Chapter VI, Section 4.1, equations (4.6)–(4.12),
printed p. 183): let `A ⊆ V` be nonempty, let `B ⊆ StrongDual ℝ Y` be weak-star closed and convex,
and assume that for every `u ∈ A` the function `p* ↦ L(u, p*)` is concave and weak-star upper
semicontinuous on `B`. Then:
1. the perturbation primal problem `⨅ u, Φ(u, 0)` coincides with `⨅ u ∈ A, ⨆ p* ∈ B, L(u, p*)`
   (equations (4.6)–(4.7));
2. the Fenchel–Rockafellar dual objective `-Φ*(0, p*)` equals `⨅ u ∈ A, L(u, p*)` for `p* ∈ B`
   (equation (4.12)) and `⊥` (`-∞`) for `p* ∉ B`; and
3. the perturbation dual problem `⨆ p*, -Φ*(0, p*)` coincides with the Lagrangian dual problem
   `⨆ p* ∈ B, ⨅ u ∈ A, L(u, p*)` (equations (4.8)–(4.9)).

Here hypotheses (4.10) and (4.11) are stated for the weak-star topology `WeakDual ℝ Y` (`σ(Y*, Y)`),
matching Ekeland and Témam's locally convex duality pairing `(Y, Y*)` on p. 182 (on non-reflexive
spaces such as `c₀`, norm closedness on `StrongDual ℝ Y` does not suffice), and `A.Nonempty`
excludes the degenerate `A = ∅, B = ∅` case where `(4.8)` is `⊥` while `(4.9)` is `⊤`. -/
theorem lagrangianPerturbation_duality_eq {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} {B : Set (StrongDual ℝ Y)} (L : V → StrongDual ℝ Y → ℝ)
    (hA_ne : A.Nonempty)
    (hB_closed : IsClosed {p : WeakDual ℝ Y | p.toStrongDual ∈ B})
    (hB_conv : Convex ℝ B)
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun pStar => L u pStar))
    (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p : WeakDual ℝ Y => L u p.toStrongDual)
      {p : WeakDual ℝ Y | p.toStrongDual ∈ B}) :
    let Φ : V × Y → EReal := fun q => lagrangianPerturbation A B L q.1 q.2
    let dualObj : StrongDual ℝ Y → EReal :=
      fun pStar => -conjugate Φ (pStar.comp (ContinuousLinearMap.snd ℝ V Y))
    (⨅ u : V, lagrangianPerturbation A B L u 0) =
      (⨅ u ∈ A, ⨆ pStar ∈ B, (L u pStar : EReal)) ∧
    (∀ pStar ∈ B, dualObj pStar = ⨅ u ∈ A, (L u pStar : EReal)) ∧
    (∀ pStar ∉ B, dualObj pStar = ⊥) ∧
    (⨆ pStar : StrongDual ℝ Y, dualObj pStar) =
      (⨆ pStar ∈ B, ⨅ u ∈ A, (L u pStar : EReal)) := by
  sorry

/-- **Lemma VI.4.3** (Ekeland and Témam 1999, Chapter VI, Section 4.1, equations (4.13)–(4.14),
printed p. 183): under hypotheses (4.10) and (4.11) with `B` nonempty, there exists `u₀ : V` such
that `p ↦ Φ(u₀, p)` is finite and continuous at `0` if and only if there exists `u₀ ∈ A` such that
every superlevel set `{p* ∈ B | ρ ≤ L(u₀, p*)}` is norm-bounded in `StrongDual ℝ Y`.

Finiteness `Φ(u₀, 0) < ⊤` at `0` and nonemptiness `B.Nonempty` make explicit Ekeland and Témam's
proper-function continuity convention (without `< ⊤`, a perturbation function identically `⊤` near
`0` is continuous in `EReal`'s order topology even when superlevel sets are unbounded, as for
`B = [0, ∞)` and `L(u, p*) = p*`; without `B.Nonempty`, `Φ(u₀, ·) = ⊥` while superlevel sets in
`B = ∅` are empty). -/
theorem lagrangianPerturbation_continuousAt_zero_iff {V Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} {B : Set (StrongDual ℝ Y)} (L : V → StrongDual ℝ Y → ℝ)
    (hB_ne : B.Nonempty)
    (hB_closed : IsClosed {p : WeakDual ℝ Y | p.toStrongDual ∈ B})
    (hB_conv : Convex ℝ B)
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun pStar => L u pStar))
    (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p : WeakDual ℝ Y => L u p.toStrongDual)
      {p : WeakDual ℝ Y | p.toStrongDual ∈ B}) :
    (∃ u₀ : V, lagrangianPerturbation A B L u₀ 0 < ⊤ ∧
      ContinuousAt (lagrangianPerturbation A B L u₀) 0) ↔
      ∃ u₀ ∈ A, ∀ ρ : ℝ, Bornology.IsBounded {pStar ∈ B | ρ ≤ L u₀ pStar} := by
  sorry

end AnalysisBase.Convex

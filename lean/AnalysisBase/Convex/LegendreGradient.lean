/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.EnvelopeTheorems
import AnalysisBase.Convex.Conjugate

/-!
# Legendre–Hamiltonian Identity at the Gradient

This module proves the identity `L(-∇H(p)) = ⟪∇H(p), p⟫ - H(p)` for a real-valued convex
Hamiltonian `H : E → ℝ` differentiable at `p` on a real Hilbert space `E`, using the Legendre sign
convention `L(v) = ⨆ q, (-⟪q, v⟫ - H(q))` from `AnalysisBase.Convex.legendre`.

Unlike `legendre_neg_gradient` in `AnalysisBase.Convex.EnvelopeTheorems`, no growth or coercivity
condition is required and differentiability is assumed only at `p`.

## Main results

* `AnalysisBase.Convex.isGreatest_neg_inner_sub_at_neg_gradient`: attainment and real supremum
  form of the identity for `H : E → ℝ`.
* `AnalysisBase.Convex.legendre_neg_gradient_of_convexOn`: parametrized form for `legendre H x`,
  strengthening `legendre_neg_gradient`.
* `AnalysisBase.Convex.toDual_gradient_mem_subdifferential_and_conjugate_eq`: Riesz dual
  subdifferential membership and `EReal` conjugate value at `gradient H p` via Fenchel equality.
* `AnalysisBase.Convex.isGreatest_neg_inner_sub_iff_eq_neg_gradient`: characterization of `p`
  maximizing `q ↦ -⟪q, v⟫ - H(q)` by `v = -∇H(p)`.
* `AnalysisBase.Convex.coe_iSup_neg_inner_sub_eq_conjugate`: bridge between the real supremum
  `⨆ q, (-⟪q, v⟫ - H(q))` and `conjugate (fun q => (H q : EReal))` at `toDual (-v)`.

## Sources

Standard identity used in Assumption A3 of `gomesTimeDependentMeanFieldGames2015` (displays `hatele`
and `ele`) and `gomesTimedependentMeanfieldGames2016a`; convex-analytic ingredients from `Ekeland`,
Chapter I, Section 5.
-/

set_option autoImplicit false

namespace AnalysisBase.Convex

/-- If `H : E → ℝ` is convex on `E` and differentiable at `p`, then `q ↦ -⟪q, -∇H(p)⟫ - H(q)`
attains its maximum at `q = p`, with value `⟪∇H(p), p⟫ - H(p)`.

No growth condition on `H` is needed, and differentiability is required only at `p`; global
convexity is needed so the tangent plane at `p` is a global minorant. -/
theorem isGreatest_neg_inner_sub_at_neg_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E → ℝ} (hconv : ConvexOn ℝ Set.univ H)
    {p : E} (hd : DifferentiableAt ℝ H p) :
    IsGreatest (Set.range fun q : E => -inner ℝ q (-gradient H p) - H q)
        (inner ℝ (gradient H p) p - H p) ∧
      (⨆ q : E, (-inner ℝ q (-gradient H p) - H q)) = inner ℝ (gradient H p) p - H p := by
  have hgreat :
      IsGreatest (Set.range fun q : E => -inner ℝ q (-gradient H p) - H q)
        (inner ℝ (gradient H p) p - H p) := by
    refine ⟨⟨p, ?_⟩, ?_⟩
    · dsimp only
      rw [inner_neg_right, neg_neg, real_inner_comm]
    · rintro _ ⟨q, rfl⟩
      dsimp only
      have htan := tangent_inequality hconv hd q
      rw [inner_sub_right] at htan
      rw [inner_neg_right, neg_neg]
      linarith [real_inner_comm q (gradient H p)]
  exact ⟨hgreat, hgreat.csSup_eq⟩

/-- Parametrized form of the Legendre–Hamiltonian identity for `legendre H x` at fixed `x`,
assuming `H x` is convex on `E` and differentiable at `p`. Strengthens `legendre_neg_gradient` by
removing the superlinear growth condition and global differentiability, with hypotheses only at `x`.

Regarding the sign convention: whenever the supremum defining `legendre H x v` is bounded above, it
equals the Fenchel conjugate `conjugate (fun q => (H x q : EReal))` evaluated at
`InnerProductSpace.toDual ℝ E (-v)` (see `coe_iSup_neg_inner_sub_eq_conjugate`, and
`toDual_gradient_mem_subdifferential_and_conjugate_eq` at `v = -∇ₚH x p`). -/
theorem legendre_neg_gradient_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E → E → ℝ} {x p : E}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hd : DifferentiableAt ℝ (H x) p) :
    IsGreatest (Set.range fun q : E => -inner ℝ q (-gradient (H x) p) - H x q)
        (inner ℝ (gradient (H x) p) p - H x p) ∧
      legendre H x (-gradient (H x) p) = inner ℝ (gradient (H x) p) p - H x p := by
  simpa only [legendre] using isGreatest_neg_inner_sub_at_neg_gradient hconv hd

/-- If `H : E → ℝ` is convex on `E` and differentiable at `p`, then the Riesz dual of
`gradient H p` lies in `subdifferential (fun q => (H q : EReal)) p`, and by Fenchel's equality the
`EReal` conjugate at that dual element equals `((⟪gradient H p, p⟫ - H p : ℝ) : EReal)`. -/
theorem toDual_gradient_mem_subdifferential_and_conjugate_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E → ℝ} (hconv : ConvexOn ℝ Set.univ H)
    {p : E} (hd : DifferentiableAt ℝ H p) :
    InnerProductSpace.toDual ℝ E (gradient H p) ∈
        subdifferential (fun q => (H q : EReal)) p ∧
      conjugate (fun q => (H q : EReal)) (InnerProductSpace.toDual ℝ E (gradient H p)) =
        ((inner ℝ (gradient H p) p - H p : ℝ) : EReal) := by
  let f : E → EReal := fun q => (H q : EReal)
  let φ : StrongDual ℝ E := InnerProductSpace.toDual ℝ E (gradient H p)
  have hproper : IsProper f := ⟨fun q => EReal.coe_ne_bot (H q), ⟨p, EReal.coe_ne_top (H p)⟩⟩
  have hmem : φ ∈ subdifferential f p := by
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y => ?_⟩
    change (H p : EReal) + (InnerProductSpace.toDual ℝ E (gradient H p) (y - p) : EReal) ≤
      (H y : EReal)
    rw [InnerProductSpace.toDual_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact tangent_inequality hconv hd y
  refine ⟨hmem, ?_⟩
  have hfeq : f p + conjugate f φ = (φ p : EReal) :=
    (fenchel_equality f hproper p φ).mp hmem
  have hne_bot : conjugate f φ ≠ ⊥ := conjugate_ne_bot f hproper φ
  have hne_top : conjugate f φ ≠ ⊤ := by
    intro htop
    rw [htop] at hfeq
    have hadd : (H p : EReal) + ⊤ = ⊤ := EReal.coe_add_top (H p)
    rw [hadd] at hfeq
    exact EReal.top_ne_coe _ hfeq
  have hcoe : ((H p + (conjugate f φ).toReal : ℝ) : EReal) =
      ((φ p : ℝ) : EReal) := by
    rwa [EReal.coe_add, EReal.coe_toReal hne_top hne_bot]
  have hreal : H p + (conjugate f φ).toReal = inner ℝ (gradient H p) p := by
    have := EReal.coe_eq_coe_iff.mp hcoe
    rwa [show φ p = inner ℝ (gradient H p) p from InnerProductSpace.toDual_apply_apply] at this
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_eq_coe_iff]
  linarith

/-- For `H : E → ℝ` convex on `E` and differentiable at `p`, the global supremum of
`q ↦ -⟪q, v⟫ - H(q)` is attained at `p` if and only if `v = -∇H(p)`. -/
theorem isGreatest_neg_inner_sub_iff_eq_neg_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E → ℝ} (hconv : ConvexOn ℝ Set.univ H)
    {p v : E} (hd : DifferentiableAt ℝ H p) :
    IsGreatest (Set.range fun q : E => -inner ℝ q v - H q) (-inner ℝ p v - H p) ↔
      v = -gradient H p := by
  constructor
  · intro h
    have hmin : IsLocalMin (fun q : E => H q + inner ℝ v q + 0) p := by
      refine Filter.Eventually.of_forall fun q => ?_
      dsimp only
      have hle : -inner ℝ q v - H q ≤ -inner ℝ p v - H p := h.2 ⟨q, rfl⟩
      linarith [real_inner_comm v p, real_inner_comm v q]
    have hgrad := gradient_eq_neg_of_isLocalMin hd hmin
    rw [hgrad, neg_neg]
  · rintro rfl
    have hg := (isGreatest_neg_inner_sub_at_neg_gradient hconv hd).1
    simpa only [inner_neg_right, neg_neg, real_inner_comm p (gradient H p)] using hg

/-- Sign-convention bridge between the real supremum `⨆ q, (-⟪q, v⟫ - H(q))` and the `EReal`
conjugate `conjugate (fun q => (H q : EReal))` at `InnerProductSpace.toDual ℝ E (-v)` whenever the
real family is bounded above (no convexity required). -/
theorem coe_iSup_neg_inner_sub_eq_conjugate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E → ℝ} {v : E}
    (hb : BddAbove (Set.range fun q : E => -inner ℝ q v - H q)) :
    (((⨆ q : E, (-inner ℝ q v - H q) : ℝ)) : EReal) =
      conjugate (fun q => (H q : EReal)) (InnerProductSpace.toDual ℝ E (-v)) := by
  have hterm : ∀ q : E,
      ((InnerProductSpace.toDual ℝ E (-v) q : ℝ) : EReal) - (H q : EReal) =
        (((-inner ℝ q v - H q : ℝ)) : EReal) := by
    intro q
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_left, real_inner_comm v q, ← EReal.coe_sub]
  apply le_antisymm
  · cases hc : conjugate (fun q => (H q : EReal)) (InnerProductSpace.toDual ℝ E (-v)) with
    | bot =>
      exfalso
      have h0 : ((InnerProductSpace.toDual ℝ E (-v) (0 : E) : ℝ) : EReal) - (H 0 : EReal) ≤
          conjugate (fun q => (H q : EReal)) (InnerProductSpace.toDual ℝ E (-v)) :=
        le_iSup (fun q : E => ((InnerProductSpace.toDual ℝ E (-v) q : ℝ) : EReal) - (H q : EReal))
          0
      rw [hterm 0, hc] at h0
      exact (EReal.bot_lt_coe (-inner ℝ (0 : E) v - H 0)).not_ge h0
    | top =>
      exact le_top
    | coe c =>
      rw [EReal.coe_le_coe_iff]
      refine ciSup_le fun q => ?_
      rw [← EReal.coe_le_coe_iff, ← hterm q, ← hc]
      exact le_iSup
        (fun q' : E => ((InnerProductSpace.toDual ℝ E (-v) q' : ℝ) : EReal) - (H q' : EReal)) q
  · unfold conjugate
    refine iSup_le fun q => ?_
    rw [hterm q, EReal.coe_le_coe_iff]
    exact le_ciSup hb q

end AnalysisBase.Convex

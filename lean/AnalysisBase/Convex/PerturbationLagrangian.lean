/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Interfaces
import AnalysisBase.Convex.Subgradients
import AnalysisBase.Spec.Convex.Lagrangian
import AnalysisBase.Convex.LagrangianPerturbationWeakStar
import AnalysisBase.Convex.DualConeBounds

/-!
# Perturbations and Lagrangians: Comparison of Duality Methods

This module formalizes Chapter VI, Section 4 (*Comparison of the methods of duality*, printed
pp. 181–185) of Ekeland and Témam, *Convex Analysis and Variational Problems* (1999), establishing
the equivalence between perturbation-based Fenchel–Rockafellar duality and Lagrangian minimax
duality, together with the minimax proof of strong duality for cone-constrained convex optimization
under Slater's interior qualification condition.

## Main definitions

* `AnalysisBase.Convex.lagrangianPerturbation`: the perturbation function `Φ : V → Y → EReal`
  associated with a real-valued Lagrangian `L` on `A × B` (`A ⊆ V`, `B ⊆ StrongDual ℝ Y`), equal to
  `⨆ pStar ∈ B, ((pStar p + L u pStar : ℝ) : EReal)` for `u ∈ A` and `⊤` for `u ∉ A`
  (equations (4.1)–(4.2), p. 182).

## Main results

* `AnalysisBase.Convex.lagrangianPerturbation_convex_lsc_right`: **Lemma VI.4.1** (p. 182),
  convexity (via real epigraph) and lower semicontinuity of `p ↦ Φ(u, p)` on `Y`.
* `AnalysisBase.Convex.lagrangianPerturbation_convex_lsc`: **Lemma VI.4.2** (p. 182), joint
  convexity and lower semicontinuity of `(u, p) ↦ Φ(u, p)` on `V × Y`.
* `AnalysisBase.Convex.lagrangianPerturbation_duality_eq`: **Proposition VI.4.1** (p. 183),
  identity of the primal and dual optimization problems defined from `Φ` and from `L` when `B` is
  weak-star closed and convex and `p* ↦ L(u, p*)` is concave and weak-star upper semicontinuous.
* `AnalysisBase.Convex.lagrangianPerturbation_continuousAt_zero_iff`: **Lemma VI.4.3** (p. 183),
  equivalence between finiteness and continuity of `p ↦ Φ(u₀, p)` at `0` and norm boundedness of
  all superlevel sets `{p* ∈ B | ρ ≤ L(u₀, p*)}`.
* `AnalysisBase.Convex.cone_constrained_lagrangian_strong_duality`: **Proposition VI.4.2** (p. 184),
  strong duality `inf_u sup_{p*} L(u, p*) = max_{p*} inf_u L(u, p*)` with dual attainment for
  cone-constrained convex optimization under Slater's condition.
* `AnalysisBase.Convex.slater_iff_polar_anticoercive`: **Lemma VI.4.4** (p. 184), equivalence of
  Slater's interior qualification `-B(u₀) ∈ interior C` with anti-coercivity
  `⟨p*, B(u₀)⟩ → -∞` as `‖p*‖ → ∞` on the polar cone `C*`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set

namespace AnalysisBase.Convex

open PerturbationLagrangian

/-! ### Lemma VI.4.1 and Lemma VI.4.2 -/

/-- **Lemma VI.4.1** (Ekeland and Témam 1999, Chapter VI, Section 4.1, printed p. 182): for every
`u : V`, the perturbation slice `p ↦ Φ(u, p)` is convex (in the book's sense that its real epigraph
in `Y × ℝ` is convex, Proposition I.2.1, p. 9, which remains free of junk values even when `B = ∅`
and `Φ(u, ·) = ⊥`) and lower semicontinuous on `Y`. -/
theorem lagrangianPerturbation_convex_lsc_right {V Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Set V) (B : Set (StrongDual ℝ Y)) (L : V → StrongDual ℝ Y → ℝ) (u : V) :
    Convex ℝ {q : Y × ℝ | lagrangianPerturbation A B L u q.1 ≤ (q.2 : EReal)} ∧
      LowerSemicontinuous (lagrangianPerturbation A B L u) := by
  by_cases hu : u ∈ A
  · constructor
    · rintro ⟨p₁, r₁⟩ h₁ ⟨p₂, r₂⟩ h₂ a b ha hb hab
      simp only [mem_ofPred_eq, lagrangianPerturbation_of_mem hu, Prod.smul_mk, Prod.mk_add_mk,
        smul_eq_mul, iSup₂_le_iff, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
      intro pStar hpStar
      have hp₁ := h₁ pStar hpStar
      have hp₂ := h₂ pStar hpStar
      simp only [map_add, map_smul, smul_eq_mul]
      have hcomb : a * L u pStar + b * L u pStar = L u pStar := by
        rw [← add_mul, hab, one_mul]
      nlinarith
    · have h_eq : lagrangianPerturbation A B L u =
          fun p => ⨆ pStar ∈ B, ((pStar p + L u pStar : ℝ) : EReal) := by
        ext p
        exact lagrangianPerturbation_of_mem hu p
      rw [h_eq]
      refine lowerSemicontinuous_biSup fun pStar _ => ?_
      exact (continuous_coe_real_ereal.comp
        (pStar.continuous.add continuous_const)).lowerSemicontinuous
  · have h_top : lagrangianPerturbation A B L u = fun _ => ⊤ := by
      ext p
      exact lagrangianPerturbation_of_notMem hu p
    rw [h_top]
    refine ⟨?_, continuous_const.lowerSemicontinuous⟩
    have h_empty : {q : Y × ℝ | (⊤ : EReal) ≤ (q.2 : EReal)} = ∅ := by
      ext ⟨p, r⟩
      simp
    rw [h_empty]
    exact convex_empty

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
  constructor
  · rintro ⟨⟨u₁, p₁⟩, r₁⟩ h₁ ⟨⟨u₂, p₂⟩, r₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have hu₁ : u₁ ∈ A := by
      by_contra hu₁_not
      rw [lagrangianPerturbation_of_notMem hu₁_not] at h₁
      exact not_le_of_gt (EReal.coe_lt_top r₁) h₁
    have hu₂ : u₂ ∈ A := by
      by_contra hu₂_not
      rw [lagrangianPerturbation_of_notMem hu₂_not] at h₂
      exact not_le_of_gt (EReal.coe_lt_top r₂) h₂
    have hu : a • u₁ + b • u₂ ∈ A := hA_conv hu₁ hu₂ ha hb hab
    rw [lagrangianPerturbation_of_mem hu₁] at h₁
    rw [lagrangianPerturbation_of_mem hu₂] at h₂
    rw [lagrangianPerturbation_of_mem hu, iSup₂_le_iff]
    intro pStar hpStar
    have hp₁ : pStar p₁ + L u₁ pStar ≤ r₁ :=
      EReal.coe_le_coe_iff.mp ((le_iSup₂ (f := fun q (_ : q ∈ B) =>
        ((q p₁ + L u₁ q : ℝ) : EReal)) pStar hpStar).trans h₁)
    have hp₂ : pStar p₂ + L u₂ pStar ≤ r₂ :=
      EReal.coe_le_coe_iff.mp ((le_iSup₂ (f := fun q (_ : q ∈ B) =>
        ((q p₂ + L u₂ q : ℝ) : EReal)) pStar hpStar).trans h₂)
    have hL_ineq := (hL_conv pStar hpStar).2 hu₁ hu₂ ha hb hab
    simp only [smul_eq_mul] at hL_ineq
    rw [EReal.coe_le_coe_iff]
    simp only [map_add, map_smul, smul_eq_mul]
    nlinarith
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro t
    change IsClosed {x : V × Y | lagrangianPerturbation A B L x.1 x.2 ≤ t}
    induction t using EReal.rec with
    | top =>
      have h_univ : {x : V × Y | lagrangianPerturbation A B L x.1 x.2 ≤ ⊤} = univ := by
        ext x; simp
      rw [h_univ]
      exact isClosed_univ
    | bot =>
      rcases B.eq_empty_or_nonempty with rfl | hB_ne
      · have h_bot :
            {x : V × Y | lagrangianPerturbation A ∅ L x.1 x.2 ≤ ⊥} = A ×ˢ (univ : Set Y) := by
          ext ⟨u, p⟩
          by_cases hu : u ∈ A
          · simp [lagrangianPerturbation_of_mem hu, hu]
          · simp [lagrangianPerturbation_of_notMem hu, hu]
        rw [h_bot]
        exact hA_closed.prod isClosed_univ
      · have h_empty :
            {x : V × Y | lagrangianPerturbation A B L x.1 x.2 ≤ ⊥} = ∅ := by
          ext ⟨u, p⟩
          simp [le_bot_iff, lagrangianPerturbation_ne_bot hB_ne L u p]
        rw [h_empty]
        exact isClosed_empty
    | coe r =>
      have h_inter :
          {x : V × Y | lagrangianPerturbation A B L x.1 x.2 ≤ (r : EReal)} =
            (A ×ˢ (univ : Set Y)) ∩
              ⋂ pStar ∈ B, {x : V × Y | x.1 ∈ A ∧ pStar x.2 + L x.1 pStar ≤ r} := by
        ext ⟨u, p⟩
        by_cases hu : u ∈ A
        · simp only [mem_ofPred_eq, lagrangianPerturbation_of_mem hu, iSup₂_le_iff,
            EReal.coe_le_coe_iff, mem_inter_iff, mem_prod, hu, mem_univ, and_self, true_and,
            mem_iInter]
        · simp [lagrangianPerturbation_of_notMem hu, hu]
      rw [h_inter]
      refine (hA_closed.prod isClosed_univ).inter (isClosed_biInter fun pStar hpStar => ?_)
      have hK_closed : IsClosed (A ×ˢ (univ : Set Y)) := hA_closed.prod isClosed_univ
      have hf_lsc :
          LowerSemicontinuousOn (fun x : V × Y => pStar x.2 + L x.1 pStar)
            (A ×ˢ (univ : Set Y)) :=
        ((pStar.continuous.comp continuous_snd).continuousOn.lowerSemicontinuousOn).add
          ((hL_lsc pStar hpStar).comp continuous_fst.continuousOn (fun x hx => hx.1))
      simpa [mem_prod] using isClosed_sublevel_of_lscOn_isClosed hK_closed hf_lsc r

/-! ### Weak-star epigraph separation and Proposition VI.4.1 -/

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
  intro Φ dualObj
  have h_primal :
      (⨅ u : V, lagrangianPerturbation A B L u 0) =
        ⨅ u ∈ A, ⨆ pStar ∈ B, (L u pStar : EReal) := by
    refine le_antisymm (le_iInf₂ fun u hu => ?_) (le_iInf fun u => ?_)
    · have hle := iInf_le (fun v : V => lagrangianPerturbation A B L v 0) u
      rw [lagrangianPerturbation_of_mem hu 0] at hle
      simpa using hle
    · by_cases hu : u ∈ A
      · rw [lagrangianPerturbation_of_mem hu 0]
        simpa using iInf₂_le (f := fun v (_ : v ∈ A) => ⨆ pStar ∈ B, (L v pStar : EReal)) u hu
      · rw [lagrangianPerturbation_of_notMem hu 0]
        exact le_top
  have h_conj_decomp : ∀ pStar : StrongDual ℝ Y,
      conjugate Φ (pStar.comp (ContinuousLinearMap.snd ℝ V Y)) =
        ⨆ u ∈ A, conjugate (lagrangianPerturbation A B L u) pStar := by
    intro pStar
    calc
      conjugate Φ (pStar.comp (ContinuousLinearMap.snd ℝ V Y)) =
          ⨆ u : V, ⨆ p : Y, ((pStar p : EReal) - lagrangianPerturbation A B L u p) := by
        unfold conjugate Φ
        rw [iSup_prod]
        rfl
      _ = ⨆ u : V, conjugate (lagrangianPerturbation A B L u) pStar := rfl
      _ = ⨆ u ∈ A, conjugate (lagrangianPerturbation A B L u) pStar := by
        refine le_antisymm (iSup_le fun u => ?_)
          (iSup₂_le fun u _ =>
            le_iSup (fun v : V => conjugate (lagrangianPerturbation A B L v) pStar) u)
        by_cases hu : u ∈ A
        · exact le_iSup₂_of_le u hu le_rfl
        · have h_bot : conjugate (lagrangianPerturbation A B L u) pStar = ⊥ := by
            simp [conjugate, lagrangianPerturbation_of_notMem hu]
          rw [h_bot]
          exact bot_le
  have h_in_B : ∀ pStar ∈ B, dualObj pStar = ⨅ u ∈ A, (L u pStar : EReal) := by
    intro pStar hpStar
    dsimp [dualObj]
    rw [h_conj_decomp pStar]
    have h_inner :
        (⨆ u ∈ A, conjugate (lagrangianPerturbation A B L u) pStar) =
          ⨆ u ∈ A, ((-L u pStar : ℝ) : EReal) := by
      refine iSup_congr fun u => iSup_congr fun hu => ?_
      have hslice := conjugate_lagrangianPerturbation_slice L hB_closed hB_conv hu
        (hL_conc u hu) (hL_usc u hu) pStar
      simpa [hpStar] using hslice
    rw [h_inner, ereal_neg_iSup]
    refine iInf_congr fun u => ?_
    rw [ereal_neg_iSup]
    refine iInf_congr fun _ => ?_
    simp
  have h_out_B : ∀ pStar ∉ B, dualObj pStar = ⊥ := by
    intro pStar hpStar
    obtain ⟨u₀, hu₀⟩ := hA_ne
    dsimp [dualObj]
    rw [h_conj_decomp pStar]
    have h_top : (⨆ u ∈ A, conjugate (lagrangianPerturbation A B L u) pStar) = ⊤ := by
      rw [← top_le_iff]
      have hslice := conjugate_lagrangianPerturbation_slice L hB_closed hB_conv hu₀
        (hL_conc u₀ hu₀) (hL_usc u₀ hu₀) pStar
      have hu₀_top : conjugate (lagrangianPerturbation A B L u₀) pStar = ⊤ := by
        simpa [hpStar] using hslice
      rw [← hu₀_top]
      exact le_iSup₂_of_le u₀ hu₀ le_rfl
    rw [h_top]
    rfl
  have h_dual :
      (⨆ pStar : StrongDual ℝ Y, dualObj pStar) =
        ⨆ pStar ∈ B, ⨅ u ∈ A, (L u pStar : EReal) := by
    refine le_antisymm (iSup_le fun pStar => ?_) (iSup₂_le fun pStar hpStar => ?_)
    · by_cases hpStar : pStar ∈ B
      · rw [h_in_B pStar hpStar]
        exact le_iSup₂_of_le pStar hpStar le_rfl
      · rw [h_out_B pStar hpStar]
        exact bot_le
    · rw [← h_in_B pStar hpStar]
      exact le_iSup dualObj pStar
  exact ⟨h_primal, h_in_B, h_out_B, h_dual⟩

/-! ### Lemma VI.4.3 -/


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
  constructor
  · rintro ⟨u₀, hΦ0_top, hΦ_cont⟩
    have hu₀ : u₀ ∈ A := by
      by_contra hu₀_not
      rw [lagrangianPerturbation_of_notMem hu₀_not 0] at hΦ0_top
      exact lt_irrefl ⊤ hΦ0_top
    have hΦ0_bot : lagrangianPerturbation A B L u₀ 0 ≠ ⊥ :=
      lagrangianPerturbation_ne_bot hB_ne L u₀ 0
    lift lagrangianPerturbation A B L u₀ 0 to ℝ using ⟨hΦ0_top.ne, hΦ0_bot⟩ with r₀ hr₀
    have h_ev : ∀ᶠ p in 𝓝 (0 : Y),
        lagrangianPerturbation A B L u₀ p < ((r₀ + 1 : ℝ) : EReal) :=
      hΦ_cont.eventually (eventually_lt_nhds (by
        rw [← hr₀, EReal.coe_lt_coe_iff]; linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h_ev
    have hr : 0 < δ / 2 := half_pos hδ
    refine ⟨u₀, hu₀, fun ρ => isBounded_iff_forall_norm_le.mpr ⟨max (r₀ + 1 - ρ) 0 / (δ / 2), ?_⟩⟩
    rintro pStar ⟨hpB, hρ⟩
    refine opNorm_le_of_bound_on_ball pStar hr (le_max_right _ _) fun p hp_norm => ?_
    have hp_ball : p ∈ Metric.ball (0 : Y) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have h_le_Φ : ((pStar p + L u₀ pStar : ℝ) : EReal) ≤ lagrangianPerturbation A B L u₀ p := by
      rw [lagrangianPerturbation_of_mem hu₀ p]
      exact le_iSup₂_of_le pStar hpB le_rfl
    have h_real : pStar p + L u₀ pStar < r₀ + 1 :=
      EReal.coe_lt_coe_iff.mp (h_le_Φ.trans_lt (hball hp_ball))
    exact (by linarith : pStar p ≤ r₀ + 1 - ρ).trans (le_max_left _ _)
  · rintro ⟨u₀, hu₀, hbdd_all⟩
    have ⟨p₀, hp₀⟩ := hB_ne
    let ρ₀ : ℝ := L u₀ p₀
    have hg_conv : ConvexOn ℝ B (fun qStar => -L u₀ qStar) := (hL_conc u₀ hu₀).neg
    have hg_lsc : LowerSemicontinuousOn (fun w : WeakDual ℝ Y => -L u₀ w.toStrongDual)
        {w : WeakDual ℝ Y | w.toStrongDual ∈ B} := (hL_usc u₀ hu₀).neg
    obtain ⟨p_min, c_min, h_min⟩ :=
      exists_weakStar_affine_minorant hB_ne hB_closed hB_conv hg_conv hg_lsc
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp (hbdd_all (ρ₀ - 1))
    let R : ℝ := max R₀ 0
    have hR_nonneg : 0 ≤ R := le_max_right _ _
    have h_out : ∀ qStar ∈ B, R < ‖qStar‖ → L u₀ qStar < ρ₀ - 1 := by
      intro qStar hqB hq_gt
      by_contra! h_ge
      linarith [(hR₀ qStar ⟨hqB, h_ge⟩).trans (le_max_left R₀ 0)]
    let M₀ : ℝ := max (ρ₀ - 1) (c_min + R * ‖p_min‖)
    have hL_upper : ∀ qStar ∈ B, L u₀ qStar ≤ M₀ := by
      intro qStar hqB
      by_cases hqR : ‖qStar‖ ≤ R
      · have hmin_q : qStar p_min - c_min ≤ -L u₀ qStar := h_min qStar hqB
        have h_eval : -qStar p_min ≤ ‖qStar‖ * ‖p_min‖ := by
          have := neg_le_abs (qStar p_min)
          rw [← Real.norm_eq_abs] at this
          exact this.trans (qStar.le_opNorm p_min)
        have h_prod : ‖qStar‖ * ‖p_min‖ ≤ R * ‖p_min‖ :=
          mul_le_mul_of_nonneg_right hqR (norm_nonneg p_min)
        exact (by linarith : L u₀ qStar ≤ c_min + R * ‖p_min‖).trans (le_max_right _ _)
      · rw [not_le] at hqR
        exact (h_out qStar hqB hqR).le.trans (le_max_left _ _)
    let K : ℝ := R + ‖p₀‖ + 1
    have hK_pos : 0 < K := by positivity
    let δ : ℝ := 1 / K
    have hδ_pos : 0 < δ := one_div_pos.mpr hK_pos
    let M : ℝ := max ((‖p₀‖ + K) * δ + M₀) (‖p₀‖ * δ + ρ₀)
    have hΦ_ball : ∀ p ∈ Metric.ball (0 : Y) δ,
        lagrangianPerturbation A B L u₀ p ≤ (M : EReal) := by
      intro p hp
      have hp_norm : ‖p‖ ≤ δ := by
        have hp' : dist p 0 < δ := Metric.mem_ball.mp hp
        rw [dist_zero_right] at hp'
        exact hp'.le
      rw [lagrangianPerturbation_of_mem hu₀ p, iSup₂_le_iff]
      intro qStar hqB
      rw [EReal.coe_le_coe_iff]
      by_cases h_dist : ‖qStar - p₀‖ ≤ K
      · have hq_norm : ‖qStar‖ ≤ ‖p₀‖ + K := by
          have := norm_sub_rev qStar p₀
          have htri := norm_le_insert' qStar p₀
          linarith
        have h_qp : qStar p ≤ (‖p₀‖ + K) * δ :=
          (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸
            (qStar.le_opNorm p).trans (mul_le_mul hq_norm hp_norm (norm_nonneg p) (by positivity)))
        exact (add_le_add h_qp (hL_upper qStar hqB)).trans (le_max_left _ _)
      · rw [not_le] at h_dist
        have h_diff_pos : 0 < ‖qStar - p₀‖ := lt_trans hK_pos h_dist
        let t : ℝ := K / ‖qStar - p₀‖
        have ht_pos : 0 < t := div_pos hK_pos h_diff_pos
        have ht_lt_one : t < 1 := (div_lt_one h_diff_pos).mpr h_dist
        have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_lt_one.le
        let mStar : StrongDual ℝ Y := (1 - t) • p₀ + t • qStar
        have hmB : mStar ∈ B := hB_conv hp₀ hqB h1t_nonneg ht_pos.le (by ring)
        have hm_eq : mStar = t • (qStar - p₀) + p₀ := by dsimp [mStar]; module
        have hm_norm_gt : R < ‖mStar‖ := by
          have h_step : ‖t • (qStar - p₀)‖ - ‖p₀‖ ≤ ‖mStar‖ := by
            rw [hm_eq]
            simpa [sub_neg_eq_add] using norm_sub_norm_le (t • (qStar - p₀)) (-p₀)
          have ht_norm : ‖t • (qStar - p₀)‖ = K := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
            exact div_mul_cancel₀ K h_diff_pos.ne'
          rw [ht_norm] at h_step
          dsimp [K] at h_step
          linarith
        have hLm_lt : L u₀ mStar < ρ₀ - 1 := h_out mStar hmB hm_norm_gt
        have h_conc := (hL_conc u₀ hu₀).2 hp₀ hqB h1t_nonneg ht_pos.le (by ring)
        simp only [smul_eq_mul] at h_conc
        have htL : t * L u₀ qStar < t * ρ₀ - 1 := by
          change (1 - t) * ρ₀ + t * L u₀ qStar ≤ L u₀ mStar at h_conc
          linarith
        have hLq : L u₀ qStar < ρ₀ - ‖qStar - p₀‖ / K := by
          have hdiv := (lt_div_iff₀ ht_pos).mpr (by linarith : L u₀ qStar * t < t * ρ₀ - 1)
          have hrhs : (t * ρ₀ - 1) / t = ρ₀ - 1 / t := by
            rw [sub_div, mul_div_cancel_left₀ ρ₀ ht_pos.ne']
          have h1t_eq : 1 / t = ‖qStar - p₀‖ / K := by dsimp [t]; rw [one_div_div]
          linarith
        have hp_decomp : qStar p = p₀ p + (qStar - p₀) p := by simp [sub_apply]
        have hp₀_le : p₀ p ≤ ‖p₀‖ * δ :=
          (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸
            (p₀.le_opNorm p).trans (mul_le_mul_of_nonneg_left hp_norm (norm_nonneg p₀)))
        have hdiff_le : (qStar - p₀) p ≤ ‖qStar - p₀‖ / K := by
          calc
            (qStar - p₀) p ≤ |(qStar - p₀) p| := le_abs_self _
            _ = ‖(qStar - p₀) p‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖qStar - p₀‖ * ‖p‖ := (qStar - p₀).le_opNorm p
            _ ≤ ‖qStar - p₀‖ * δ := mul_le_mul_of_nonneg_left hp_norm (norm_nonneg _)
            _ = ‖qStar - p₀‖ / K := by dsimp [δ]; ring
        exact (by linarith : qStar p + L u₀ qStar ≤ ‖p₀‖ * δ + ρ₀).trans (le_max_right _ _)
    let Φ₀ : Y → EReal := lagrangianPerturbation A B L u₀
    have hΦ₀_bot : ∀ p : Y, Φ₀ p ≠ ⊥ := lagrangianPerturbation_ne_bot hB_ne L u₀
    have hΦ₀_top : Φ₀ 0 < ⊤ :=
      lt_of_le_of_lt (hΦ_ball 0 (Metric.mem_ball_self hδ_pos)) (EReal.coe_lt_top M)
    have hΦ₀_prop : IsProper Φ₀ := ⟨hΦ₀_bot, ⟨0, hΦ₀_top.ne⟩⟩
    have hΦ₀_epi : Convex ℝ {q : Y × ℝ | Φ₀ q.1 ≤ (q.2 : EReal)} :=
      (lagrangianPerturbation_convex_lsc_right A B L u₀).1
    have hΦ₀_conv : ConvexOn ℝ {p : Y | Φ₀ p < ⊤} (fun p => (Φ₀ p).toReal) :=
      (convexOn_iff_convex_real_epigraph Φ₀ hΦ₀_prop).mpr hΦ₀_epi
    obtain ⟨hfin_ball, _, hLip⟩ :=
      local_lipschitz_of_upper_bound Φ₀ hΦ₀_prop hΦ₀_conv 0 δ M hδ_pos hΦ_ball
    have hcont_coe : ContinuousAt (fun p : Y => ((Φ₀ p).toReal : EReal)) 0 :=
      continuous_coe_real_ereal.continuousAt.comp
        (hLip.continuousOn.continuousAt (Metric.ball_mem_nhds 0 (by positivity)))
    have hev_eq : (fun p : Y => ((Φ₀ p).toReal : EReal)) =ᶠ[𝓝 (0 : Y)] Φ₀ := by
      filter_upwards [Metric.ball_mem_nhds (0 : Y) hδ_pos] with p hp
      exact EReal.coe_toReal (hfin_ball p hp) (hΦ₀_bot p)
    exact ⟨u₀, hΦ₀_top, hcont_coe.congr hev_eq⟩

/-! ### Proposition VI.4.2 and Lemma VI.4.4 -/

/-- **Proposition VI.4.2** (Ekeland and Témam 1999, Chapter VI, Section 4.2, equations
(4.16)–(4.20), printed p. 184): let `A ⊆ V` be a nonempty closed convex set, `C ⊆ Y` a nonempty
closed convex cone, `J : V → ℝ` convex and lower semicontinuous on `A`, and `B : V → Y` a
`C`-convex map on `A` whose scalarizations `u ↦ p* (B u)` are lower semicontinuous on `A` for
every `p*` in the polar cone `C* = {p* : StrongDual ℝ Y | ∀ y ∈ C, 0 ≤ p* y}`. Under Slater's
qualification condition `∃ u₀ ∈ A, -B u₀ ∈ interior C` (hypothesis III(5.24), p. 66), the
cone-constrained primal problem `⨅ u ∈ {u ∈ A | -B u ∈ C}, J u` coincides with
`⨅ u ∈ A, ⨆ p* ∈ C*, (J u + p* (B u))`, strong minimax duality holds without gap, and the dual
supremum is attained at some `pBar ∈ C*`. -/
theorem cone_constrained_lagrangian_strong_duality {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} {C : Set Y} (J : V → ℝ) (B : V → Y)
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_cone : ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t • y ∈ C)
    (hJ_conv : ConvexOn ℝ A J) (hJ_lsc : LowerSemicontinuousOn J A)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ C)
    (hB_lsc : ∀ pStar : StrongDual ℝ Y, (∀ y ∈ C, 0 ≤ pStar y) →
      LowerSemicontinuousOn (fun u => pStar (B u)) A)
    (hSlater : ∃ u₀ ∈ A, -B u₀ ∈ interior C) :
    let CStar : Set (StrongDual ℝ Y) := {pStar | ∀ y ∈ C, 0 ≤ pStar y}
    let L : V → StrongDual ℝ Y → ℝ := fun u pStar => J u + pStar (B u)
    (⨅ u ∈ {u ∈ A | -B u ∈ C}, (J u : EReal)) =
      (⨅ u ∈ A, ⨆ pStar ∈ CStar, (L u pStar : EReal)) ∧
    (⨅ u ∈ A, ⨆ pStar ∈ CStar, (L u pStar : EReal)) =
      (⨆ pStar ∈ CStar, ⨅ u ∈ A, (L u pStar : EReal)) ∧
    ∃ pBar ∈ CStar,
      (⨅ u ∈ A, (L u pBar : EReal)) =
        (⨆ pStar ∈ CStar, ⨅ u ∈ A, (L u pStar : EReal)) := by
  have _ := hA_ne; have _ := hA_closed; have _ := hJ_lsc; have _ := hB_lsc
  intro CStar L
  have ⟨y₀, hy₀⟩ := hC_ne
  have h0_C : (0 : Y) ∈ C := by simpa using hC_cone y₀ hy₀ 0 le_rfl
  have h0_CStar : (0 : StrongDual ℝ Y) ∈ CStar := fun _ _ => le_rfl
  have h_sup_u : ∀ u ∈ A,
      (⨆ pStar ∈ CStar, (L u pStar : EReal)) =
        open Classical in if -B u ∈ C then (J u : EReal) else ⊤ := by
    classical
    intro u _
    by_cases hBu : -B u ∈ C
    · simp only [hBu, ↓reduceIte]
      refine le_antisymm (iSup₂_le fun pStar hpStar => ?_) ?_
      · rw [EReal.coe_le_coe_iff]
        have hnonneg := hpStar (-B u) hBu
        simp only [map_neg] at hnonneg
        dsimp [L]; linarith
      · have h0 := le_iSup₂_of_le (f := fun pStar (_ : pStar ∈ CStar) => (L u pStar : EReal))
          0 h0_CStar le_rfl
        have hL0 : L u 0 = J u := by simp [L]
        rwa [hL0] at h0
    · simp only [hBu, ↓reduceIte, ← top_le_iff]
      obtain ⟨p₁, hp₁_C, hp₁_neg⟩ :=
        exists_dual_cone_neg_of_notMem hC_ne hC_closed hC_conv hC_cone hBu
      have hp₁_pos : 0 < p₁ (B u) := by simp only [map_neg] at hp₁_neg; linarith
      by_contra! h_lt_top
      set S : EReal := ⨆ pStar ∈ CStar, (L u pStar : EReal)
      have hS_ne_bot : S ≠ ⊥ := by
        have h0 := le_iSup₂_of_le (f := fun pStar (_ : pStar ∈ CStar) => (L u pStar : EReal))
          0 h0_CStar le_rfl
        have hL0 : L u 0 = J u := by simp [L]
        rw [hL0] at h0
        exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h0
      lift S to ℝ using ⟨h_lt_top.ne, hS_ne_bot⟩ with rS hrS
      let t : ℝ := max 0 ((rS - J u) / p₁ (B u) + 1)
      have ht_nonneg : 0 ≤ t := le_max_left _ _
      have ht_gt : (rS - J u) / p₁ (B u) < t :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have ht_mem : t • p₁ ∈ CStar := fun y hy => by
        simp only [smul_apply, smul_eq_mul]
        exact mul_nonneg ht_nonneg (hp₁_C y hy)
      have h_le : (L u (t • p₁) : EReal) ≤ (rS : EReal) := by
        rw [hrS]
        exact le_iSup₂_of_le (t • p₁) ht_mem le_rfl
      rw [EReal.coe_le_coe_iff] at h_le
      dsimp [L] at h_le
      simp only [smul_apply, smul_eq_mul] at h_le
      linarith [(div_lt_iff₀ hp₁_pos).mp ht_gt]
  have h_primal_eq :
      (⨅ u ∈ {u ∈ A | -B u ∈ C}, (J u : EReal)) =
        ⨅ u ∈ A, ⨆ pStar ∈ CStar, (L u pStar : EReal) := by
    classical
    refine le_antisymm (le_iInf₂ fun u hu => ?_) (le_iInf₂ fun u ⟨hu, hBu⟩ => ?_)
    · rw [h_sup_u u hu]
      by_cases hBu : -B u ∈ C
      · simp only [hBu, ↓reduceIte]
        exact iInf₂_le (f := fun v (_ : v ∈ {v ∈ A | -B v ∈ C}) => (J v : EReal)) u ⟨hu, hBu⟩
      · simp [hBu]
    · have hle := iInf₂_le (f := fun v (_ : v ∈ A) => ⨆ pStar ∈ CStar, (L v pStar : EReal)) u hu
      rw [h_sup_u u hu] at hle
      simpa only [hBu, ↓reduceIte] using hle
  have h_weak :
      (⨆ pStar ∈ CStar, ⨅ u ∈ A, (L u pStar : EReal)) ≤
        ⨅ u ∈ A, ⨆ pStar ∈ CStar, (L u pStar : EReal) :=
    iSup₂_le fun pStar hpStar => le_iInf₂ fun u hu =>
      (iInf₂_le (f := fun v (_ : v ∈ A) => (L v pStar : EReal)) u hu).trans
        (le_iSup₂_of_le pStar hpStar le_rfl)
  let h : Y → EReal := fun p => ⨅ u ∈ {u ∈ A | p - B u ∈ C}, (J u : EReal)
  have hh0 : h 0 = ⨅ u ∈ A, ⨆ pStar ∈ CStar, (L u pStar : EReal) := by
    dsimp [h]; simp only [zero_sub]; exact h_primal_eq
  obtain ⟨u₀, hu₀_A, hu₀_int⟩ := hSlater
  obtain ⟨r, hr, hball_C⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu₀_int)
  have hh_ball : ∀ p ∈ Metric.ball (0 : Y) r, h p ≤ (J u₀ : EReal) := by
    intro p hp
    have hp_C : p - B u₀ ∈ C := by
      apply hball_C
      rw [Metric.mem_ball, dist_eq_norm, show p - B u₀ - -B u₀ = p by abel]
      simpa [Metric.mem_ball, dist_zero_right] using hp
    exact iInf₂_le (f := fun v (_ : v ∈ {v ∈ A | p - B v ∈ C}) => (J v : EReal))
      u₀ ⟨hu₀_A, hp_C⟩
  have hh0_lt_top : h 0 < ⊤ :=
    lt_of_le_of_lt (hh_ball 0 (Metric.mem_ball_self hr)) (EReal.coe_lt_top (J u₀))
  rcases eq_or_ne (h 0) ⊥ with hh0_bot | hh0_ne_bot
  · have h_dual_bot : (⨆ pStar ∈ CStar, ⨅ u ∈ A, (L u pStar : EReal)) = ⊥ :=
      le_bot_iff.mp (by rwa [← hh0, hh0_bot] at h_weak)
    have h0_val : (⨅ u ∈ A, (L u 0 : EReal)) = ⊥ :=
      le_bot_iff.mp ((le_iSup₂_of_le 0 h0_CStar le_rfl).trans_eq h_dual_bot)
    exact ⟨h_primal_eq, by rw [← hh0, hh0_bot, h_dual_bot],
      ⟨0, h0_CStar, by rw [h0_val, h_dual_bot]⟩⟩
  · lift h 0 to ℝ using ⟨hh0_lt_top.ne, hh0_ne_bot⟩ with v₀ hv₀
    let Eh : Set (Y × ℝ) := {q : Y × ℝ | h q.1 ≤ (q.2 : EReal)}
    have hEh_conv : Convex ℝ Eh := by
      rintro ⟨p₁, t₁⟩ hp₁ ⟨p₂, t₂⟩ hp₂ a b ha hb hab
      simp only [Eh, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp₁ hp₂ ⊢
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hp₂
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hp₁
      have h_eps : ∀ ε : ℝ, 0 < ε →
          h (a • p₁ + b • p₂) ≤ ((a * t₁ + b * t₂ + ε : ℝ) : EReal) := by
        intro ε hε
        have ht₁ : h p₁ < ((t₁ + ε : ℝ) : EReal) :=
          lt_of_le_of_lt hp₁ (EReal.coe_lt_coe_iff.mpr (by linarith))
        have ht₂ : h p₂ < ((t₂ + ε : ℝ) : EReal) :=
          lt_of_le_of_lt hp₂ (EReal.coe_lt_coe_iff.mpr (by linarith))
        rw [iInf_lt_iff] at ht₁ ht₂
        obtain ⟨u₁, hu₁_sub⟩ := ht₁
        rw [iInf_lt_iff] at hu₁_sub
        obtain ⟨⟨hu₁_A, hu₁_C⟩, hJu₁⟩ := hu₁_sub
        obtain ⟨u₂, hu₂_sub⟩ := ht₂
        rw [iInf_lt_iff] at hu₂_sub
        obtain ⟨⟨hu₂_A, hu₂_C⟩, hJu₂⟩ := hu₂_sub
        rw [EReal.coe_lt_coe_iff] at hJu₁ hJu₂
        let u : V := a • u₁ + b • u₂
        have hu_A : u ∈ A := hA_conv hu₁_A hu₂_A ha hb hab
        have hu_C : (a • p₁ + b • p₂) - B u ∈ C := by
          rw [show (a • p₁ + b • p₂) - B u =
            (a • (p₁ - B u₁) + b • (p₂ - B u₂)) + (a • B u₁ + b • B u₂ - B u) by
            dsimp [u]; module]
          exact cone_add_mem hC_conv hC_cone
            (hC_conv hu₁_C hu₂_C ha hb hab)
            (hB_conv u₁ hu₁_A u₂ hu₂_A a b ha hb hab)
        have hJu_le : J u ≤ a * J u₁ + b * J u₂ := by
          simpa [u, smul_eq_mul] using hJ_conv.2 hu₁_A hu₂_A ha hb hab
        calc
          h (a • p₁ + b • p₂) ≤ (J u : EReal) :=
            iInf₂_le (f := fun v (_ : v ∈ {v ∈ A | (a • p₁ + b • p₂) - B v ∈ C}) => (J v : EReal))
              u ⟨hu_A, hu_C⟩
          _ ≤ ((a * t₁ + b * t₂ + ε : ℝ) : EReal) := by
            rw [EReal.coe_le_coe_iff]
            have : a * (t₁ + ε) + b * (t₂ + ε) = a * t₁ + b * t₂ + (a + b) * ε := by ring
            rw [hab, one_mul] at this
            nlinarith
      by_contra! h_gt
      rcases eq_or_ne (h (a • p₁ + b • p₂)) ⊤ with hh_top | hh_top
      · have h1 := h_eps 1 zero_lt_one
        rw [hh_top] at h1
        exact not_le_of_gt (EReal.coe_lt_top _) h1
      rcases eq_or_ne (h (a • p₁ + b • p₂)) ⊥ with hh_bot | hh_bot
      · rw [hh_bot] at h_gt; exact not_lt_bot h_gt
      lift h (a • p₁ + b • p₂) to ℝ using ⟨hh_top, hh_bot⟩ with rh hrh
      rw [EReal.coe_lt_coe_iff] at h_gt
      have h_half := h_eps ((rh - (a * t₁ + b * t₂)) / 2) (by linarith)
      linarith [EReal.coe_le_coe_iff.mp h_half]
    let M' : ℝ := max (J u₀) v₀ + 1
    have hv₀_lt_M' : v₀ < M' := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hJu₀_lt_M' : J u₀ < M' := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have h_int_M' : ((0 : Y), M') ∈ interior Eh := by
      rw [mem_interior_iff_mem_nhds]
      refine mem_of_superset (prod_mem_nhds (Metric.ball_mem_nhds 0 hr)
        (Ici_mem_nhds hJu₀_lt_M')) ?_
      rintro ⟨p, t⟩ ⟨hp, ht_ge⟩
      exact (hh_ball p hp).trans (EReal.coe_le_coe_iff.mpr ht_ge)
    have h_not_int : ((0 : Y), v₀) ∉ interior Eh := by
      intro h_mem
      rw [mem_interior_iff_mem_nhds] at h_mem
      obtain ⟨ε, hε, hball⟩ :=
        Metric.mem_nhds_iff.mp ((continuous_const.prodMk continuous_id).continuousAt h_mem)
      have h_in : v₀ - ε / 2 ∈ Metric.ball v₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, show v₀ - ε / 2 - v₀ = -(ε / 2) by ring,
          abs_neg, abs_of_pos (half_pos hε)]
        linarith
      have h_le : (v₀ : EReal) ≤ ((v₀ - ε / 2 : ℝ) : EReal) := by rw [hv₀]; exact hball h_in
      linarith [EReal.coe_le_coe_iff.mp h_le]
    obtain ⟨Λ, hΛ⟩ :=
      geometric_hahn_banach_point_open hEh_conv.interior isOpen_interior h_not_int
    let ψ : StrongDual ℝ Y := Λ.comp (ContinuousLinearMap.inl ℝ Y ℝ)
    let α : ℝ := Λ (0, 1)
    have hΛ_decomp : ∀ (p : Y) (t : ℝ), Λ (p, t) = ψ p + α * t := by
      intro p t
      have h_eq : ((p, t) : Y × ℝ) = (p, 0) + t • (0, 1) := by ext <;> simp
      rw [h_eq, map_add, map_smul, smul_eq_mul]
      change ψ p + t * α = ψ p + α * t; ring
    have hα : 0 < α := by
      have h1 := hΛ ((0 : Y), M') h_int_M'
      rw [hΛ_decomp 0 v₀, hΛ_decomp 0 M', map_zero, zero_add, zero_add] at h1
      exact pos_of_mul_pos_left (by linarith : 0 < α * (M' - v₀)) (by linarith)
    have hΛ_le : ∀ q ∈ Eh, Λ ((0 : Y), v₀) ≤ Λ q := by
      rintro ⟨p, t⟩ hpt
      by_contra! h_lt
      set d : ℝ := Λ ((0 : Y), v₀) - Λ (p, t)
      have hd : 0 < d := sub_pos.mpr h_lt
      set δ : ℝ := Λ ((0 : Y), M') - Λ ((0 : Y), v₀)
      have hδ : 0 < δ := sub_pos.mpr (hΛ ((0 : Y), M') h_int_M')
      have h_denom : 0 < d + 2 * δ := by linarith
      let a : ℝ := d / (d + 2 * δ)
      let b : ℝ := 2 * δ / (d + 2 * δ)
      have ha : 0 < a := div_pos hd h_denom
      have hb : 0 ≤ b := div_nonneg (by linarith) h_denom.le
      have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, div_self h_denom.ne']
      have h_sep := hΛ _ (hEh_conv.combo_interior_self_mem_interior h_int_M' hpt ha hb hab)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h_sep
      have h_rhs : a * Λ ((0 : Y), M') + b * Λ (p, t) = Λ ((0 : Y), v₀) + a * δ - b * d := by
        have h1 : Λ ((0 : Y), M') = Λ ((0 : Y), v₀) + δ := by dsimp [δ]; ring
        have h2 : Λ (p, t) = Λ ((0 : Y), v₀) - d := by dsimp [d]; ring
        rw [h1, h2]
        calc
          a * (Λ ((0 : Y), v₀) + δ) + b * (Λ ((0 : Y), v₀) - d) =
              (a + b) * Λ ((0 : Y), v₀) + a * δ - b * d := by ring
          _ = Λ ((0 : Y), v₀) + a * δ - b * d := by rw [hab, one_mul]
      have h_bd : b * d = 2 * (a * δ) := by dsimp [a, b]; ring
      rw [h_rhs, h_bd] at h_sep
      linarith [mul_pos ha hδ]
    let pBar : StrongDual ℝ Y := α⁻¹ • ψ
    have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
    have hpBar_sub : ∀ (p : Y) (t : ℝ), (p, t) ∈ Eh → v₀ - pBar p ≤ t := by
      intro p t hpt
      have h_ineq := hΛ_le (p, t) hpt
      rw [hΛ_decomp 0 v₀, hΛ_decomp p t, map_zero, zero_add] at h_ineq
      have h_mul := mul_le_mul_of_nonneg_left h_ineq hα_inv.le
      have hc0 : α⁻¹ * (α * v₀) = v₀ := by
        rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      have hcp : α⁻¹ * (ψ p + α * t) = α⁻¹ * ψ p + t := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      rw [hc0, hcp] at h_mul
      simp only [pBar, smul_apply, smul_eq_mul]
      linarith
    have hpBar_CStar : pBar ∈ CStar := by
      intro y hy
      by_contra! h_neg
      have hpos : 0 < -pBar y := neg_pos.mpr h_neg
      let k : ℝ := max 0 ((J u₀ - v₀ + pBar (B u₀)) / (-pBar y) + 1)
      have hk_nonneg : 0 ≤ k := le_max_left _ _
      have hk_gt : (J u₀ - v₀ + pBar (B u₀)) / (-pBar y) < k :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have hp_C : (B u₀ + k • y) - B u₀ ∈ C := by simpa using hC_cone y hy k hk_nonneg
      have h_in_Eh : (B u₀ + k • y, J u₀) ∈ Eh :=
        iInf₂_le (f := fun v (_ : v ∈ {v ∈ A | (B u₀ + k • y) - B v ∈ C}) => (J v : EReal))
          u₀ ⟨hu₀_A, hp_C⟩
      have h_sub := hpBar_sub (B u₀ + k • y) (J u₀) h_in_Eh
      simp only [map_add, map_smul, smul_eq_mul] at h_sub
      linarith [(div_lt_iff₀ hpos).mp hk_gt]
    have hpBar_lb : (v₀ : EReal) ≤ ⨅ u ∈ A, (L u pBar : EReal) := by
      refine le_iInf₂ fun u hu => ?_
      have hp_C : B u - B u ∈ C := by simpa using h0_C
      have h_in_Eh : (B u, J u) ∈ Eh :=
        iInf₂_le (f := fun v (_ : v ∈ {v ∈ A | B u - B v ∈ C}) => (J v : EReal))
          u ⟨hu, hp_C⟩
      have h_sub := hpBar_sub (B u) (J u) h_in_Eh
      rw [EReal.coe_le_coe_iff]; dsimp [L]; linarith
    have h_pBar_le_sup :
        (⨅ u ∈ A, (L u pBar : EReal)) ≤ ⨆ pStar ∈ CStar, ⨅ u ∈ A, (L u pStar : EReal) :=
      le_iSup₂_of_le pBar hpBar_CStar le_rfl
    have h_primal_v₀ : (⨅ u ∈ A, ⨆ pStar ∈ CStar, (L u pStar : EReal)) = (v₀ : EReal) := by
      rw [← hh0, hv₀]
    have h_eq_gap :
        (⨅ u ∈ A, ⨆ pStar ∈ CStar, (L u pStar : EReal)) =
          ⨆ pStar ∈ CStar, ⨅ u ∈ A, (L u pStar : EReal) :=
      le_antisymm (h_primal_v₀ ▸ hpBar_lb.trans h_pBar_le_sup) h_weak
    exact ⟨h_primal_eq, h_eq_gap, ⟨pBar, hpBar_CStar,
      le_antisymm h_pBar_le_sup (by rw [← h_eq_gap, h_primal_v₀]; exact hpBar_lb)⟩⟩

/-- **Lemma VI.4.4** (Ekeland and Témam 1999, Chapter VI, Section 4.2, equations (4.21)–(4.26),
printed pp. 184–185): for a nonempty closed convex cone `C ⊆ Y` with polar cone
`C* = {p* : StrongDual ℝ Y | ∀ y ∈ C, 0 ≤ p* y}`, Slater's interior qualification condition
`-B u₀ ∈ interior C` is equivalent to anti-coercivity `p* (B u₀) → -∞` as `‖p*‖ → +∞` with
`p* ∈ C*`. -/
theorem slater_iff_polar_anticoercive {V Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} (B : V → Y) (u₀ : V)
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_cone : ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t • y ∈ C) :
    -B u₀ ∈ interior C ↔
      Tendsto (fun pStar : StrongDual ℝ Y => pStar (B u₀))
        (comap norm atTop ⊓ 𝓟 {pStar : StrongDual ℝ Y | ∀ y ∈ C, 0 ≤ pStar y})
        atBot := by
  let CStar : Set (StrongDual ℝ Y) := {pStar | ∀ y ∈ C, 0 ≤ pStar y}
  constructor
  · intro h_int
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h_int)
    let δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    have hBu₀_mem : -B u₀ ∈ C := hball (Metric.mem_ball_self hr)
    have h_decay : ∀ pStar ∈ CStar, pStar (B u₀) ≤ -δ * ‖pStar‖ := by
      intro pStar hpStar
      have h_nonneg : 0 ≤ -pStar (B u₀) := by simpa [map_neg] using hpStar (-B u₀) hBu₀_mem
      have h_norm_le : ‖pStar‖ ≤ (-pStar (B u₀)) / δ := by
        refine opNorm_le_of_bound_on_ball pStar hδ h_nonneg fun p hp_norm => ?_
        have hw_ball : -B u₀ - p ∈ Metric.ball (-B u₀) r := by
          rw [Metric.mem_ball, dist_eq_norm, show -B u₀ - p - -B u₀ = -p by abel, norm_neg]
          dsimp [δ] at hp_norm
          linarith
        have h0 := hpStar (-B u₀ - p) (hball hw_ball)
        simp only [map_sub, map_neg] at h0
        linarith
      linarith [(le_div_iff₀ hδ).mp h_norm_le]
    rw [tendsto_atBot]
    intro M
    rw [eventually_inf_principal, eventually_comap]
    filter_upwards [eventually_ge_atTop ((-M) / δ)] with x hx pStar hp_norm hpStar
    have h1 := h_decay pStar hpStar
    have h2 : -M ≤ δ * ‖pStar‖ := by
      rw [hp_norm, mul_comm]
      exact (div_le_iff₀ hδ).mp hx
    linarith
  · intro h_tendsto
    rw [tendsto_atBot] at h_tendsto
    have h_ev := h_tendsto (-1)
    rw [eventually_inf_principal, eventually_comap] at h_ev
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp h_ev
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have h_unit : ∀ pStar ∈ CStar, R ≤ ‖pStar‖ → pStar (B u₀) ≤ -1 := fun pStar hpStar hR =>
      hR₀ ‖pStar‖ ((le_max_left R₀ 1).trans hR) pStar rfl hpStar
    have h_homog : ∀ pStar ∈ CStar, pStar (B u₀) ≤ -(1 / R) * ‖pStar‖ := by
      intro pStar hpStar
      by_cases hp0 : pStar = 0
      · subst hp0; simp
      have hp_pos : 0 < ‖pStar‖ := norm_pos_iff.mpr hp0
      let t : ℝ := R / ‖pStar‖
      have ht_pos : 0 < t := div_pos hR_pos hp_pos
      have ht_CStar : t • pStar ∈ CStar := fun y hy => by
        simp only [smul_apply, smul_eq_mul]
        exact mul_nonneg ht_pos.le (hpStar y hy)
      have ht_norm : ‖t • pStar‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact div_mul_cancel₀ R hp_pos.ne'
      have h_le := h_unit (t • pStar) ht_CStar ht_norm.symm.le
      simp only [smul_apply, smul_eq_mul] at h_le
      dsimp [t] at h_le
      have h_mul := mul_le_mul_of_nonneg_left h_le (div_nonneg hp_pos.le hR_pos.le)
      have h_lhs : (‖pStar‖ / R) * ((R / ‖pStar‖) * pStar (B u₀)) = pStar (B u₀) := by
        field_simp [hp_pos.ne', hR_pos.ne']
      rw [h_lhs] at h_mul
      linarith [show (‖pStar‖ / R) * (-1) = -(1 / R) * ‖pStar‖ by ring]
    let δ : ℝ := 1 / (2 * R)
    have hδ_pos : 0 < δ := by positivity
    rw [mem_interior_iff_mem_nhds]
    refine mem_of_superset (Metric.ball_mem_nhds (-B u₀) hδ_pos) ?_
    intro z hz
    by_contra hz_not
    obtain ⟨pStar, hpStar_C, hpStar_z⟩ :=
      exists_dual_cone_neg_of_notMem hC_ne hC_closed hC_conv hC_cone hz_not
    have hz_norm : ‖z - -B u₀‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hz).le
    have hp_w : -(pStar (z - -B u₀)) ≤ δ * ‖pStar‖ := by
      calc
        -(pStar (z - -B u₀)) ≤ |pStar (z - -B u₀)| := neg_le_abs _
        _ = ‖pStar (z - -B u₀)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖pStar‖ * ‖z - -B u₀‖ := pStar.le_opNorm _
        _ ≤ ‖pStar‖ * δ := mul_le_mul_of_nonneg_left hz_norm (norm_nonneg pStar)
        _ = δ * ‖pStar‖ := mul_comm _ _
    have hp_B := h_homog pStar hpStar_C
    have h_alg : (1 / R) * ‖pStar‖ - δ * ‖pStar‖ = (1 / (2 * R)) * ‖pStar‖ := by
      dsimp [δ]
      ring
    have hpz_ge : (1 / (2 * R)) * ‖pStar‖ ≤ pStar z := by
      rw [show z = -B u₀ + (z - -B u₀) by abel, map_add, map_neg]
      linarith
    linarith [show 0 ≤ (1 / (2 * R)) * ‖pStar‖ by positivity]

end AnalysisBase.Convex

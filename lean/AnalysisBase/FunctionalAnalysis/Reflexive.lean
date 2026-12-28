/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Reflexive spaces and weak sequential compactness

This module proves basic permanence properties of reflexive real normed spaces—where reflexivity is
expressed directly as surjectivity of `NormedSpace.inclusionInDoubleDual ℝ X`—together with weak
sequential compactness when the strong dual is separable:

* `AnalysisBase.FunctionalAnalysis.reflexive_prod`: the product of two reflexive real normed spaces
  is reflexive.
* `AnalysisBase.FunctionalAnalysis.reflexive_pi`: a finite product of reflexive real normed spaces
  is reflexive.
* `AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed`: a closed subspace of a reflexive real
  normed space is reflexive, proved via geometric and analytic Hahn–Banach.
* `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto`: every bounded sequence in a
  reflexive real normed space with separable strong dual has a weakly convergent subsequence,
  proved via sequential Banach–Alaoglu (`WeakDual.isSeqCompact_closedBall`).

Source: `StationaryMFG/Periodic/{LpReflexive,Reflexive,Separability,WeakCompactness}.lean` (Diogo
Gomes, Apache 2.0) and `LpSpaces/LpSpaces/LpReflexive.lean` (Diogo Gomes, Apache 2.0). This file is
modified from it (refactored onto Mathlib). Source commit: `StationaryMFG` commit `e191c98`
(2026-05-10) for the four `Periodic` files, and `LpSpaces` commit `cc3b38a` (2026-04-26) for
`LpReflexive.lean`. See `NOTICE.md`.
-/

open Filter Topology
open scoped BigOperators

namespace AnalysisBase.FunctionalAnalysis

/-- A product of two reflexive spaces is reflexive. -/
theorem reflexive_prod {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X × Y)) := by
  intro Φ
  let precompFst : StrongDual ℝ X →L[ℝ] StrongDual ℝ (X × Y) :=
    (ContinuousLinearMap.fst ℝ X Y).precomp ℝ
  let precompSnd : StrongDual ℝ Y →L[ℝ] StrongDual ℝ (X × Y) :=
    (ContinuousLinearMap.snd ℝ X Y).precomp ℝ
  let ΦX : StrongDual ℝ (StrongDual ℝ X) := Φ.comp precompFst
  let ΦY : StrongDual ℝ (StrongDual ℝ Y) := Φ.comp precompSnd
  obtain ⟨x, hx⟩ := hX ΦX
  obtain ⟨y, hy⟩ := hY ΦY
  refine ⟨(x, y), ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  change f (x, y) = Φ f
  set fl : StrongDual ℝ X := f.comp (ContinuousLinearMap.inl ℝ X Y)
  set fr : StrongDual ℝ Y := f.comp (ContinuousLinearMap.inr ℝ X Y)
  have hdecompPt : f (x, y) = fl x + fr y :=
    (ContinuousLinearMap.comp_inl_add_comp_inr f (x, y)).symm
  have hxf : fl x = Φ (precompFst fl) := by
    have := congr_arg (fun g : StrongDual ℝ (StrongDual ℝ X) => g fl) hx
    simpa [ΦX, NormedSpace.inclusionInDoubleDual] using this
  have hyf : fr y = Φ (precompSnd fr) := by
    have := congr_arg (fun g : StrongDual ℝ (StrongDual ℝ Y) => g fr) hy
    simpa [ΦY, NormedSpace.inclusionInDoubleDual] using this
  have hfst : precompFst fl = fl.comp (ContinuousLinearMap.fst ℝ X Y) := rfl
  have hsnd : precompSnd fr = fr.comp (ContinuousLinearMap.snd ℝ X Y) := rfl
  have hdecompMap :
      f = fl.comp (ContinuousLinearMap.fst ℝ X Y) +
          fr.comp (ContinuousLinearMap.snd ℝ X Y) := by
    apply ContinuousLinearMap.ext
    intro v
    simpa [fl, fr] using (ContinuousLinearMap.comp_inl_add_comp_inr f v).symm
  calc f (x, y)
      = fl x + fr y := hdecompPt
    _ = Φ (precompFst fl) + Φ (precompSnd fr) := by rw [hxf, hyf]
    _ = Φ (fl.comp (ContinuousLinearMap.fst ℝ X Y)) +
          Φ (fr.comp (ContinuousLinearMap.snd ℝ X Y)) := by rw [hfst, hsnd]
    _ = Φ (fl.comp (ContinuousLinearMap.fst ℝ X Y) +
            fr.comp (ContinuousLinearMap.snd ℝ X Y)) := (map_add Φ _ _).symm
    _ = Φ f := by rw [← hdecompMap]

/-- A finite product of reflexive spaces is reflexive. -/
theorem reflexive_pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)]
    (hE : ∀ i, Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (E i))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (∀ i, E i)) := by
  classical
  intro Φ
  let precompProj : ∀ i, StrongDual ℝ (E i) →L[ℝ] StrongDual ℝ (∀ j, E j) :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := E) i).precomp ℝ
  let Φi : ∀ i, StrongDual ℝ (StrongDual ℝ (E i)) :=
    fun i => Φ.comp (precompProj i)
  choose x hx using fun i => hE i (Φi i)
  refine ⟨x, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  change f x = Φ f
  have hdecompPt : f x = ∑ i, f.comp (ContinuousLinearMap.single ℝ E i) (x i) := by
    simpa [Finset.sum_apply] using
      (ContinuousLinearMap.sum_comp_single (R := ℝ) (φ := E) f x).symm
  have hcoord : ∀ i,
      f.comp (ContinuousLinearMap.single ℝ E i) (x i) =
        Φ ((f.comp (ContinuousLinearMap.single ℝ E i)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) := by
    intro i
    have hxi := hx i
    have := congr_arg
      (fun g : StrongDual ℝ (StrongDual ℝ (E i)) =>
        g (f.comp (ContinuousLinearMap.single ℝ E i))) hxi
    simpa [Φi, precompProj, NormedSpace.inclusionInDoubleDual] using this
  have hdecompMap :
      f = ∑ i, (f.comp (ContinuousLinearMap.single ℝ E i)).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := E) i) := by
    apply ContinuousLinearMap.ext
    intro v
    have := (ContinuousLinearMap.sum_comp_single (R := ℝ) (φ := E) f v).symm
    simpa [Finset.sum_apply] using this
  calc f x
      = ∑ i, f.comp (ContinuousLinearMap.single ℝ E i) (x i) := hdecompPt
    _ = ∑ i, Φ ((f.comp (ContinuousLinearMap.single ℝ E i)).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) :=
          Finset.sum_congr rfl fun i _ => hcoord i
    _ = Φ (∑ i, (f.comp (ContinuousLinearMap.single ℝ E i)).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) := (map_sum Φ _ _).symm
    _ = Φ f := by rw [← hdecompMap]

/-- A closed subspace of a reflexive space is reflexive. -/
theorem reflexive_of_isClosed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (S : Submodule ℝ X) (hS : IsClosed (S : Set X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S) := by
  intro Φ
  let res : StrongDual ℝ X →L[ℝ] StrongDual ℝ S := S.subtypeL.precomp ℝ
  obtain ⟨x, hx⟩ := hX (Φ.comp res)
  have hx_eq : ∀ f : StrongDual ℝ X, f x = Φ (f.comp S.subtypeL) := by
    intro f
    have := congr_arg (fun Ψ : StrongDual ℝ (StrongDual ℝ X) => Ψ f) hx
    simpa [res, NormedSpace.inclusionInDoubleDual] using this
  have hxS : x ∈ S := by
    by_contra hxS
    obtain ⟨f, u, hfS, hfx⟩ := geometric_hahn_banach_closed_point S.convex hS hxS
    have hu_pos : 0 < u := by simpa using hfS 0 S.zero_mem
    have hf_sub : f.comp S.subtypeL = 0 := by
      ext y
      simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        zero_apply]
      by_contra hfy
      have hmem : (u / f y) • (y : X) ∈ S := S.smul_mem (u / f y) y.2
      have hlt := hfS _ hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hfy] at hlt
      exact lt_irrefl u hlt
    have hfx_zero : f x = 0 := by rw [hx_eq f, hf_sub, map_zero]
    linarith
  refine ⟨⟨x, hxS⟩, ?_⟩
  apply ContinuousLinearMap.ext
  intro g
  change g ⟨x, hxS⟩ = Φ g
  obtain ⟨f, hf_ext, -⟩ := exists_extension_norm_eq S g
  have hfg : f.comp S.subtypeL = g := by
    ext y
    exact hf_ext y
  rw [← hf_ext ⟨x, hxS⟩, hx_eq f, hfg]

/-- In a reflexive space with a separable dual, every bounded sequence has a weakly convergent
subsequence. -/
theorem exists_subseq_weakly_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [TopologicalSpace.SeparableSpace (StrongDual ℝ X)] {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (x : X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x)) := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ n, ‖u n‖ ≤ R := by
    rcases (Metric.isBounded_range_iff).1 hu with ⟨C, hC⟩
    refine ⟨‖u 0‖ + C, fun n => ?_⟩
    have h1 : ‖u n - u 0‖ ≤ C := by simpa [dist_eq_norm] using hC n 0
    have h2 : ‖u n‖ ≤ ‖u 0‖ + ‖u n - u 0‖ := by simpa using norm_add_le (u 0) (u n - u 0)
    linarith
  let Y : ℕ → WeakDual ℝ (StrongDual ℝ X) :=
    fun n => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ X (u n))
  have hY_mem : ∀ n, Y n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖NormedSpace.inclusionInDoubleDual ℝ X (u n)‖ ≤ R
    have hnorm : ‖NormedSpace.inclusionInDoubleDual ℝ X (u n)‖ = ‖u n‖ :=
      (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := X)).norm_map (u n)
    rw [hnorm]
    exact hR n
  have hSeqCompact :=
    WeakDual.isSeqCompact_closedBall ℝ (StrongDual ℝ X) (0 : StrongDual ℝ (StrongDual ℝ X)) R
  obtain ⟨Y₀, -, φ, hφ, hY₀⟩ := hSeqCompact hY_mem
  obtain ⟨x, hx⟩ := hX (WeakDual.toStrongDual Y₀)
  refine ⟨x, φ, hφ, fun f => ?_⟩
  have heval := ((WeakDual.eval_continuous f).tendsto Y₀).comp hY₀
  have hfx : Y₀ f = f x := by
    have := congr_arg (fun Ψ : StrongDual ℝ (StrongDual ℝ X) => Ψ f) hx
    exact this.symm
  simpa [Y, Function.comp_def, hfx] using heval

end AnalysisBase.FunctionalAnalysis

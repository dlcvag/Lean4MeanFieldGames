/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.SmoothVariationLemmas

/-!
# Increasing cutoff exhaustion of an open set

An open set `Ω ⊆ ℝ^d` has an increasing sequence of smooth cutoffs `χₙ`, with values in `[0, 1]`,
compact support inside `Ω`, `χ₀ = 0`, such that every compact subset of `Ω` has a neighbourhood
on which all `χₙ` with `n` large equal `1`. The differences `χₙ₊₁ - χₙ` are then a locally finite
smooth partition of unity of `Ω`.

The sequence is the sequence of partial sums of the partition of unity
`AnalysisBase.BoundedVariation.SmoothVariationLemmas.smooth_open_partition`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace AnalysisBase.BoundedVariation

/-- **Increasing cutoff exhaustion.** Every open set has smooth cutoffs `χₙ` with compact support
in the set, increasing in `n` from `0`, with values in `[0, 1]`, which are eventually `1` on a
neighbourhood of each compact subset. -/
theorem exists_cutoff_exhaustion {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) :
    ∃ χ : ℕ → E d → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ Ω) ∧
      (∀ x, χ 0 x = 0) ∧ (∀ n x, 0 ≤ χ n x) ∧ (∀ n x, χ n x ≤ 1) ∧
      (∀ n x, χ n x ≤ χ (n + 1) x) ∧
      ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
        ∃ N : ℕ, ∃ W : Set (E d), IsOpen W ∧ K ⊆ W ∧ ∀ n ≥ N, ∀ x ∈ W, χ n x = 1 := by
  obtain ⟨ζ, hζ, hsum1, hloc⟩ := SmoothVariationLemmas.smooth_open_partition hΩ
  let χ : ℕ → E d → ℝ := fun n x => ∑ i ∈ Finset.range n, ζ i x
  have hχsucc : ∀ n x, χ (n + 1) x = χ n x + ζ n x := fun n x =>
    Finset.sum_range_succ (fun i => ζ i x) n
  have h0 : χ 0 = 0 := by
    funext x
    simp [χ]
  have hprop : ∀ n, HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ Ω := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      exact ⟨HasCompactSupport.zero, by simp⟩
    | succ n ih =>
      have e : χ (n + 1) = χ n + ζ n := funext (hχsucc n)
      rw [e]
      exact ⟨ih.1.add (hζ n).2.1, (tsupport_add _ _).trans (union_subset ih.2 (hζ n).2.2.1)⟩
  have hnn : ∀ n x, 0 ≤ χ n x := fun n x =>
    Finset.sum_nonneg fun i _ => (hζ i).2.2.2 x
  refine ⟨χ, fun n => ⟨ContDiff.sum fun i _ => (hζ i).1, (hprop n).1, (hprop n).2⟩,
    fun x => by rw [h0]; rfl, hnn, fun n x => hsum1 n x,
    fun n x => by rw [hχsucc]; exact le_add_of_nonneg_right ((hζ n).2.2.2 x), ?_⟩
  intro K hK hKΩ
  have hnb : ∀ x ∈ K, ∃ N : ℕ, ∃ V : Set (E d), IsOpen V ∧ x ∈ V ∧
      ∀ n ≥ N, ∀ y ∈ V, χ n y = 1 := by
    intro x hx
    obtain ⟨N, hN⟩ := hloc x (hKΩ hx)
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.mp hN
    refine ⟨N, V, hVo, hxV, fun n hn y hy => ?_⟩
    obtain ⟨hz, h1⟩ := hV y hy
    induction n, hn using Nat.le_induction with
    | base => exact h1
    | succ m hm ih => rw [hχsucc, ih, hz m hm, add_zero]
  choose! N V hVo hxV hV1 using hnb
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover V
    (fun x hx => (hVo x hx).mem_nhds (hxV x hx))
  refine ⟨t.sup N, ⋃ x ∈ t, V x, isOpen_biUnion fun x hx => hVo x (htK x hx), hcov,
    fun n hn y hy => ?_⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp hy
  exact hV1 x (htK x hxt) n ((Finset.le_sup hxt).trans hn) y hyx

end AnalysisBase.BoundedVariation

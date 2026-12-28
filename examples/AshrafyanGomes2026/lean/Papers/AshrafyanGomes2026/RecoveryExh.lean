/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedRepresent
import Papers.AshrafyanGomes2026.RecoveryAux

/-!
# Theorem 5.5: the exhaustion of `Ω` by cutoffs

Every open `Ω ⊆ ℝ²` has an exhaustion `Exh Ω` (`RecoveryAux`): cutoffs `χₙ ∈ C_c^∞(Ω)`, increasing,
equal to `1` near a compact exhaustion of `Ω`. Its differences `φᵢ = χ_{i+1} - χᵢ` are the
nonnegative locally finite partition of unity of the paper (line 1411).
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

variable {Ω : Set (ℝ × ℝ)}

theorem exists_exh (hΩ : IsOpen Ω) : Nonempty (Exh Ω) := by
  haveI : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let KE : CompactExhaustion Ω := CompactExhaustion.choice Ω
  set C : ℕ → Set (ℝ × ℝ) := fun n => Subtype.val '' (KE n) with hCdef
  have hC : ∀ n, IsCompact (C n) := fun n => (KE.isCompact n).image continuous_subtype_val
  have hCΩ : ∀ n, C n ⊆ Ω := fun n => by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  have step : ∀ (n : ℕ) (χ : ℝ × ℝ → ℝ), IsTestFn Ω χ → (∀ p, χ p ≤ 1) →
      ∃ χ' : ℝ × ℝ → ℝ, IsTestFn Ω χ' ∧ (∀ p, 0 ≤ χ' p ∧ χ' p ≤ 1) ∧ (∀ p, χ p ≤ χ' p) ∧
        ∃ V : Set (ℝ × ℝ), IsOpen V ∧ C n ⊆ V ∧ ∀ x ∈ V, χ' x = 1 := by
    intro n χ hχ h1
    have hcomp : IsCompact (C n ∪ tsupport χ) := (hC n).union hχ.2.1
    have hsub : C n ∪ tsupport χ ⊆ Ω := union_subset (hCΩ n) hχ.2.2
    obtain ⟨L, hL, hCL, hLΩ⟩ := exists_compact_between hcomp hΩ hsub
    obtain ⟨f, hf, hfc, hfs, hfb, hf1⟩ := compact_cutoff hL hΩ hLΩ
    refine ⟨f, ⟨hf, hfc, hfs⟩, hfb, fun p => ?_, interior L, isOpen_interior,
      subset_union_left.trans hCL, fun x hx => hf1 x (interior_subset hx)⟩
    by_cases hp : p ∈ tsupport χ
    · rw [hf1 p (interior_subset (hCL (subset_union_right hp)))]; exact h1 p
    · rw [image_eq_zero_of_notMem_tsupport hp]; exact (hfb p).1
  choose! F hF using step
  let χ : ℕ → ℝ × ℝ → ℝ := fun n => Nat.rec (fun _ => 0) (fun n c => F n c) n
  have hχ0 : χ 0 = fun _ => 0 := rfl
  have hχs : ∀ n, χ (n + 1) = F n (χ n) := fun n => rfl
  have hprop : ∀ n, IsTestFn Ω (χ n) ∧ ∀ p, 0 ≤ χ n p ∧ χ n p ≤ 1 := by
    intro n
    induction n with
    | zero => exact ⟨by rw [hχ0]; exact isTestFn_zero, fun p => by simp [hχ0]⟩
    | succ n ih =>
      rw [hχs]
      obtain ⟨a, b, -, -⟩ := hF n (χ n) ih.1 (fun p => (ih.2 p).2)
      exact ⟨a, b⟩
  have hmono : ∀ n p, χ n p ≤ χ (n + 1) p := fun n p => by
    rw [hχs]
    exact (hF n (χ n) (hprop n).1 (fun p => ((hprop n).2 p).2)).2.2.1 p
  have hone : ∀ n, ∃ V : Set (ℝ × ℝ), IsOpen V ∧ C n ⊆ V ∧ ∀ x ∈ V, χ (n + 1) x = 1 := by
    intro n
    rw [hχs]
    exact (hF n (χ n) (hprop n).1 (fun p => ((hprop n).2 p).2)).2.2.2
  choose V hVo hCV hV1 using hone
  refine ⟨⟨χ, fun n => (hprop n).1, fun p => by simp [hχ0], fun n p => ((hprop n).2 p).1,
    fun n p => ((hprop n).2 p).2, hmono, ?_⟩⟩
  intro K hK hKΩ
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set Ω) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    simpa [Subtype.image_preimage_coe, inter_eq_right.mpr hKΩ] using hK
  obtain ⟨n₀, hn₀⟩ := KE.exists_superset_of_isCompact hK'
  have hKC : K ⊆ C n₀ := fun x hx => ⟨⟨x, hKΩ hx⟩, hn₀ hx, rfl⟩
  refine ⟨n₀ + 1, V n₀, hVo n₀, hKC.trans (hCV n₀), fun n hn x hx => ?_⟩
  have h1 := hV1 n₀ x hx
  have h2 : ∀ m, n₀ + 1 ≤ m → χ m x = 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h1
    | succ m hm ih => exact le_antisymm (((hprop (m + 1)).2 x).2) (ih ▸ hmono m x)
  exact h2 n hn

end Relaxed

end CrowdCollision

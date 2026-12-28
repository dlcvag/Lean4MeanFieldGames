/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Measurability of the pointwise conjugate, and measurable selection

For an integrand `j : K → E → ℝ`, jointly measurable and continuous in the second variable, and a
density `ρ : K → E`, the pointwise conjugate `x ↦ j*(x, ρ x)` is the supremum over a countable
dense set of the real measurable functions `x ↦ ⟪ρ x, d n⟫ - j x (d n)`. This gives:

* `conjugate_eq_iSup_dense`: the conjugate of a continuous real function is a countable supremum.
* `aemeasurable_conjugate_density`: measurability of `x ↦ j*(x, ρ x)` (paper lines 1255–1262).
* `exists_measurable_argmax`: a measurable choice of a maximizing index among finitely many
  measurable functions. This replaces the measurable near-maximizer of the plan: for finitely many
  directions the maximum is attained, so no `ε` is needed.
* `exists_measurable_modification`: the plan's hypotheses (`j · z` a.e. measurable for each `z`,
  `j x` continuous a.e.) give a jointly measurable `j'` with `j' x = j x` for a.e. `x`.
-/

open MeasureTheory Filter Topology Set

namespace AnalysisBase.Convex

section Conjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The conjugate of a continuous real function is the supremum over a dense sequence. -/
theorem conjugate_eq_iSup_dense (f : E → ℝ) (hf : Continuous f) (w : E) {d : ℕ → E}
    (hd : DenseRange d) :
    conjugate (fun z => (f z : EReal)) (InnerProductSpace.toDual ℝ E w) =
      ⨆ n, (((inner ℝ w (d n) - f (d n) : ℝ)) : EReal) := by
  have hg : Continuous (fun z => inner ℝ w z - f z) :=
    (continuous_const.inner continuous_id).sub hf
  refine le_antisymm (iSup_le fun z => ?_) (iSup_le fun n => ?_)
  · set c : EReal := ⨆ n, (((inner ℝ w (d n) - f (d n) : ℝ)) : EReal) with hc
    have hS : IsClosed {z | (((inner ℝ w z - f z : ℝ)) : EReal) ≤ c} :=
      isClosed_le (continuous_coe_real_ereal.comp hg) continuous_const
    have hsub : closure (range d) ⊆ {z | (((inner ℝ w z - f z : ℝ)) : EReal) ≤ c} :=
      hS.closure_subset_iff.mpr (range_subset_iff.mpr fun n => le_iSup (fun n =>
        (((inner ℝ w (d n) - f (d n) : ℝ)) : EReal)) n)
    have hz : z ∈ closure (range d) := by rw [hd.closure_range]; exact mem_univ z
    have := hsub hz
    simp only [mem_ofPred_eq] at this
    rw [InnerProductSpace.toDual_apply_apply, ← EReal.coe_sub]
    exact this
  · have := le_iSup (fun z => ((InnerProductSpace.toDual ℝ E w z : ℝ) : EReal) -
      (f z : EReal)) (d n)
    rw [InnerProductSpace.toDual_apply_apply, ← EReal.coe_sub] at this
    exact this

variable {K : Type*} [MeasurableSpace K] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- **Measurability of the pointwise conjugate.** If `j` is jointly measurable and `j x` is
continuous for a.e. `x`, and `ρ` is a.e. measurable, then `x ↦ j*(x, ρ x)` is a.e. measurable. -/
theorem aemeasurable_conjugate_density (μ : Measure K) (j : K → E → ℝ)
    (hj : Measurable (Function.uncurry j)) (hcont : ∀ᵐ x ∂μ, Continuous (j x))
    (ρ : K → E) (hρ : AEMeasurable ρ μ) :
    AEMeasurable (fun x => conjugate (fun z => (j x z : EReal))
      (InnerProductSpace.toDual ℝ E (ρ x))) μ := by
  have hd := TopologicalSpace.denseRange_denseSeq E
  have hmeas : ∀ n, AEMeasurable (fun x =>
      (((inner ℝ (ρ x) (TopologicalSpace.denseSeq E n) -
        j x (TopologicalSpace.denseSeq E n) : ℝ)) : EReal)) μ := by
    intro n
    have h1 : AEMeasurable (fun x => inner ℝ (ρ x) (TopologicalSpace.denseSeq E n)) μ :=
      hρ.inner aemeasurable_const
    have h2 : Measurable (fun x => j x (TopologicalSpace.denseSeq E n)) :=
      hj.comp (measurable_id.prodMk measurable_const)
    exact measurable_coe_real_ereal.comp_aemeasurable (h1.sub h2.aemeasurable)
  refine (AEMeasurable.iSup hmeas).congr ?_
  filter_upwards [hcont] with x hx
  exact (conjugate_eq_iSup_dense (j x) hx (ρ x) hd).symm

end Conjugate

section Selection

variable {K : Type*} [MeasurableSpace K]

/-- **Measurable choice of a maximizing index among finitely many measurable functions.** -/
theorem exists_measurable_argmax (f : ℕ → K → ℝ) (hf : ∀ i, Measurable (f i)) (N : ℕ) :
    ∃ s : K → ℕ, Measurable s ∧ (∀ x, s x ≤ N) ∧ ∀ x, ∀ i ≤ N, f i x ≤ f (s x) x := by
  induction N with
  | zero =>
    refine ⟨fun _ => 0, measurable_const, fun _ => le_rfl, fun x i hi => ?_⟩
    have : i = 0 := Nat.le_zero.mp hi
    subst this; exact le_rfl
  | succ N ih =>
    obtain ⟨s, hs, hsN, hmax⟩ := ih
    have hfs : Measurable (fun x => f (s x) x) := by
      have : Measurable (Function.uncurry f) :=
        measurable_from_prod_countable_right (fun i => hf i)
      exact this.comp (hs.prodMk measurable_id)
    refine ⟨fun x => if f (s x) x < f (N + 1) x then N + 1 else s x, ?_, ?_, ?_⟩
    · exact Measurable.ite (measurableSet_lt hfs (hf _)) measurable_const hs
    · intro x
      dsimp only
      split_ifs
      · exact le_rfl
      · exact (hsN x).trans (Nat.le_succ N)
    · intro x i hi
      dsimp only
      by_cases h : f (s x) x < f (N + 1) x
      · rw [if_pos h]
        rcases Nat.lt_or_ge i (N + 1) with hlt | hge
        · exact (hmax x i (Nat.lt_succ_iff.mp hlt)).trans h.le
        · have : i = N + 1 := le_antisymm hi hge
          subst this; exact le_rfl
      · rw [if_neg h]
        rcases Nat.lt_or_ge i (N + 1) with hlt | hge
        · exact hmax x i (Nat.lt_succ_iff.mp hlt)
        · have : i = N + 1 := le_antisymm hi hge
          subst this; exact not_lt.mp h

end Selection

section Modification

variable {K E : Type*} [MeasurableSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Null-set modification.** If `j · z` is a.e. measurable for each `z` and `j x` is continuous
for a.e. `x`, then there is `j'` jointly measurable, continuous in the second variable for every
`x`, with `j' x = j x` for a.e. `x`. -/
theorem exists_measurable_modification (μ : Measure K) (j : K → E → ℝ)
    (hjmeas : ∀ z, AEStronglyMeasurable (fun x => j x z) μ)
    (hjcont : ∀ᵐ x ∂μ, Continuous (j x)) :
    ∃ j' : K → E → ℝ, Measurable (Function.uncurry j') ∧ (∀ x, Continuous (j' x)) ∧
      ∀ᵐ x ∂μ, j' x = j x := by
  classical
  set D : ℕ → E := TopologicalSpace.denseSeq E with hD
  have hDd : DenseRange D := TopologicalSpace.denseRange_denseSeq E
  set g : ℕ → K → ℝ := fun n => (hjmeas (D n)).mk (fun x => j x (D n)) with hg
  have hgm : ∀ n, Measurable (g n) := fun n => (hjmeas (D n)).stronglyMeasurable_mk.measurable
  have hgae : ∀ n, ∀ᵐ x ∂μ, j x (D n) = g n x := fun n => (hjmeas (D n)).ae_eq_mk
  have hgood : ∀ᵐ x ∂μ, Continuous (j x) ∧ ∀ n, j x (D n) = g n x := by
    filter_upwards [hjcont, ae_all_iff.mpr hgae] with x h1 h2 using ⟨h1, h2⟩
  obtain ⟨t, hts, htm, htnull⟩ := exists_measurable_superset_of_null
    (show μ {x | ¬ (Continuous (j x) ∧ ∀ n, j x (D n) = g n x)} = 0 from hgood)
  set G : Set K := tᶜ with hG
  have hGm : MeasurableSet G := htm.compl
  have hGgood : ∀ x ∈ G, Continuous (j x) ∧ ∀ n, j x (D n) = g n x := by
    intro x hx
    by_contra hcon
    exact hx (hts hcon)
  refine ⟨fun x z => if x ∈ G then j x z else 0, ?_, ?_, ?_⟩
  · refine (measurable_uncurry_of_continuous_of_measurable
      (u := fun z x => if x ∈ G then j x z else 0) (fun x => ?_) (fun z => ?_)).comp
      measurable_swap
    · by_cases hx : x ∈ G
      · simpa [hx] using (hGgood x hx).1
      · simp [hx]; exact continuous_const
    · obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp
        (show z ∈ closure (range D) by rw [hDd.closure_range]; exact mem_univ z)
      choose m hm using hseq
      refine measurable_of_tendsto_metrizable (f := fun k x => if x ∈ G then g (m k) x else 0)
        (fun k => Measurable.ite hGm (hgm _) measurable_const) ?_
      refine tendsto_pi_nhds.mpr fun x => ?_
      by_cases hx : x ∈ G
      · simp [hx]
        have := ((hGgood x hx).1.tendsto z).comp hlim
        refine this.congr fun k => ?_
        simp only [Function.comp, ← hm k, (hGgood x hx).2 (m k)]
      · simp [hx]
  · intro x
    by_cases hx : x ∈ G
    · simpa [hx] using (hGgood x hx).1
    · simp [hx]; exact continuous_const
  · have : ∀ᵐ x ∂μ, x ∈ G := by
      have : μ tᶜᶜ = 0 := by simpa using htnull
      rw [ae_iff]; simpa [hG] using htnull
    filter_upwards [this] with x hx
    funext z
    simp [hx]

end Modification

end AnalysisBase.Convex

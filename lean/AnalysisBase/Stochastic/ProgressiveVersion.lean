/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.DyadicExtension

/-! # Progressive versions of adapted processes with almost surely continuous paths

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 7.2.4 (the strong Markov
property of Itô diffusions), where `X_τ` has to be measurable for the σ-algebra of the stopping
time `τ`. Mathlib has this for progressive processes (`MeasureTheory.measurable_stoppedValue`), and
an adapted process is progressive if every path is continuous. Here only almost every path is
continuous, and the filtration is not completed.

**Proof.** The progressive version is `X'_t = lim_n X_{⌊2ⁿ t⌋ / 2ⁿ}`, set to an arbitrary constant
where the limit does not exist. For fixed `n`, the map `(t, ω) ↦ X_{⌊2ⁿ t⌋ / 2ⁿ}(ω)` on `[0, i] × Ω`
uses countably many times, all at most `i`, so it is measurable for the product of the Borel
σ-algebra and `ℱ_i`. A limit of such maps is measurable, because `E` is Polish. On a continuous
path, the dyadic times converge to `t`, so the limit is `X_t`. The value of `X'` at a stopping time
is measurable by `MeasureTheory.measurable_stoppedValue`.

## Main results

* `AnalysisBase.Stochastic.exists_isStronglyProgressive_ae_eq`: an adapted process with almost
  surely continuous paths agrees at all times, almost surely, with a progressive process.
* `AnalysisBase.Stochastic.exists_measurable_ae_eq_stoppedValue`: its value at a stopping time `τ`
  is almost surely equal to a random variable that is measurable for the σ-algebra of `τ`. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- Composing a countable family of measurable maps with a measurable index map is measurable
for the product σ-algebra. -/
private lemma measurable_prod_countable_index {S Ω E : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] [MeasurableSpace E] {Z : ℕ → Ω → E} (hZ : ∀ k, Measurable (Z k))
    {φ : S → ℕ} (hφ : Measurable φ) : Measurable fun p : S × Ω ↦ Z (φ p.1) p.2 := by
  have h : Measurable fun q : ℕ × Ω ↦ Z q.1 q.2 :=
    measurable_from_prod_countable_right fun k ↦ hZ k
  exact h.comp ((hφ.comp measurable_fst).prodMk measurable_snd)

/-- **A progressive version**: if `X` is adapted to `ℱ` and almost every path is continuous, then
there is a progressively measurable `X'` with, almost surely, `X'_t = X_t` for all `t`. The
filtration need not contain the null sets. -/
theorem exists_isStronglyProgressive_ae_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    ∃ X' : ℝ≥0 → Ω → E, IsStronglyProgressive ℱ X' ∧ ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω := by
  refine ⟨fun t ω ↦ limUnder atTop fun n : ℕ ↦ X (dyadicFloor n t) ω, ?_, ?_⟩
  · intro i
    refine @StronglyMeasurable.limUnder ℕ (Set.Iic i × Ω) E
      (Subtype.instMeasurableSpace.prod (ℱ i)) _ _ atTop _ _ _ _ (fun n ↦ ?_)
    have hm : Measurable[Subtype.instMeasurableSpace.prod (ℱ i)]
        fun p : Set.Iic i × Ω ↦
          X (min ((⌊((p.1 : ℝ≥0) * 2 ^ n)⌋₊ : ℝ≥0) / 2 ^ n) i) p.2 :=
      @measurable_prod_countable_index _ _ _ _ (ℱ i) _
        (fun k : ℕ ↦ X (min ((k : ℝ≥0) / 2 ^ n) i))
        (fun k ↦ (hX _).mono (ℱ.mono (min_le_right _ _)) le_rfl)
        (fun q : Set.Iic i ↦ ⌊((q : ℝ≥0) * 2 ^ n)⌋₊)
        (Nat.measurable_floor.comp ((measurable_id.mul_const _).comp measurable_subtype_coe))
    have heq : (fun p : Set.Iic i × Ω ↦ X (dyadicFloor n p.1) p.2) =
        fun p ↦ X (min ((⌊((p.1 : ℝ≥0) * 2 ^ n)⌋₊ : ℝ≥0) / 2 ^ n) i) p.2 := by
      funext p
      have : dyadicFloor n p.1 ≤ i := (dyadicFloor_le n p.1).trans p.1.2
      rw [dyadicFloor] at this
      rw [dyadicFloor, min_eq_left this]
    rw [heq]
    exact hm.stronglyMeasurable
  · filter_upwards [hXc] with ω hω t
    have h0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    have h2 : Tendsto (fun n : ℕ ↦ (dyadicFloor n t : ℝ)) atTop (𝓝 (t : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub h0)
        tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
      · have h : (t : ℝ) ≤ dyadicFloor n t + ((2 : ℝ) ^ n)⁻¹ := by
          exact_mod_cast le_dyadicFloor_add n t
        simp only
        linarith
      · exact_mod_cast dyadicFloor_le n t
    have h1 : Tendsto (fun n : ℕ ↦ dyadicFloor n t) atTop (𝓝 t) := NNReal.tendsto_coe.1 h2
    exact ((hω.tendsto t).comp h1).limUnder_eq

/-- **The value at a stopping time**: if `X` is adapted to `ℱ` and almost every path is continuous,
then for a stopping time `τ` the variable `X_τ` is almost surely equal to one that is measurable for
the σ-algebra `ℱ_τ` (Øksendal, Definition 7.2.3). -/
theorem exists_measurable_ae_eq_stoppedValue {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∃ ξ : Ω → E, Measurable[hτ.measurableSpace] ξ ∧ ξ =ᵐ[P] stoppedValue X τ := by
  obtain ⟨X', hprog, hae⟩ := exists_isStronglyProgressive_ae_eq hX hXc
  refine ⟨stoppedValue X' τ, measurable_stoppedValue hprog hτ, ?_⟩
  filter_upwards [hae] with ω hω
  simp [stoppedValue, hω]

end AnalysisBase.Stochastic

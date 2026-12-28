/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Optional sampling for martingales with continuous paths

Doob's optional sampling theorem for a martingale `M` indexed by `ℝ≥0` whose paths are all
continuous, under a finite measure: at a stopping time `τ ≤ T`, `M_τ = E[M_T | ℱ_τ]` almost
surely, and the process stopped at any stopping time is again a martingale. Øksendal cites the
theorem (Chapter 10, from Gihman and Skorohod) and does not prove it.

The proof approximates `τ` from above by the stopping times `min (⌈2ⁿ τ⌉ / 2ⁿ) T`, which take
countably many values, so that Mathlib's
`MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range` applies to
them. Their values of `M` converge to `M_τ` along every path, since the paths are continuous, and
in `L¹`, since conditional expectations of one integrable function are uniformly integrable.

For the stopped process and times `s ≤ t`, the values at `s` and at `t` agree on `{τ ≤ s}`. An
`ℱ_s`-measurable set inside `{s < τ}` is measurable for the σ-algebra of `min t τ`, so there the
first theorem, at `min t τ`, and the martingale property of `M` give the same integrals.

This is groundwork for the localization of the Itô integral on the class `W` (Øksendal,
Section 3.3).

## Main results

* `AnalysisBase.Stochastic.stoppedValue_ae_eq_condExp_of_continuous`
* `AnalysisBase.Stochastic.martingale_stoppedProcess_of_continuous`
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

/-! ### Dyadic approximation from above -/

/-- The dyadic approximation of `x` from above at level `n`, `⌈2ⁿ x⌉ / 2ⁿ`, capped at `T`. -/
private noncomputable def dyadicUp (n : ℕ) (T x : ℝ≥0) : ℝ≥0 :=
  min (⌈x * 2 ^ n⌉₊ / 2 ^ n) T

/-- Below the cap, the dyadic approximation from above is at least `x`. -/
private lemma le_dyadicUp {n : ℕ} {T x : ℝ≥0} (hx : x ≤ T) : x ≤ dyadicUp n T x := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos two_pos n
  refine le_min ?_ hx
  rw [le_div_iff₀ h2]
  exact Nat.le_ceil _

/-- The dyadic approximation never exceeds its cap. -/
private lemma dyadicUp_le (n : ℕ) (T x : ℝ≥0) : dyadicUp n T x ≤ T := min_le_right _ _

/-- The dyadic approximation at level `n` exceeds `x` by at most `2⁻ⁿ`. -/
private lemma dyadicUp_le_add (n : ℕ) (T x : ℝ≥0) : dyadicUp n T x ≤ x + (1 / 2) ^ n := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos two_pos n
  refine (min_le_left _ _).trans ?_
  rw [div_le_iff₀ h2, add_mul, one_div, inv_pow, inv_mul_cancel₀ h2.ne']
  exact (Nat.ceil_lt_add_one zero_le).le

/-- Below the cap, the dyadic approximations of `x` converge to `x`. -/
private lemma tendsto_dyadicUp {T x : ℝ≥0} (hx : x ≤ T) :
    Tendsto (fun n ↦ dyadicUp n T x) atTop (𝓝 x) := by
  have h : Tendsto (fun n : ℕ ↦ x + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le) (by norm_num : (1 / 2 : ℝ≥0) < 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n ↦ le_dyadicUp hx) (fun n ↦ dyadicUp_le_add n T x)

/-- For `t` below the cap, the dyadic approximation of `x` from above is at most `t` exactly when
`x` is at most the dyadic approximation `⌊2ⁿ t⌋ / 2ⁿ` of `t` from below. -/
private lemma dyadicUp_le_iff {n : ℕ} {T x t : ℝ≥0} (ht : t < T) :
    dyadicUp n T x ≤ t ↔ x ≤ ⌊t * 2 ^ n⌋₊ / 2 ^ n := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos two_pos n
  rw [dyadicUp, min_le_iff, or_iff_left (not_le.2 ht), div_le_iff₀ h2, le_div_iff₀ h2,
    ← Nat.le_floor_iff zero_le, Nat.ceil_le]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

/-- The time `τ` rounded up to the dyadic grid of level `n`, and capped at `T`. -/
private noncomputable def dyadicStop (n : ℕ) (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) :
    Ω → WithTop ℝ≥0 :=
  fun ω ↦ (dyadicUp n T (τ ω).untopA : WithTop ℝ≥0)

/-- A stopping time bounded by `T`, rounded up to a dyadic grid and capped at `T`, is a stopping
time. -/
private lemma isStoppingTime_dyadicStop {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hτT : ∀ ω, τ ω ≤ T) (n : ℕ) : IsStoppingTime ℱ (dyadicStop n T τ) := by
  intro t
  rcases le_or_gt T t with hTt | htT
  · have : {ω | dyadicStop n T τ ω ≤ t} = univ := by
      ext ω
      simp only [dyadicStop, mem_ofPred_eq, mem_univ, iff_true, WithTop.coe_le_coe]
      exact (dyadicUp_le n T _).trans hTt
    rw [this]
    exact MeasurableSet.univ
  · -- below the cap, `{dyadicStop n T τ ≤ t}` is `{τ ≤ ⌊2ⁿ t⌋ / 2ⁿ}`
    have : {ω | dyadicStop n T τ ω ≤ t} =
        {ω | τ ω ≤ ((⌊t * 2 ^ n⌋₊ / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτT ω)
      simp only [dyadicStop, mem_ofPred_eq, WithTop.coe_le_coe, dyadicUp_le_iff htT]
      exact WithTop.untopA_le_iff hne
    have hle : (⌊t * 2 ^ n⌋₊ / 2 ^ n : ℝ≥0) ≤ t := by
      rw [div_le_iff₀ (pow_pos two_pos n)]
      exact Nat.floor_le zero_le
    rw [this]
    exact ℱ.mono hle _ (hτ _)

/-- A time rounded up to a dyadic grid and capped takes countably many values. -/
private lemma countable_range_dyadicStop (n : ℕ) (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) :
    (range (dyadicStop n T τ)).Countable := by
  refine (countable_range fun k : ℕ ↦
    ((min ((k : ℝ≥0) / 2 ^ n) T : ℝ≥0) : WithTop ℝ≥0)).mono ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌈(τ ω).untopA * 2 ^ n⌉₊, rfl⟩

/-! ### Optional sampling -/

/-- Optional sampling for a martingale with continuous paths: at a stopping time `τ ≤ T`, the
value of the martingale is the conditional expectation of `M T` given the σ-algebra of `τ`. -/
theorem stoppedValue_ae_eq_condExp_of_continuous (hM : Martingale M ℱ P)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hτT : ∀ ω, τ ω ≤ T) :
    stoppedValue M τ =ᵐ[P] P[M T | hτ.measurableSpace] := by
  -- the dyadic approximations `σ n` of `τ` from above, with countable ranges
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ dyadicStop n T τ
  have hσ : ∀ n, IsStoppingTime ℱ (σ n) := fun n ↦ isStoppingTime_dyadicStop hτ hτT n
  have hσT : ∀ n ω, σ n ω ≤ T := fun n ω ↦ WithTop.coe_le_coe.2 (dyadicUp_le n T _)
  have hτσ : ∀ n, τ ≤ σ n := fun n ω ↦ by
    have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτT ω)
    exact (WithTop.untopA_le_iff hne).1 (le_dyadicUp (WithTop.untopA_le (hτT ω)))
  have hcond : ∀ n, stoppedValue M (σ n) =ᵐ[P] P[M T | (hσ n).measurableSpace] := fun n ↦
    hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hσ n) (hσT n)
      (countable_range_dyadicStop n T τ)
  -- the values at `σ n` are uniformly integrable and converge to the value at `τ` on every path
  have hUI : UniformIntegrable (fun n ↦ stoppedValue M (σ n)) 1 P :=
    ((hM.integrable T).uniformIntegrable_condExp fun n ↦ (hσ n).measurableSpace_le).ae_eq
      fun n ↦ (hcond n).symm
  have hconv : ∀ ω, Tendsto (fun n ↦ stoppedValue M (σ n) ω) atTop
      (𝓝 (stoppedValue M τ ω)) := by
    intro ω
    simp only [σ, stoppedValue, dyadicStop, WithTop.untopD_coe]
    exact ((hc ω).tendsto _).comp (tendsto_dyadicUp (WithTop.untopA_le (hτT ω)))
  have hint : Integrable (stoppedValue M τ) P := hUI.integrable_of_ae_tendsto (ae_of_all _ hconv)
  have hL1 : Tendsto (fun n ↦ eLpNorm (stoppedValue M (σ n) - stoppedValue M τ) 1 P) atTop
      (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hUI.aestronglyMeasurable
      (memLp_one_iff_integrable.2 hint) hUI.unifIntegrable (ae_of_all _ hconv)
  have hprog : IsStronglyProgressive ℱ M :=
    hM.stronglyAdapted.isStronglyProgressive_of_continuous hc
  have hmeas : Measurable[hτ.measurableSpace] (stoppedValue M τ) :=
    measurable_stoppedValue hprog hτ
  refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le (hM.integrable T)
    (fun s _ _ ↦ hint.integrableOn) ?_ hmeas.stronglyMeasurable.aestronglyMeasurable
  -- on a set of `ℱ_τ`, hence of every `ℱ_{σ n}`, pass to the limit in the integrals
  intro A hA _
  have h_eq : ∀ n, ∫ ω in A, stoppedValue M (σ n) ω ∂P = ∫ ω in A, M T ω ∂P := by
    intro n
    have hAn : MeasurableSet[(hσ n).measurableSpace] A :=
      hτ.measurableSpace_mono (hσ n) (hτσ n) A hA
    rw [setIntegral_congr_ae (hτ.measurableSpace_le A hA) ((hcond n).mono fun ω h _ ↦ h)]
    exact setIntegral_condExp (hσ n).measurableSpace_le (hM.integrable T) hAn
  have hlim := tendsto_setIntegral_of_L1' (stoppedValue M τ)
    (Eventually.of_forall fun n ↦ memLp_one_iff_integrable.1 (hUI.memLp n)) hL1 A
  exact tendsto_nhds_unique (hlim.congr h_eq) tendsto_const_nhds

/-- A martingale with continuous paths, stopped at a stopping time, is a martingale. -/
theorem martingale_stoppedProcess_of_continuous (hM : Martingale M ℱ P)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Martingale (stoppedProcess M τ) ℱ P := by
  -- the stopped process at `r` is the value of `M` at the stopping time `min r τ ≤ r`
  have hτr : ∀ r : ℝ≥0, IsStoppingTime ℱ fun ω ↦ min (r : WithTop ℝ≥0) (τ ω) :=
    fun r ↦ (isStoppingTime_const ℱ r).min hτ
  have hcond : ∀ r : ℝ≥0, stoppedProcess M τ r =ᵐ[P] P[M r | (hτr r).measurableSpace] :=
    fun r ↦ stoppedValue_ae_eq_condExp_of_continuous hM hc (hτr r) fun ω ↦ min_le_left _ _
  have hint : ∀ r, Integrable (stoppedProcess M τ r) P :=
    fun r ↦ integrable_condExp.congr (hcond r).symm
  have hadapt : StronglyAdapted ℱ (stoppedProcess M τ) := hM.stronglyAdapted.stoppedProcess hc hτ
  refine ⟨hadapt, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun A _ _ ↦ (hint s).integrableOn) ?_ (hadapt s).aestronglyMeasurable).symm
  intro A hA _
  have hτs : MeasurableSet[ℱ s] {ω | τ ω ≤ s} := hτ s
  rw [← integral_inter_add_sdiff (ℱ.le s _ hτs) (hint s).integrableOn,
    ← integral_inter_add_sdiff (ℱ.le s _ hτs) (hint t).integrableOn]
  congr 1
  · -- on `{τ ≤ s}` both values are `M` at `τ`
    refine setIntegral_congr_fun ((ℱ.le s _ hA).inter (ℱ.le s _ hτs)) fun ω hω ↦ ?_
    have h1 : τ ω ≤ s := hω.2
    have h2 : τ ω ≤ t := h1.trans (WithTop.coe_le_coe.2 hst)
    rw [stoppedProcess_eq_of_ge h1, stoppedProcess_eq_of_ge h2]
  · -- on `{s < τ}` the value at `s` is `M s`, and the set is in the σ-algebra of `min t τ`
    have hB : MeasurableSet[ℱ s] (A \ {ω | τ ω ≤ s}) := hA.diff hτs
    have hXs : ∫ ω in A \ {ω | τ ω ≤ s}, stoppedProcess M τ s ω ∂P =
        ∫ ω in A \ {ω | τ ω ≤ s}, M s ω ∂P := by
      refine setIntegral_congr_fun (ℱ.le s _ hB) fun ω hω ↦ ?_
      have h1 : (s : WithTop ℝ≥0) ≤ τ ω := (not_le.1 hω.2).le
      exact stoppedProcess_eq_of_le h1
    have hBt : MeasurableSet[(hτr t).measurableSpace] (A \ {ω | τ ω ≤ s}) := by
      refine ((hτr t).measurableSet _).2 ⟨le_iSup ℱ s _ hB, fun r ↦ ?_⟩
      rcases lt_or_ge r s with hrs | hsr
      · have : (A \ {ω | τ ω ≤ s}) ∩ {ω | min (t : WithTop ℝ≥0) (τ ω) ≤ r} = ∅ := by
          refine eq_empty_iff_forall_notMem.2 fun ω ⟨⟨_, hτω⟩, hle⟩ ↦ ?_
          have hτω' : ¬ τ ω ≤ s := hτω
          have hle' : min (t : WithTop ℝ≥0) (τ ω) ≤ r := hle
          rcases min_le_iff.1 hle' with h | h
          · exact absurd (WithTop.coe_le_coe.1 h) (not_le.2 (hrs.trans_le hst))
          · exact hτω' (h.trans (WithTop.coe_le_coe.2 hrs.le))
        rw [this]
        exact @MeasurableSet.empty _ (ℱ r)
      · exact MeasurableSet.inter (m := ℱ r) (ℱ.mono hsr _ hB) (hτr t r)
    rw [hXs, hM.setIntegral_eq hst hB,
      ← setIntegral_condExp (hτr t).measurableSpace_le (hM.integrable t) hBt]
    exact (setIntegral_congr_ae (ℱ.le s _ hB) ((hcond t).mono fun ω h _ ↦ h)).symm

end AnalysisBase.Stochastic

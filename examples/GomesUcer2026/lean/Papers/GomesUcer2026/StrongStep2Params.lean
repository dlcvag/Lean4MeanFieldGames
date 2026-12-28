/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Seq
import AnalysisBase.BoundedVariation.CylinderTimeTraces

/-!
# Step 2: the parameters `(ξ_n, τ_n)` and the sequence `υ_n`

Gomes and Üçer, `main.tex` 2262-2283 (`xi-tau-choice`, `upsilon_n.defined`).

* `Step2Params`: sequences `ξ_n ↓ 0`, `τ_n ↓ 0` with
  `|υ_t|((0,τ_n) × 𝕋) < ξ_n^{d+1}`, for a given finite signed measure `υ_t`
  (`tendsto_timeStrip_zero`), and `Step2Params.exists`;
* `upsilonTest`: the corrected mollification `υ_n` of the paper as a periodic `C¹` test,
  `υ_n = υ_{ξ_n,τ_n} + u_T - ζ̄_{ξ_n} * u_T`, and its terminal value.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains.Periodization
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Params

variable {d : ℕ}

/-- The running minimum of a sequence. -/
def runningMin (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => min (runningMin f n) (f (n + 1))

theorem runningMin_le (f : ℕ → ℝ) (n : ℕ) : runningMin f n ≤ f n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_right _ _

theorem runningMin_antitone (f : ℕ → ℝ) : Antitone (runningMin f) :=
  antitone_nat_of_succ_le fun n => min_le_left _ _

theorem runningMin_pos {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) (n : ℕ) : 0 < runningMin f n := by
  induction n with
  | zero => exact hf 0
  | succ n ih => exact lt_min ih (hf _)

/-- **The choice of `(ξ_n, τ_n)`** of `main.tex` 2262-2266 (`xi-tau-choice`): for a finite signed
measure `τ'` (the paper's `υ_t`) and `T > 0`. -/
structure Step2Params (d : ℕ) (T : ℝ) (τ' : SignedMeasure (Q d)) where
  ξ : ℕ → ℝ
  τ : ℕ → ℝ
  ξ_anti : Antitone ξ
  τ_anti : Antitone τ
  ξ_pos : ∀ n, 0 < ξ n
  ξ_lt : ∀ n, ξ n < 1 / 2
  τ_pos : ∀ n, 0 < τ n
  τ_le : ∀ n, τ n ≤ T
  ξ_tendsto : Tendsto ξ atTop (𝓝 0)
  τ_tendsto : Tendsto τ atTop (𝓝 0)
  strip : ∀ n, (τ'.variation (Prod.fst ⁻¹' Ioo 0 (τ n))).toReal < ξ n ^ (d + 1)

theorem Step2Params.nonempty {T : ℝ} (hT : 0 < T) (τ' : SignedMeasure (Q d)) :
    Nonempty (Step2Params d T τ') := by
  set ξ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4) with hξ
  have hξpos : ∀ n, 0 < ξ n := fun n => by simp only [hξ]; positivity
  have hξanti : Antitone ξ := by
    intro m n hmn
    simp only [hξ]
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hξlt : ∀ n, ξ n < 1 / 2 := by
    intro n
    simp only [hξ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hξl : Tendsto ξ atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (𝓝 0) := by
      have := h.comp (tendsto_add_atTop_nat 3)
      refine this.congr fun n => ?_
      simp only [Function.comp, Nat.cast_add]
      norm_num
      ring_nf
    exact h2
  -- the individual choices
  have hch : ∀ n, ∃ r : ℝ, 0 < r ∧ r ≤ min T (ξ n) ∧
      (τ'.variation (Prod.fst ⁻¹' Ioo 0 r)).toReal < ξ n ^ (d + 1) := by
    intro n
    have hc : (0 : ℝ) < ξ n ^ (d + 1) := pow_pos (hξpos n) _
    have h1 := (tendsto_timeStrip_zero τ').eventually (gt_mem_nhds hc)
    have h2 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), r ∈ Ioo (0 : ℝ) (min T (ξ n)) :=
      Ioo_mem_nhdsGT (lt_min hT (hξpos n))
    obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
    refine ⟨r, hr2.1, hr2.2.le, lt_of_le_of_lt ?_ hr1⟩
    exact timeStrip_mono (Ioo_subset_Ioc_self)
  choose r hr0 hrle hrs using hch
  refine ⟨⟨ξ, runningMin r, hξanti, runningMin_antitone r, hξpos, hξlt,
    runningMin_pos hr0, fun n => (runningMin_le r n).trans ((hrle n).trans (min_le_left _ _)),
    hξl, ?_, fun n => ?_⟩⟩
  · refine squeeze_zero (fun n => (runningMin_pos hr0 n).le) (fun n => ?_) hξl
    exact (runningMin_le r n).trans ((hrle n).trans (min_le_right _ _))
  · refine lt_of_le_of_lt ?_ (hrs n)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (preimage_mono ?_))
    exact Ioo_subset_Ioo_right (runningMin_le r n)

end Params

end

end Papers.GomesUcer2026

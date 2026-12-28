/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Hölder's inequality for finitely many functions

For finitely many functions `f i` and exponents `p i`, `r` in `[0, ∞]` with
`∑ i, (p i)⁻¹ = r⁻¹`, the `Lʳ` seminorm of the pointwise product is at most the product of the
`L^(p i)` seminorms.

The statement follows `multilinear_holder_eLpNorm` of `LpSpaces/LpSpaces/MultilinearHolder.lean`
(Diogo Gomes, Apache 2.0, commit `4bdceb6`, 2026-04-26, line 90), generalized to an arbitrary
measure, a normed field of values and `∑ (p i)⁻¹ = r⁻¹`. The proof is new: induction on the index
set from Mathlib's two-function Hölder inequality `eLpNorm_smul_le_mul_eLpNorm`. No code was copied.

## Main results

* `AnalysisBase.Lp.eLpNorm_finset_prod_le`: the inequality for a `Finset` of indices.
* `AnalysisBase.Lp.eLpNorm_prod_le`: the same for a finite index type.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

variable {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [NormedField 𝕜]

/-- **Multilinear Hölder inequality** (source: `LpSpaces/MultilinearHolder.lean`,
`multilinear_holder_eLpNorm`, line 90, generalized): for a finite set `s` of indices, exponents
with `∑ i ∈ s, (p i)⁻¹ = r⁻¹`, and almost everywhere strongly measurable `f i`,
`‖∏ i ∈ s, f i‖_r ≤ ∏ i ∈ s, ‖f i‖_(p i)`. For `s = ∅` this says `r = ∞` and `‖1‖_∞ ≤ 1`. -/
theorem eLpNorm_finset_prod_le (s : Finset ι) (p : ι → ℝ≥0∞) (f : ι → α → 𝕜)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) {r : ℝ≥0∞}
    (hp : ∑ i ∈ s, (p i)⁻¹ = r⁻¹) :
    eLpNorm (fun x => ∏ i ∈ s, f i x) r μ ≤ ∏ i ∈ s, eLpNorm (f i) (p i) μ := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    have hr : r = ∞ := by simpa using hp.symm
    subst hr
    simp only [Finset.prod_empty]
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    have := eLpNormEssSup_le_of_ae_bound (μ := μ) (f := fun _ : α => (1 : 𝕜)) (C := 1)
      (Filter.Eventually.of_forall fun _ => by simp)
    simpa using this
  | insert a s ha ih =>
    have hfa : AEStronglyMeasurable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AEStronglyMeasurable (f i) μ := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha] at hp
    set t : ℝ≥0∞ := (∑ i ∈ s, (p i)⁻¹)⁻¹ with ht
    have hpr : (p a)⁻¹ + t⁻¹ = r⁻¹ := by rw [ht, inv_inv]; exact hp
    have : ENNReal.HolderTriple (p a) t r := ⟨hpr⟩
    have hprod : AEStronglyMeasurable (fun x => ∏ i ∈ s, f i x) μ := by
      have := Finset.aestronglyMeasurable_prod s hfs
      simpa [Finset.prod_fn] using this
    have h1 : eLpNorm (fun x => f a x * ∏ i ∈ s, f i x) r μ ≤
        eLpNorm (f a) (p a) μ * eLpNorm (fun x => ∏ i ∈ s, f i x) t μ :=
      eLpNorm_smul_le_mul_eLpNorm (p := p a) (q := t) (r := r) hfa hprod
    have h2 : eLpNorm (fun x => ∏ i ∈ s, f i x) t μ ≤ ∏ i ∈ s, eLpNorm (f i) (p i) μ :=
      ih hfs (by rw [ht, inv_inv])
    calc eLpNorm (fun x => ∏ i ∈ insert a s, f i x) r μ
        = eLpNorm (fun x => f a x * ∏ i ∈ s, f i x) r μ := by
          simp only [Finset.prod_insert ha]
      _ ≤ eLpNorm (f a) (p a) μ * eLpNorm (fun x => ∏ i ∈ s, f i x) t μ := h1
      _ ≤ eLpNorm (f a) (p a) μ * ∏ i ∈ s, eLpNorm (f i) (p i) μ := by gcongr
      _ = ∏ i ∈ insert a s, eLpNorm (f i) (p i) μ := by rw [Finset.prod_insert ha]

/-- **Multilinear Hölder inequality** for a finite index type (same source as
`eLpNorm_finset_prod_le`): if `∑ i, (p i)⁻¹ = r⁻¹` then `‖∏ i, f i‖_r ≤ ∏ i, ‖f i‖_(p i)`. -/
theorem eLpNorm_prod_le [Fintype ι] (p : ι → ℝ≥0∞) (f : ι → α → 𝕜)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) {r : ℝ≥0∞} (hp : ∑ i, (p i)⁻¹ = r⁻¹) :
    eLpNorm (fun x => ∏ i, f i x) r μ ≤ ∏ i, eLpNorm (f i) (p i) μ :=
  eLpNorm_finset_prod_le Finset.univ p f (fun i _ => hf i) hp

end AnalysisBase.Lp

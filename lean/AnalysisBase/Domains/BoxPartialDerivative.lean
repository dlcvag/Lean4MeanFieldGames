/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# One-coordinate fundamental theorem of calculus on a box

The divergence theorem of Mathlib (`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`)
needs a field differentiable in *all* variables. In the construction of a flux for the continuity
equation with merely continuous boundary data, only the normal derivative of the normal component
exists. This file gives the statement that needs only that:

* `integral_Icc_eq_integral_slice`: Fubini along the coordinate `i` for a box
  `Icc a b ⊆ ℝ^{n+1}`, with the slices `s ↦ F (i.insertNth s y)`;
* `integral_Icc_partial`: if `F` is continuous on `Icc a b`, `D` is continuous on `Icc a b`, and
  `s ↦ F (update x i s)` has derivative `D x` at `x i` for every `x` in the open box, then
  `∫_{Icc a b} D = ∫_{x_i = b_i} F - ∫_{x_i = a_i} F` (face integrals as slice integrals, in the
  form of `integral_faceMeasure`).
-/

open MeasureTheory Set Function

namespace AnalysisBase.Domains

/-- **Fubini along coordinate `i`.** -/
theorem integral_Icc_eq_integral_slice {n : ℕ} {a b : Fin (n + 1) → ℝ} (i : Fin (n + 1))
    {F : (Fin (n + 1) → ℝ) → ℝ} (hF : ContinuousOn F (Icc a b)) :
    ∫ x in Icc a b, F x =
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ∫ s in Icc (a i) (b i), F (i.insertNth s y) := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i with he
  set S := Icc (a i) (b i) ×ˢ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) with hS
  let g : ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun z => i.insertNth z.1 z.2
  have hgc : Continuous g := Continuous.finInsertNth (A := fun _ => ℝ) i continuous_fst
    continuous_snd
  have hge : ∀ x, g (e x) = x := fun x => by
    simp [g, he]
  have hpre : e ⁻¹' S = Icc a b := by
    ext x
    simp only [he, hS, mem_preimage, mem_prod, mem_Icc, MeasurableEquiv.piFinSuccAbove_apply,
      Pi.le_def, Function.comp_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rcases i.eq_self_or_eq_succAbove k with rfl | ⟨l, rfl⟩
        · exact h1
        · exact h3 l
      · rcases i.eq_self_or_eq_succAbove k with rfl | ⟨l, rfl⟩
        · exact h2
        · exact h4 l
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1 i, h2 i⟩, fun l => h1 _, fun l => h2 _⟩
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hmapsto : ∀ z ∈ S, g z ∈ Icc a b := by
    intro z hz
    rw [← hpre]
    have : e (g z) = z := by
      have := e.apply_symm_apply z
      simp [g, he]
    simpa [this] using hz
  have hcont : ContinuousOn (fun z => F (g z)) S := hF.comp hgc.continuousOn hmapsto
  have hint : IntegrableOn (fun z => F (g z)) S volume := hcont.integrableOn_compact hSc
  have h1 : ∫ x in Icc a b, F x = ∫ z in S, F (g z) := by
    rw [← hpre]
    have := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun z => F (g z)) S
    simpa [hge] using this
  have hint' : Integrable (fun z => F (g z))
      ((volume.restrict (Icc (a i) (b i))).prod
        (volume.restrict (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)))) := by
    rw [Measure.prod_restrict]
    rw [Measure.volume_eq_prod] at hint
    exact hint
  rw [h1, hS, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [integral_prod_symm _ hint']

/-- **Fundamental theorem of calculus in one coordinate on a box.** If `F` and `D` are continuous
on `Icc a b` and, for every `y` in the open box of the other coordinates and every `s ∈ (a_i, b_i)`,
`s' ↦ F (insertNth s' y)` has derivative `D (insertNth s y)` at `s`, then
`∫_{Icc a b} D = ∫_{x_i = b_i} F - ∫_{x_i = a_i} F`, the face integrals being written as slice
integrals as in `integral_faceMeasure`. No differentiability in the other coordinates is
needed. -/
theorem integral_Icc_partial {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (i : Fin (n + 1))
    {F D : (Fin (n + 1) → ℝ) → ℝ} (hF : ContinuousOn F (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hder : ∀ y ∈ pi univ (fun k => Ioo ((a ∘ i.succAbove) k) ((b ∘ i.succAbove) k)),
      ∀ s ∈ Ioo (a i) (b i),
        HasDerivAt (fun s' => F (i.insertNth s' y)) (D (i.insertNth s y)) s) :
    ∫ x in Icc a b, D x =
      (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) y)) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) y) := by
  have hmem : ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), ∀ s ∈ Icc (a i) (b i),
      i.insertNth s y ∈ Icc a b := by
    intro y hy s hs
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rcases i.eq_self_or_eq_succAbove k with rfl | ⟨l, rfl⟩
      · simpa using hs.1
      · simpa using hy.1 l
    · rcases i.eq_self_or_eq_succAbove k with rfl | ⟨l, rfl⟩
      · simpa using hs.2
      · simpa using hy.2 l
  have hcI : ∀ y : Fin n → ℝ,
      Continuous (fun s : ℝ => (i.insertNth s y : Fin (n + 1) → ℝ)) := fun y =>
    Continuous.finInsertNth (A := fun _ => ℝ) i (f := fun s : ℝ => s) (g := fun _ : ℝ => y)
      continuous_id continuous_const
  have hFc : ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ContinuousOn (fun s => F (i.insertNth s y)) (Icc (a i) (b i)) := fun y hy =>
    hF.comp (hcI y).continuousOn (fun s hs => hmem y hy s hs)
  have hDc : ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ContinuousOn (fun s => D (i.insertNth s y)) (Icc (a i) (b i)) := fun y hy =>
    hD.comp (hcI y).continuousOn (fun s hs => hmem y hy s hs)
  have hinner : ∀ y ∈ pi univ (fun k => Ioo ((a ∘ i.succAbove) k) ((b ∘ i.succAbove) k)),
      ∫ s in Icc (a i) (b i), D (i.insertNth s y) =
        F (i.insertNth (b i) y) - F (i.insertNth (a i) y) := by
    intro y hy
    have hyI : y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :=
      ⟨fun k => (hy k (mem_univ k)).1.le, fun k => (hy k (mem_univ k)).2.le⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hle i)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hle i) (hFc y hyI) (hder y hy)
      ((hDc y hyI).intervalIntegrable_of_Icc (hle i))
  rw [integral_Icc_eq_integral_slice i hD]
  have hae : (pi univ fun k => Ioo ((a ∘ i.succAbove) k) ((b ∘ i.succAbove) k)) =ᵐ[volume]
      Icc (a ∘ i.succAbove) (b ∘ i.succAbove) := by
    rw [volume_pi]; exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hFI : ∀ c ∈ Icc (a i) (b i), IntegrableOn (fun y => F (i.insertNth c y))
      (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) volume := by
    intro c hc
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    exact hF.comp
      (Continuous.finInsertNth (A := fun _ => ℝ) i continuous_const continuous_id).continuousOn
      (fun y hy => hmem y hy c hc)
  rw [← integral_sub (hFI _ ⟨hle i, le_rfl⟩) (hFI _ ⟨le_rfl, hle i⟩),
    ← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
  exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) hinner

end AnalysisBase.Domains

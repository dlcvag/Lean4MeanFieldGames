/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.KolmogorovRieszInnerProduct

/-!
# Kolmogorov–Riesz compactness on a space-time product `ℝ × E`

`exists_subseq_tendsto_eLpNorm_of_translation` is stated on a finite-dimensional real inner product
space. The space-time product `ℝ × E` carries the sup norm, so we transport the statement through
the `L²` product `WithLp 2 (ℝ × E)`.

* `exists_subseq_tendsto_eLpNorm_prod`: a sequence in `L^p(ℝ × E)`, `1 ≤ p < ∞`, that is bounded,
  supported in a fixed bounded set and uniformly continuous under space-time translations has a
  subsequence converging in `L^p`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.TimeSpaces

noncomputable section

section KR

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Kolmogorov–Riesz on `ℝ × E`.** Let `1 ≤ p < ∞` and let `f n ∈ L^p(volume.prod μ)` be bounded
in `L^p`, vanish outside `{|t| ≤ R, ‖x‖ ≤ R}` and be uniformly continuous under translations in
`(t, x)`. Then a subsequence converges in `L^p`. -/
theorem exists_subseq_tendsto_eLpNorm_prod (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {R : ℝ} {f : ℕ → ℝ × E → ℝ}
    (hf : ∀ n, MemLp (f n) p ((volume : Measure ℝ).prod μ))
    (hsupp : ∀ n (z : ℝ × E), R < |z.1| ∨ R < ‖z.2‖ → f n z = 0)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hb : ∀ n, eLpNorm (f n) p ((volume : Measure ℝ).prod μ) ≤ K)
    (htr : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (h : ℝ) (w : E), |h| < δ → ‖w‖ < δ → ∀ n,
      eLpNorm (fun z : ℝ × E => f n (z.1 + h, z.2 + w) - f n z) p
        ((volume : Measure ℝ).prod μ) < ENNReal.ofReal ε) :
    ∃ (φ : ℕ → ℕ) (g : ℝ × E → ℝ), StrictMono φ ∧ MemLp g p ((volume : Measure ℝ).prod μ) ∧
      Tendsto (fun k => eLpNorm (f (φ k) - g) p ((volume : Measure ℝ).prod μ)) atTop (𝓝 0) := by
  set lam : Measure (ℝ × E) := (volume : Measure ℝ).prod μ with hlam
  set e : ℝ × E ≃ᵐ WithLp 2 (ℝ × E) := MeasurableEquiv.toLp 2 (ℝ × E) with he
  set ν : Measure (WithLp 2 (ℝ × E)) := Measure.map e lam with hν
  have hmp : MeasurePreserving e lam ν := e.measurable.measurePreserving lam
  have hmps : MeasurePreserving e.symm ν lam := hmp.symm e
  have hHaar : ν.IsAddHaarMeasure := by
    have := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.isAddHaarMeasure_map lam
    exact this
  set f' : ℕ → WithLp 2 (ℝ × E) → ℝ := fun n x => f n x.ofLp with hf'
  have hf'e : ∀ n, f' n ∘ e = f n := fun n => by
    funext z; simp [hf', he]
  have hnorm : ∀ g : ℝ × E → ℝ, AEStronglyMeasurable g lam →
      eLpNorm (fun x : WithLp 2 (ℝ × E) => g x.ofLp) p ν = eLpNorm g p lam := by
    intro g hg
    have : AEStronglyMeasurable (fun x : WithLp 2 (ℝ × E) => g x.ofLp) ν :=
      hg.comp_measurePreserving hmps
    rw [hν, eLpNorm_map_measure (by simpa [hν] using this) e.measurable.aemeasurable]
    congr 1
  have hf'm : ∀ n, MemLp (f' n) p ν := fun n => by
    exact (hf n).comp_measurePreserving hmps
  have hnorm_le : ∀ x : WithLp 2 (ℝ × E), ‖x‖ ≤ |x.ofLp.1| + ‖x.ofLp.2‖ := by
    intro x
    rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : ‖x.fst‖ = |x.ofLp.1| := Real.norm_eq_abs _
    have h2 : ‖x.snd‖ = ‖x.ofLp.2‖ := rfl
    rw [h1, h2]
    nlinarith [abs_nonneg x.ofLp.1, norm_nonneg x.ofLp.2]
  have hfst : ∀ x : WithLp 2 (ℝ × E), |x.ofLp.1| ≤ ‖x‖ := fun x => by
    have := WithLp.norm_fst_le ℝ x
    rwa [← Real.norm_eq_abs]
  have hsnd : ∀ x : WithLp 2 (ℝ × E), ‖x.ofLp.2‖ ≤ ‖x‖ := fun x => by
    exact WithLp.norm_snd_le ℝ x
  have hsupp' : ∀ n (x : WithLp 2 (ℝ × E)), R + R < ‖x‖ → f' n x = 0 := by
    intro n x hx
    refine hsupp n _ ?_
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    linarith [hnorm_le x, hcon.1, hcon.2]
  have hb' : ∀ n, eLpNorm (f' n) p ν ≤ K := fun n => by
    rw [hf', hnorm _ (hf n).aestronglyMeasurable]; exact hb n
  have htr' : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v : WithLp 2 (ℝ × E), ‖v‖ < δ → ∀ n,
      eLpNorm (fun x => f' n (x + v) - f' n x) p ν < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := htr ε hε
    refine ⟨δ, hδ, fun v hv n => ?_⟩
    have h1 := hδ' v.ofLp.1 v.ofLp.2 ((hfst v).trans_lt hv) ((hsnd v).trans_lt hv) n
    have hmeas : AEStronglyMeasurable
        (fun z : ℝ × E => f n (z.1 + v.ofLp.1, z.2 + v.ofLp.2) - f n z) lam := by
      have h2 : MeasurePreserving (fun z : ℝ × E => (z.1 + v.ofLp.1, z.2 + v.ofLp.2)) lam lam := by
        have := (measurePreserving_add_right (volume : Measure ℝ) v.ofLp.1).prod
          (measurePreserving_add_right μ v.ofLp.2)
        exact this
      exact ((hf n).aestronglyMeasurable.comp_measurePreserving h2).sub (hf n).aestronglyMeasurable
    rw [← hnorm _ hmeas] at h1
    convert h1 using 2
    funext x
    simp only [hf']
    rfl
  obtain ⟨φ, g', hφ, hg', hlim⟩ := AnalysisBase.Lp.exists_subseq_tendsto_eLpNorm_of_translation ν
    hp hpt (R := R + R) hf'm hsupp' hK hb' htr'
  refine ⟨φ, fun z => g' (e z), hφ, hg'.comp_measurePreserving hmp, ?_⟩
  refine hlim.congr fun k => ?_
  have hmeas : AEStronglyMeasurable (fun x : WithLp 2 (ℝ × E) => f' (φ k) x - g' x) ν :=
    (hf'm _).aestronglyMeasurable.sub hg'.aestronglyMeasurable
  have h := eLpNorm_map_measure (p := p) (f := e) (μ := lam)
    (g := fun x : WithLp 2 (ℝ × E) => f' (φ k) x - g' x) hmeas e.measurable.aemeasurable
  rw [← hν] at h
  change eLpNorm (fun x => f' (φ k) x - g' x) p ν = _
  rw [h]
  congr 1

end KR

end

end AnalysisBase.TimeSpaces

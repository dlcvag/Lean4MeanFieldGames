/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: BV traces on a rectangle as limits of strip averages, and their order

Targets from `AnalysisBase.BoundedVariation.RectangleTraceSlices`: the boundary traces given by a
Gauss–Green formula on an open rectangle `(a, b) × (c, d)` are the `L¹` limits of averages over
thin strips along the sides, and inherit one-sided bounds by continuous functions near a side.
Used in Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*
(`almadehRankingMeanFieldPlanning2026`). Each statement is the proved one, with `sorry` for its
proof.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- **BV traces as `L¹` limits of strip averages** (Theorem 3.5, `thm:Gauss--Green-bv`, `main.tex`
lines 910–920 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*): if
`f ∈ L¹(Ω)` on `Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`), `μ_t, μ_x` vanish outside `Ω`, and
`f_a, f_b ∈ L¹(Ioo c d)` and `f_c, f_d ∈ L¹(Ioo a b)` satisfy the Gauss–Green identities against
all `ζ ∈ C¹(ℝ × ℝ)`, then on each of the four sides the strip averages of thickness `h` converge
in `L¹` to the corresponding trace as `h → 0⁺`. -/
theorem rectangle_bv_traces_tendsto_strip_averages {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} {μ_t μ_x : SignedMeasure (ℝ × ℝ)} {f_a f_b f_c f_d : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hfa : IntegrableOn f_a (Ioo c d) volume) (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hfc : IntegrableOn f_c (Ioo a b) volume) (hfd : IntegrableOn f_d (Ioo a b) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) :
    Tendsto (fun h : ℝ => eLpNorm (fun x => (1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x)
      1 (volume.restrict (Ioo c d))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => eLpNorm (fun x => (1 / h) * (∫ t in b - h..b, f (t, x)) - f_b x)
      1 (volume.restrict (Ioo c d))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => eLpNorm (fun t => (1 / h) * (∫ x in c..c + h, f (t, x)) - f_c t)
      1 (volume.restrict (Ioo a b))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => eLpNorm (fun t => (1 / h) * (∫ x in d - h..d, f (t, x)) - f_d t)
      1 (volume.restrict (Ioo a b))) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- **Lower-bound order preservation for BV traces on a rectangle** (Proposition 3.21,
`lem:temporal_trace`, `main.tex` lines 1318–1332, specifically line 1330 of Almadeh, Bakaryan,
Gomes and Üçer, *Ranking Mean-Field Planning Games*): if `f ∈ L¹(Ω)` on `Ω = Ioo a b ×ˢ Ioo c d`
(`a < b`, `c < d`) has derivative signed measures `μ_t, μ_x` vanishing outside `Ω` and traces
`f_a, f_b, f_c, f_d` satisfying the Gauss–Green identities, `g` is continuous on the closed
rectangle `Icc a b ×ˢ Icc c d`, and `g ≤ f` almost everywhere in a strip of positive thickness next
to any of the four sides, then `g ≤ trace` almost everywhere on that side. -/
theorem rectangle_bv_traces_ge_of_ae_ge_near_sides {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f g : ℝ × ℝ → ℝ} {μ_t μ_x : SignedMeasure (ℝ × ℝ)} {f_a f_b f_c f_d : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hfa : IntegrableOn f_a (Ioo c d) volume) (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hfc : IntegrableOn f_c (Ioo a b) volume) (hfd : IntegrableOn f_d (Ioo a b) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) :
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a (min b (a + δ)) ×ˢ Ioo c d), g z ≤ f z) →
      ∀ᵐ x ∂volume.restrict (Ioo c d), g (a, x) ≤ f_a x) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo (max a (b - δ)) b ×ˢ Ioo c d), g z ≤ f z) →
      ∀ᵐ x ∂volume.restrict (Ioo c d), g (b, x) ≤ f_b x) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Ioo c (min d (c + δ))), g z ≤ f z) →
      ∀ᵐ t ∂volume.restrict (Ioo a b), g (t, c) ≤ f_c t) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Ioo (max c (d - δ)) d), g z ≤ f z) →
      ∀ᵐ t ∂volume.restrict (Ioo a b), g (t, d) ≤ f_d t) := by
  sorry

/-- **Upper-bound order preservation for BV traces on a rectangle** (Proposition 3.21,
`lem:temporal_trace`, `main.tex` lines 1318–1332, specifically line 1331 of Almadeh, Bakaryan,
Gomes and Üçer, *Ranking Mean-Field Planning Games*): symmetric counterpart of
`rectangle_bv_traces_ge_of_ae_ge_near_sides` showing that `f ≤ g` almost everywhere in a strip
next to a side implies `trace ≤ g` almost everywhere on that side. -/
theorem rectangle_bv_traces_le_of_ae_le_near_sides {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f g : ℝ × ℝ → ℝ} {μ_t μ_x : SignedMeasure (ℝ × ℝ)} {f_a f_b f_c f_d : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hfa : IntegrableOn f_a (Ioo c d) volume) (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hfc : IntegrableOn f_c (Ioo a b) volume) (hfd : IntegrableOn f_d (Ioo a b) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) :
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a (min b (a + δ)) ×ˢ Ioo c d), f z ≤ g z) →
      ∀ᵐ x ∂volume.restrict (Ioo c d), f_a x ≤ g (a, x)) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo (max a (b - δ)) b ×ˢ Ioo c d), f z ≤ g z) →
      ∀ᵐ x ∂volume.restrict (Ioo c d), f_b x ≤ g (b, x)) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Ioo c (min d (c + δ))), f z ≤ g z) →
      ∀ᵐ t ∂volume.restrict (Ioo a b), f_c t ≤ g (t, c)) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Ioo (max c (d - δ)) d), f z ≤ g z) →
      ∀ᵐ t ∂volume.restrict (Ioo a b), f_d t ≤ g (t, d)) := by
  sorry

end AnalysisBase.BoundedVariation

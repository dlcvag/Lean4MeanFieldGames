/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Challenge: traces and the Gauss–Green formula for BV functions on a rectangle

Targets from `AnalysisBase.BoundedVariation.RectangleTrace`: existence and uniqueness of the
boundary traces of a function of bounded variation on an open rectangle `(a, b) × (c, d)`, with
the Gauss–Green formula, and their identification for `C¹` functions (Theorem 3.5 of Almadeh,
Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*,
`almadehRankingMeanFieldPlanning2026`). Each statement is the proved one, with `sorry` for its
proof.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- **Existence of BV traces and the Gauss–Green formula on a planar rectangle** (Theorem 3.5,
`thm:Gauss--Green-bv`, `main.tex` lines 910–920, and Definition 3.6, lines 924–927 of Almadeh,
Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*): for `f` in `MemBV` on an open
rectangle `Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`) with derivative signed measures `μ_t, μ_x`
vanishing outside `Ω`, there exist integrable traces `f_a, f_b ∈ L¹(Ioo c d)` and
`f_c, f_d ∈ L¹(Ioo a b)` such that for every `ζ : ℝ × ℝ → ℝ` of class `C¹`, all bulk, measure,
and boundary integrands are integrable and the two coordinate Gauss–Green identities hold.
Where the paper cites Evans and Gariepy for general bounded Lipschitz domains, on a rectangle the
four sides are flat coordinate segments and the traces are constructed directly as `L¹` limits of
strip averages. -/
theorem exists_rectangle_bv_traces {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ}
    (hf : MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f (x 0, x 1)))
    {μ_t μ_x : SignedMeasure (ℝ × ℝ)}
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hμ_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart)) :
    ∃ f_a f_b f_c f_d : ℝ → ℝ,
      IntegrableOn f_a (Ioo c d) volume ∧
      IntegrableOn f_b (Ioo c d) volume ∧
      IntegrableOn f_c (Ioo a b) volume ∧
      IntegrableOn f_d (Ioo a b) volume ∧
      ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
        IntegrableOn (fun z => f z * fderiv ℝ ζ z (1, 0)) (Ioo a b ×ˢ Ioo c d) volume ∧
        IntegrableOn (fun z => f z * fderiv ℝ ζ z (0, 1)) (Ioo a b ×ˢ Ioo c d) volume ∧
        Integrable ζ μ_t.toJordanDecomposition.posPart ∧
        Integrable ζ μ_t.toJordanDecomposition.negPart ∧
        Integrable ζ μ_x.toJordanDecomposition.posPart ∧
        Integrable ζ μ_x.toJordanDecomposition.negPart ∧
        IntervalIntegrable (fun x => f_b x * ζ (b, x) - f_a x * ζ (a, x)) volume c d ∧
        IntervalIntegrable (fun t => f_d t * ζ (t, d) - f_c t * ζ (t, c)) volume a b ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
          -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
            ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
          -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
            ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c)) := by
  sorry

/-- **Uniqueness of BV traces on a planar rectangle** (Theorem 3.5, `thm:Gauss--Green-bv`,
`main.tex` lines 910–920 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning
Games*): two quadruples of integrable boundary functions on the four sides of
`Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`) satisfying the Gauss–Green identities for the same
`f, μ_t, μ_x` against all `ζ ∈ C¹(ℝ × ℝ)` agree almost everywhere on each side. -/
theorem rectangle_bv_traces_unique {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} {μ_t μ_x : SignedMeasure (ℝ × ℝ)}
    {f_a f_b f_c f_d f_a' f_b' f_c' f_d' : ℝ → ℝ}
    (hfa : IntegrableOn f_a (Ioo c d) volume) (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hfc : IntegrableOn f_c (Ioo a b) volume) (hfd : IntegrableOn f_d (Ioo a b) volume)
    (hfa' : IntegrableOn f_a' (Ioo c d) volume) (hfb' : IntegrableOn f_b' (Ioo c d) volume)
    (hfc' : IntegrableOn f_c' (Ioo a b) volume) (hfd' : IntegrableOn f_d' (Ioo a b) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c)))
    (hgreen' : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b' x * ζ (b, x) - f_a' x * ζ (a, x)) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d' t * ζ (t, d) - f_c' t * ζ (t, c))) :
    f_a =ᵐ[volume.restrict (Ioo c d)] f_a' ∧
    f_b =ᵐ[volume.restrict (Ioo c d)] f_b' ∧
    f_c =ᵐ[volume.restrict (Ioo a b)] f_c' ∧
    f_d =ᵐ[volume.restrict (Ioo a b)] f_d' := by
  sorry

/-- **Traces of a `C¹` function on a closed rectangle** (Theorem 3.5, `thm:Gauss--Green-bv`,
`main.tex` lines 910–920 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning
Games*): if `f : ℝ × ℝ → ℝ` is of class `C¹` on the closed rectangle `Icc a b ×ˢ Icc c d`
(`a < b`, `c < d`), then `f` belongs to `MemBV` on `Ω = Ioo a b ×ˢ Ioo c d`, its derivative
measures are `(volume.restrict Ω).withDensityᵥ f_t` and `(volume.restrict Ω).withDensityᵥ f_x`,
it satisfies the Gauss–Green identities with its classical boundary values, and any traces
`(f_a, f_b, f_c, f_d)` satisfying the Gauss–Green identities for `f` with derivative measures
vanishing outside `Ω` agree almost everywhere with those boundary values. -/
theorem rectangle_bv_traces_of_contDiffOn {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d)) :
    let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
    let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
    let f_t : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ f K z (1, 0)
    let f_x : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ f K z (0, 1)
    let μ_t₀ : SignedMeasure (ℝ × ℝ) := (volume.restrict Ω).withDensityᵥ f_t
    let μ_x₀ : SignedMeasure (ℝ × ℝ) := (volume.restrict Ω).withDensityᵥ f_x
    MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' Ω) (fun x => f (x 0, x 1)) ∧
    (∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ω, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t₀.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t₀.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f (b, x) * ζ (b, x) - f (a, x) * ζ (a, x)) ∧
      (∫ z in Ω, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x₀.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x₀.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f (t, d) * ζ (t, d) - f (t, c) * ζ (t, c))) ∧
    ∀ (μ_t μ_x : SignedMeasure (ℝ × ℝ)) (f_a f_b f_c f_d : ℝ → ℝ),
      (∀ A, MeasurableSet A → Disjoint A Ω → μ_t A = 0 ∧ μ_x A = 0) →
      IntegrableOn f_a (Ioo c d) volume → IntegrableOn f_b (Ioo c d) volume →
      IntegrableOn f_c (Ioo a b) volume → IntegrableOn f_d (Ioo a b) volume →
      (∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
        (∫ z in Ω, f z * fderiv ℝ ζ z (1, 0)) =
          -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
            ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
        (∫ z in Ω, f z * fderiv ℝ ζ z (0, 1)) =
          -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
            ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) →
      f_a =ᵐ[volume.restrict (Ioo c d)] (fun x => f (a, x)) ∧
      f_b =ᵐ[volume.restrict (Ioo c d)] (fun x => f (b, x)) ∧
      f_c =ᵐ[volume.restrict (Ioo a b)] (fun t => f (t, c)) ∧
      f_d =ᵐ[volume.restrict (Ioo a b)] (fun t => f (t, d)) := by
  sorry

end AnalysisBase.BoundedVariation

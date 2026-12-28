/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Interface.Sobolev.WholeSpace
import AnalysisBase.Interface.Sobolev.Morrey
import AnalysisBase.Sobolev.LipschitzExtension
import AnalysisBase.Sobolev.LipschitzPoincareEmbedding

/-!
# Morrey's inequality on bounded Lipschitz domains

For a bounded open `Ω ⊆ ℝ^(n+1)` with Lipschitz boundary and `n + 1 < p ≤ ∞`, every
`u ∈ W^{1,p}(Ω)` has a representative `f`, defined on the whole space, which is bounded and
Hölder continuous with exponent `1 - (n + 1) / p`, with constants controlled by `‖u‖_{W^{1,p}(Ω)}`
(`exists_holder_ae_eq_value_of_hasLipschitzBoundary`; Evans, *Partial Differential Equations*,
2nd ed., §5.6.2, Theorems 4–6).

The proof extends `u` to the whole space with the extension operator of
`AnalysisBase.Sobolev.LipschitzExtension` and applies the whole-space results of TauCeti: Morrey's
embedding `morreyEmbedding` for `p < ∞`, and the local Morrey estimate for the precise
representative (`w1p_exists_dist_preciseRepresentative_le`) for `p = ∞`.

## Main declarations

* `exists_holder_ae_eq_value_of_hasLipschitzBoundary`: Morrey's inequality on `Ω`.
* `exists_eLpNorm_top_le_of_hasLipschitzBoundary`: the embedding `W^{1,p}(Ω) ⊆ L^∞(Ω)`, for
  `p > n + 1`, and for every `p` when `n = 0`.
-/

open MeasureTheory TopologicalSpace Metric Module
open TauCeti.MeasureTheory (preciseRepresentative)
open scoped ENNReal NNReal Distributions
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-! ### Whole-space Morrey inequality -/

/-- The Hölder exponent `1 - m / p'` in `ℝ≥0`, as the `toNNReal` of the extended-real one. -/
private theorem toNNReal_one_sub_div_eq (m : ℕ) (p' : ℝ≥0) (hp : (m : ℝ≥0) < p') :
    ((1 : ℝ≥0∞) - (m : ℝ≥0∞) / (p' : ℝ≥0∞)).toNNReal = 1 - (m : ℝ≥0) / p' := by
  have hp0 : p' ≠ 0 := (zero_le.trans_lt hp).ne'
  have h : (m : ℝ≥0∞) / (p' : ℝ≥0∞) = ((m / p' : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div hp0, ENNReal.coe_natCast]
  rw [h, ← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.toNNReal_coe]

/-- A continuous function bounded almost everywhere by `M` is bounded by `M` everywhere. -/
private theorem abs_le_of_continuous_of_ae_le {f : Ambient (n + 1) → ℝ} (hf : Continuous f)
    {M : ℝ} (h : ∀ᵐ x ∂(volume : Measure (Ambient (n + 1))), |f x| ≤ M) (x : Ambient (n + 1)) :
    |f x| ≤ M := by
  by_contra hx
  rw [not_le] at hx
  have hopen : IsOpen {y : Ambient (n + 1) | M < |f y|} :=
    isOpen_lt continuous_const hf.abs
  have hpos := hopen.measure_pos (volume : Measure (Ambient (n + 1))) ⟨x, hx⟩
  have h0 : (volume : Measure (Ambient (n + 1))) {y | M < |f y|} = 0 := by
    simpa only [not_le] using ae_iff.1 h
  exact hpos.ne' h0

set_option maxHeartbeats 1000000 in
-- the statement involves large instance unification problems
/-- Whole-space Morrey inequality for finite `p > n + 1`, from `morreyEmbedding`. -/
private theorem exists_holder_wholeSpace_of_ne_top {p' : ℝ≥0} [Fact (1 ≤ (p' : ℝ≥0∞))]
    (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p') :
    ∃ C : ℝ≥0, ∀ w : W1p volume (⊤ : Opens (Ambient (n + 1))) (p' : ℝ≥0∞),
      ∃ f : Ambient (n + 1) → ℝ,
        (TauCeti.W1p.value w : Ambient (n + 1) → ℝ)
            =ᵐ[volume.restrict ((⊤ : Opens (Ambient (n + 1))) : Set (Ambient (n + 1)))] f ∧
          (∀ x, |f x| ≤ C * ‖w‖) ∧
          ∀ x y, |f x - f y| ≤ C * ‖w‖ * dist x y ^
            ((((1 : ℝ≥0∞) - ((n + 1 : ℕ) : ℝ≥0∞) / (p' : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ) := by
  have hfr : finrank ℝ (Ambient (n + 1)) = n + 1 := finrank_euclideanSpace_fin
  have hp1 : (finrank ℝ (Ambient (n + 1)) : ℝ≥0) < p' := by
    rw [hfr]; exact_mod_cast hp
  have hp2 : ((n + 1 : ℕ) : ℝ≥0) < p' := by exact_mod_cast hp
  refine ⟨‖morreyEmbedding (mu := (volume : Measure (Ambient (n + 1)))) hp1‖₊,
    fun w => ⟨morreyEmbedding (mu := (volume : Measure (Ambient (n + 1))))
      hp1 w, ?_, ?_, ?_⟩⟩
  · simpa only [Opens.coe_top, Measure.restrict_univ] using
      value_ae_eq_morreyEmbedding hp1 w
  · have hle := (morreyEmbedding (mu := (volume : Measure (Ambient (n + 1))))
      hp1).le_opNorm w
    intro x
    have h1 : ‖(morreyEmbedding (mu := (volume : Measure (Ambient (n + 1))))
        hp1 w).toBoundedContinuousFunction x‖ ≤ _ :=
      BoundedContinuousFunction.norm_coe_le_norm _ x
    have h2 := TauCeti.HolderSpace.norm_toBoundedContinuousFunction_le
      (morreyEmbedding (mu := (volume : Measure (Ambient (n + 1)))) hp1 w)
    rw [Real.norm_eq_abs] at h1
    simp only [TauCeti.HolderSpace.toBoundedContinuousFunction_apply] at h1
    simp only [coe_nnnorm]
    exact h1.trans (h2.trans hle)
  · intro x y
    set g := morreyEmbedding (mu := (volume : Measure (Ambient (n + 1)))) hp1 w
    have hle := (morreyEmbedding (mu := (volume : Measure (Ambient (n + 1))))
      hp1).le_opNorm w
    have hH := TauCeti.HolderSpace.nnHolderNorm_le g
    have hd := g.memHolder.holderWith.dist_le x y
    have hα : (((1 : ℝ≥0∞) - ((n + 1 : ℕ) : ℝ≥0∞) / (p' : ℝ≥0∞)).toNNReal : ℝ) =
        ((1 - (finrank ℝ (Ambient (n + 1)) : ℝ≥0) / p' : ℝ≥0) : ℝ) := by
      rw [hfr, toNNReal_one_sub_div_eq _ _ hp2]
    rw [hα]
    refine (Real.dist_eq _ _ ▸ hd).trans ?_
    gcongr
    exact hH.trans (by simpa only [coe_nnnorm] using hle)

set_option maxHeartbeats 1000000 in
-- the statement involves large instance unification problems
/-- Whole-space Morrey inequality for `p = ∞`, from the local Morrey estimate for the precise
representative. -/
private theorem exists_holder_wholeSpace_top :
    ∃ C : ℝ≥0, ∀ w : W1p volume (⊤ : Opens (Ambient (n + 1))) (⊤ : ℝ≥0∞),
      ∃ f : Ambient (n + 1) → ℝ,
        (TauCeti.W1p.value w : Ambient (n + 1) → ℝ)
            =ᵐ[volume.restrict ((⊤ : Opens (Ambient (n + 1))) : Set (Ambient (n + 1)))] f ∧
          (∀ x, |f x| ≤ C * ‖w‖) ∧
          ∀ x y, |f x - f y| ≤ C * ‖w‖ * dist x y ^
            ((((1 : ℝ≥0∞) - ((n + 1 : ℕ) : ℝ≥0∞) / (⊤ : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ) := by
  have hfr : finrank ℝ (Ambient (n + 1)) = n + 1 := finrank_euclideanSpace_fin
  obtain ⟨C, hC, hdist⟩ := w1p_exists_dist_preciseRepresentative_le
    (mu := (volume : Measure (Ambient (n + 1)))) (p := ⊤) (ENNReal.natCast_lt_top _)
  refine ⟨C.toNNReal + 1, fun w => ⟨preciseRepresentative volume (TauCeti.W1p.value w),
    ?_, ?_, ?_⟩⟩
  · exact w1p_ae_eq_preciseRepresentative w
  · have hcont : Continuous (preciseRepresentative (volume : Measure (Ambient (n + 1)))
        (TauCeti.W1p.value w)) := by
      rw [← continuousOn_univ]
      simpa using w1p_continuousOn_preciseRepresentative
        (mu := (volume : Measure (Ambient (n + 1)))) (p := ⊤) (ENNReal.natCast_lt_top _) w
    have hae := w1p_ae_eq_preciseRepresentative w
    simp only [Opens.coe_top, Measure.restrict_univ] at hae
    have hv : ∀ᵐ x ∂(volume : Measure (Ambient (n + 1))),
        |(TauCeti.W1p.value w : Ambient (n + 1) → ℝ) x| ≤ ‖TauCeti.W1p.value w‖ := by
      have h1 := enorm_ae_le_eLpNormEssSup (TauCeti.W1p.value w : Ambient (n + 1) → ℝ)
        (volume.restrict ((⊤ : Opens (Ambient (n + 1))) : Set (Ambient (n + 1))))
      simp only [Opens.coe_top, Measure.restrict_univ] at h1
      filter_upwards [h1] with x hx
      rw [← Real.norm_eq_abs, Lp.norm_def]
      have hfin := Lp.eLpNorm_ne_top (TauCeti.W1p.value w)
      simp only [Opens.coe_top, Measure.restrict_univ] at hfin ⊢
      have hm : AEStronglyMeasurable (TauCeti.W1p.value w : Ambient (n + 1) → ℝ) volume :=
        by simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.aestronglyMeasurable (TauCeti.W1p.value w)
      rw [eLpNorm_exponent_top hm] at hfin ⊢
      calc ‖(TauCeti.W1p.value w : Ambient (n + 1) → ℝ) x‖
          = (‖(TauCeti.W1p.value w : Ambient (n + 1) → ℝ) x‖ₑ).toReal := by
            rw [toReal_enorm]
        _ ≤ _ := ENNReal.toReal_mono hfin hx
    refine abs_le_of_continuous_of_ae_le hcont (M := ((C.toNNReal + 1 : ℝ≥0) : ℝ) * ‖w‖) ?_
    filter_upwards [hae, hv] with x hx hx'
    rw [← hx]
    have hC' : ((C.toNNReal : ℝ≥0) : ℝ) = C := Real.coe_toNNReal _ hC.le
    have hw := TauCeti.W1p.norm_value_le w
    rw [NNReal.coe_add, hC', NNReal.coe_one]
    nlinarith [norm_nonneg w, hC.le, hx'.trans hw]
  · intro x y
    have hxy : closedBall x (2 * dist x y) ⊆
        ((⊤ : Opens (Ambient (n + 1))) : Set (Ambient (n + 1))) := Set.subset_univ _
    have hd := hdist w hxy
    have hg : (eLpNorm (TauCeti.W1p.gradient w) ⊤
        (volume.restrict (ball x (2 * dist x y)))).toReal ≤ ‖w‖ :=
      (TauCeti.W1p.toReal_eLpNorm_gradient_mono w (ball_subset_closedBall.trans hxy)
        subset_rfl).trans ((Lp.norm_def _).symm.le.trans (TauCeti.W1p.norm_gradient_le w))
    have hC' : ((C.toNNReal : ℝ≥0) : ℝ) = C := Real.coe_toNNReal _ hC.le
    rw [hfr] at hd
    rw [Real.dist_eq] at hd
    rw [NNReal.coe_add, hC', NNReal.coe_one]
    refine hd.trans ?_
    have hpow : 0 ≤ dist x y ^ ((((1 : ℝ≥0∞) - ((n + 1 : ℕ) : ℝ≥0∞) /
        (⊤ : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ) := by positivity
    have : C * (eLpNorm (TauCeti.W1p.gradient w) ⊤
        (volume.restrict (ball x (2 * dist x y)))).toReal ≤ C * ‖w‖ :=
      mul_le_mul_of_nonneg_left hg hC.le
    nlinarith [mul_le_mul_of_nonneg_right this hpow, norm_nonneg w, mul_nonneg
      (norm_nonneg w) hpow]

/-! ### Morrey's inequality on Lipschitz domains -/

set_option maxHeartbeats 4000000 in
-- the statement and proof involve large instance unification problems
/-- **Morrey's inequality on a bounded Lipschitz domain** (Evans, *PDE*, 2nd ed., §5.6.2,
Theorems 4–6). Let `Ω ⊆ ℝ^(n+1)` be bounded with Lipschitz boundary and `n + 1 < p ≤ ∞`. There is
a constant `C` such that every `u ∈ W^{1,p}(Ω)` agrees almost everywhere on `Ω` with a function `f`
on the whole space which is bounded by `C ‖u‖` and Hölder continuous with exponent
`1 - (n + 1) / p` and constant `C ‖u‖`. The proof extends `u` to `ℝ^(n+1)` and uses the
whole-space results. -/
theorem exists_holder_ae_eq_value_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p, ∃ f : Ambient (n + 1) → ℝ,
      (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
          =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f ∧
        (∀ x, |f x| ≤ C * ‖u‖) ∧
        ∀ x y, |f x - f y| ≤
          C * ‖u‖ * dist x y ^ ((((1 : ℝ≥0∞) - ((n + 1 : ℕ) : ℝ≥0∞) / p).toNNReal : ℝ)) := by
  obtain ⟨ext, hext⟩ := exists_extensionL_of_hasLipschitzBoundary hb hΩ (V := Set.univ)
    isOpen_univ (Set.subset_univ _) p
  have hwhole : ∃ C : ℝ≥0, ∀ w : W1p volume (⊤ : Opens (Ambient (n + 1))) p,
      ∃ f : Ambient (n + 1) → ℝ,
        (TauCeti.W1p.value w : Ambient (n + 1) → ℝ)
            =ᵐ[volume.restrict ((⊤ : Opens (Ambient (n + 1))) : Set (Ambient (n + 1)))] f ∧
          (∀ x, |f x| ≤ C * ‖w‖) ∧
          ∀ x y, |f x - f y| ≤ C * ‖w‖ * dist x y ^
            ((((1 : ℝ≥0∞) - ((n + 1 : ℕ) : ℝ≥0∞) / p).toNNReal : ℝ≥0) : ℝ) := by
    by_cases hpt : p = ⊤
    · subst hpt
      exact exists_holder_wholeSpace_top
    · lift p to ℝ≥0 using hpt
      exact exists_holder_wholeSpace_of_ne_top hp
  obtain ⟨C0, hC0⟩ := hwhole
  refine ⟨C0 * ‖ext‖₊, fun u => ?_⟩
  obtain ⟨f, hae, hs, hh⟩ := hC0 (ext u)
  have hu : w1p_restrictL (le_top : Ω ≤ ⊤) (ext u) = u := (hext u).1
  have hnorm : ‖ext u‖ ≤ ‖ext‖ * ‖u‖ := ext.le_opNorm u
  have hrest := w1p_value_restrictL_ae (le_top : Ω ≤ ⊤) (ext u)
  rw [hu] at hrest
  have hae' : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f := by
    refine hrest.trans ?_
    exact ae_mono (Measure.restrict_mono (by simp) le_rfl) hae
  have hCle : ((C0 : ℝ) * ‖ext u‖) ≤ ((C0 * ‖ext‖₊ : ℝ≥0) : ℝ) * ‖u‖ := by
    simp only [NNReal.coe_mul, coe_nnnorm]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hnorm C0.coe_nonneg
  refine ⟨f, hae', fun x => (hs x).trans hCle, fun x y => ?_⟩
  refine (hh x y).trans ?_
  gcongr

/-! ### The `L^∞` bound -/

set_option maxHeartbeats 4000000 in
-- the statement and proof involve large instance unification problems
/-- **Morrey's embedding `W^{1,p}(Ω) ⊆ L^∞(Ω)`** on a bounded Lipschitz domain `Ω ⊆ ℝ^(n+1)`, for
`p > n + 1`, and for every `p ≥ 1` when `n = 0` (Evans, *PDE*, 2nd ed., §5.6.2, Theorem 4). -/
theorem exists_eLpNorm_top_le_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p ∨ n = 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ C * ‖u‖ₑ := by
  have hcase : ((n + 1 : ℕ) : ℝ≥0∞) < p ∨ (p ≠ ⊤ ∧ n = 0) := by
    rcases hp with h | h
    · exact Or.inl h
    · by_cases hpt : p = ⊤
      · subst hpt; exact Or.inl (ENNReal.natCast_lt_top _)
      · exact Or.inr ⟨hpt, h⟩
  rcases hcase with h | ⟨hpt, hn⟩
  · obtain ⟨C, hC⟩ := exists_holder_ae_eq_value_of_hasLipschitzBoundary hb hΩ h
    refine ⟨C, ENNReal.coe_ne_top, fun u => ?_⟩
    obtain ⟨f, hae, hs, -⟩ := hC u
    have hmeas : AEStronglyMeasurable f (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
      (Lp.aestronglyMeasurable _).congr hae
    rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top hmeas]
    refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => ?_)
    refine enorm_le_mul_of_norm_le ENNReal.coe_ne_top ?_
    rw [Real.norm_eq_abs, ENNReal.coe_toReal]
    exact hs x
  · obtain ⟨C, hC, hCf⟩ := exists_eLpNorm_value_le_enorm_of_eq_zero (Ω := Ω) hb hΩ
      (p := p) (q := ⊤) hpt hn
    exact ⟨C, hC, hCf⟩

end AnalysisBase.Sobolev

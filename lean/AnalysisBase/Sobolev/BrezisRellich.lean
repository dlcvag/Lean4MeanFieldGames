/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.CompactIntermediate
import AnalysisBase.Sobolev.LipschitzPoincareEmbedding

/-!
# Brezis, Theorem 9.16: Rellich–Kondrachov into `L^q`

Let `Ω ⊆ ℝ^(n+1)` be a bounded open set with Lipschitz boundary and `1 ≤ p < ∞`. For every
finite `q ≥ 1` with `1 / p < 1 / q + 1 / (n + 1)` the value map `W^{1,p}(Ω) → L^q(Ω)` is a
compact operator (`exists_isCompactOperator_value_lp`). With `N = n + 1`, this is Brezis's
Theorem 9.16 for `p < N` and `q < p⋆`, for `p = N` and every finite `q`, and for `p > N` and
every finite `q`.

The proof follows Brezis: for `q ≤ p` the map is the compact map into `L^p`
(`isCompactOperator_valueL_of_hasLipschitzBoundary`) followed by the inclusion `L^p ⊆ L^q`; for
`q > p` one chooses `r > q` with `1 / p ≤ 1 / r + 1 / N`, so that `W^{1,p} → L^r` is bounded
(Sobolev embedding, `exists_eLpNorm_value_le_enorm`), and interpolates
(`AnalysisBase.Lp.isCompactOperator_lp_of_intermediate`).
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

set_option maxHeartbeats 1000000 in
-- the statement and the instance arguments of `W1p` and `Lp` are expensive to unify
/-- **Brezis, Theorem 9.16 (Rellich–Kondrachov).** Let `Ω ⊆ ℝ^(n+1)` be bounded and open with
Lipschitz boundary, `1 ≤ p < ∞` and `1 ≤ q < ∞` with `1 / p < 1 / q + 1 / (n + 1)`. Then the
value map `W^{1,p}(Ω) → L^q(Ω)` is a compact operator. -/
theorem exists_isCompactOperator_value_lp
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hpq : p⁻¹ < q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    ∃ T : W1p volume Ω p →L[ℝ] Lp ℝ q (volume.restrict (Ω : Set (Ambient (n + 1)))),
      IsCompactOperator T ∧ ∀ u : W1p volume Ω p,
        (T u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
          TauCeti.W1p.value u := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hA := isCompactOperator_valueL_of_hasLipschitzBoundary hb hΩ hp
  have hq0 : q⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hq
  rcases le_or_gt q p with hqp | hpq'
  · obtain ⟨J, hJ⟩ := Lp.exists_clm_lp_of_le (μ := volume.restrict (Ω : Set (Ambient (n + 1))))
      (q := q) hqp hp
    exact ⟨J.comp TauCeti.W1p.valueL, hA.clm_comp J, fun u => hJ _⟩
  · obtain ⟨a, ha⟩ : ∃ a : ℝ≥0∞, a = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := ⟨_, rfl⟩
    rw [← ha] at hpq
    have h1 : p⁻¹ - a < q⁻¹ := by
      by_cases hap : a ≤ p⁻¹
      · exact ENNReal.sub_lt_of_lt_add hap hpq
      · rw [tsub_eq_zero_of_le (not_le.1 hap).le]
        exact pos_iff_ne_zero.2 hq0
    obtain ⟨s, hs1, hs2⟩ := exists_between h1
    have hs0 : s ≠ 0 := (zero_le.trans_lt hs1).ne'
    have hr : s⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hs0
    have hqr : q < s⁻¹ := by
      have := ENNReal.inv_lt_inv.2 hs2
      rwa [inv_inv] at this
    have : Fact (1 ≤ s⁻¹) := ⟨(Fact.out : 1 ≤ q).trans hqr.le⟩
    have hpr : p⁻¹ ≤ (s⁻¹)⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [inv_inv, ← ha]
      exact tsub_le_iff_right.1 hs1.le
    obtain ⟨C, hC, hCb⟩ := exists_eLpNorm_value_le_enorm hb hΩ hp (q := s⁻¹) Fact.out hr hpr
    obtain ⟨Sr, hSr⟩ := Lp.exists_clm_lp_of_eLpNorm_le (q := s⁻¹) (TauCeti.W1p.valueL :
      W1p volume Ω p →L[ℝ] Lp ℝ p (volume.restrict (Ω : Set (Ambient (n + 1))))) hC hCb
    obtain ⟨J, hJ⟩ := Lp.exists_clm_lp_of_le (μ := volume.restrict (Ω : Set (Ambient (n + 1))))
      (q := q) hqr.le hr
    have hT : ∀ u : W1p volume Ω p, ((J.comp Sr) u : Ambient (n + 1) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] TauCeti.W1p.value u := fun u =>
      (hJ (Sr u)).trans (hSr u)
    exact ⟨J.comp Sr, Lp.isCompactOperator_lp_of_intermediate hA (J.comp Sr) hT hpq'.le hqr hC
      hCb, hT⟩

end AnalysisBase.Sobolev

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
import AnalysisBase.Sobolev.LipschitzPoincareEmbedding
import AnalysisBase.Sobolev.LipschitzPoincareBase
import AnalysisBase.Sobolev.LipschitzMorrey

/-!
# Poincaré inequalities at the endpoint `q = ∞`

Let `Ω` be a bounded, connected open subset of `ℝ^(n+1)` with Lipschitz boundary. Combining the
Poincaré inequality for finite `p` (`LipschitzPoincareBase`) with Morrey's embedding
`W^{1,p}(Ω) ⊆ L^∞(Ω)` (`LipschitzMorrey`) we obtain `‖u - ⨍_Ω u‖_{L^∞} ≤ C ‖∇u‖_{L^p}` for
`n + 1 < p < ∞` and for every finite `p` in dimension one
(`exists_eLpNorm_top_sub_setAverage_le_of_ne_top`).

The case `p = ∞` is reduced to a finite exponent `r = n + 2` by lowering the exponent
(`TauCeti.W1p.ofExponentLE`) on the finite measure space `Ω`, using the bound
`‖∇u‖_{L^r} ≤ |Ω|^{1/r} ‖∇u‖_{L^∞}` (`exists_enorm_gradient_ofExponentLE_le`); this gives
`exists_eLpNorm_top_sub_setAverage_le_top`.
-/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- On a finite measure space the `L^q` norm is bounded by a constant times the `L^∞` norm. -/
theorem exists_eLpNorm_le_mul_eLpNorm_top {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ] (q : ℝ≥0∞) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : α → E, AEStronglyMeasurable f μ →
      eLpNorm f q μ ≤ K * eLpNorm f ⊤ μ := by
  have h0 : (0 : ℝ) ≤ 1 / q.toReal - 1 / (⊤ : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_top, div_zero, sub_zero]
    positivity
  refine ⟨μ Set.univ ^ (1 / q.toReal - 1 / (⊤ : ℝ≥0∞).toReal),
    ENNReal.rpow_ne_top_of_nonneg h0 (measure_ne_top μ _), fun f hf => ?_⟩
  rw [mul_comm]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top hf

/-- `(ε K⁻¹) K ≤ ε` for finite `K`, also when `K = 0`. -/
theorem mul_inv_mul_le_self (ε : ℝ≥0∞) {K : ℝ≥0∞} (hK : K ≠ ⊤) : ε * K⁻¹ * K ≤ ε := by
  by_cases hK0 : K = 0
  · simp [hK0]
  · rw [mul_assoc, ENNReal.inv_mul_cancel hK0 hK, mul_one]

/-- Passing from a norm inequality `‖a‖ ≤ s ‖b‖ + t ‖c‖` to extended norms. -/
theorem enorm_le_add_mul_of_norm_le {G H I : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    [NormedAddCommGroup I] {a : G} {b : H} {c : I} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : ‖a‖ ≤ s * ‖b‖ + t * ‖c‖) :
    ‖a‖ₑ ≤ ENNReal.ofReal s * ‖b‖ₑ + ENNReal.ofReal t * ‖c‖ₑ := by
  rw [← ofReal_norm a, ← ofReal_norm b, ← ofReal_norm c]
  calc ENNReal.ofReal ‖a‖ ≤ ENNReal.ofReal (s * ‖b‖ + t * ‖c‖) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg hs (norm_nonneg _)) (mul_nonneg ht (norm_nonneg _)),
          ENNReal.ofReal_mul hs, ENNReal.ofReal_mul ht]

/-- Lowering the exponent of a Sobolev function in `W^{1,∞}(Ω)` to `r` on a bounded domain:
`‖∇u‖_{L^r} ≤ K ‖∇u‖_{L^∞}`. -/
theorem exists_enorm_gradient_ofExponentLE_le
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1)))) {r : ℝ≥0∞} [Fact (1 ≤ r)] :
    have := isFiniteMeasure_restrict_of_isBounded hb
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ u : W1p volume Ω ⊤,
      ‖TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE (le_top : r ≤ ⊤) u)‖ₑ ≤
        K * ‖TauCeti.W1p.gradient u‖ₑ := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  obtain ⟨K, hK, hKf⟩ := exists_eLpNorm_le_mul_eLpNorm_top
    (volume.restrict (Ω : Set (Ambient (n + 1)))) r (E := Ambient (n + 1))
  refine ⟨K, hK, fun u => ?_⟩
  have hg := TauCeti.W1p.gradient_ofExponentLE_ae (le_top : r ≤ ⊤) u
  rw [Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae hg]
  exact hKf (TauCeti.W1p.gradient u) (Lp.aestronglyMeasurable _)

/-- **Poincaré inequality with mean at `q = ∞`**, for `n + 1 < p < ∞`, and for every finite `p`
in dimension one: the Poincaré inequality for finite `p` followed by Morrey's embedding. -/
theorem exists_eLpNorm_top_sub_setAverage_le_of_ne_top
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p ∨ n = 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        C * ‖TauCeti.W1p.gradient u‖ₑ := by
  obtain ⟨CA, hCA, hCAf⟩ := exists_eLpNorm_sub_setAverage_le_self_of_ne_top hb hc hΩ hpt
  obtain ⟨CM, hCM, hCMf⟩ := exists_eLpNorm_top_le_of_hasLipschitzBoundary hb hΩ hp
  refine ⟨CM * (CA + 1), ENNReal.mul_ne_top hCM (ENNReal.add_ne_top.2 ⟨hCA, ENNReal.one_ne_top⟩),
    fun u => ?_⟩
  obtain ⟨v, hv, hgv⟩ := exists_sub_const hb u (⨍ y in (Ω : Set (Ambient (n + 1))),
    TauCeti.W1p.value u y)
  have h1 : eLpNorm (TauCeti.W1p.value v : Ambient (n + 1) → ℝ) p
      (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ CA * ‖TauCeti.W1p.gradient u‖ₑ := by
    rw [eLpNorm_congr_ae hv]
    exact hCAf u
  calc eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1))))
      = eLpNorm (TauCeti.W1p.value v : Ambient (n + 1) → ℝ) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1)))) := (eLpNorm_congr_ae hv).symm
    _ ≤ CM * ‖v‖ₑ := hCMf v
    _ ≤ CM * (eLpNorm (TauCeti.W1p.value v : Ambient (n + 1) → ℝ) p
          (volume.restrict (Ω : Set (Ambient (n + 1)))) + ‖TauCeti.W1p.gradient v‖ₑ) := by
        gcongr
        exact enorm_le_add v
    _ ≤ CM * (CA * ‖TauCeti.W1p.gradient u‖ₑ + ‖TauCeti.W1p.gradient u‖ₑ) := by
        rw [hgv]
        gcongr
    _ = CM * (CA + 1) * ‖TauCeti.W1p.gradient u‖ₑ := by ring

/-- **Poincaré inequality with mean for `p = q = ∞`**, by lowering the exponent to `n + 2`. -/
theorem exists_eLpNorm_top_sub_setAverage_le_top
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω ⊤,
      eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        C * ‖TauCeti.W1p.gradient u‖ₑ := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  set r : ℝ≥0∞ := ((n + 2 : ℕ) : ℝ≥0∞) with hr
  have : Fact (1 ≤ r) := ⟨by rw [hr]; exact_mod_cast (by omega : 1 ≤ n + 2)⟩
  have hrt : r ≠ ⊤ := ENNReal.natCast_ne_top _
  have hrn : ((n + 1 : ℕ) : ℝ≥0∞) < r := by
    rw [hr]
    exact_mod_cast (by omega : n + 1 < n + 2)
  obtain ⟨C, hC, hCf⟩ := exists_eLpNorm_top_sub_setAverage_le_of_ne_top hb hc hΩ hrt (Or.inl hrn)
  obtain ⟨K, hK, hKf⟩ := exists_enorm_gradient_ofExponentLE_le hb (r := r)
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, fun u => ?_⟩
  have hv := TauCeti.W1p.value_ofExponentLE_ae (le_top : r ≤ ⊤) u
  have hmean : ⨍ y in (Ω : Set (Ambient (n + 1))),
      TauCeti.W1p.value (TauCeti.W1p.ofExponentLE (le_top : r ≤ ⊤) u) y =
      ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y := average_congr hv
  calc eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1))))
      = eLpNorm (fun x => TauCeti.W1p.value (TauCeti.W1p.ofExponentLE (le_top : r ≤ ⊤) u) x -
          ⨍ y in (Ω : Set (Ambient (n + 1))),
            TauCeti.W1p.value (TauCeti.W1p.ofExponentLE (le_top : r ≤ ⊤) u) y) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
        rw [hmean]
        refine eLpNorm_congr_ae ?_
        filter_upwards [hv] with x hx
        rw [hx]
    _ ≤ C * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE (le_top : r ≤ ⊤) u)‖ₑ :=
        hCf _
    _ ≤ C * (K * ‖TauCeti.W1p.gradient u‖ₑ) := by gcongr; exact hKf u
    _ = C * K * ‖TauCeti.W1p.gradient u‖ₑ := (mul_assoc _ _ _).symm

end AnalysisBase.Sobolev

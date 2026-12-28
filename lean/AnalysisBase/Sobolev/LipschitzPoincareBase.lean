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
import AnalysisBase.Sobolev.LipschitzExtension
import AnalysisBase.Sobolev.LipschitzPoincareAux
import AnalysisBase.Sobolev.LipschitzPoincareEmbedding

/-!
# Poincaré inequality for finite exponents: the basic case

Let `Ω` be a bounded, connected open subset of `ℝ^(n+1)` with Lipschitz boundary and let
`1 ≤ p < ∞`. We prove the Poincaré inequality `‖u - ⨍_Ω u‖_{L^p} ≤ C ‖∇u‖_{L^p}`
(`exists_eLpNorm_sub_setAverage_le_self_of_ne_top`), following the contradiction argument of Evans,
*Partial Differential Equations*, 2nd ed., §5.8.1, Theorem 1 (p. 290): it is based on the
Rellich–Kondrachov compactness (`isCompactOperator_valueL_of_hasLipschitzBoundary`) and on the fact
that a Sobolev function with vanishing gradient on a connected domain is constant
(`exists_value_ae_eq_const_of_gradient_eq_zero`), and is packaged as the abstract
`exists_norm_apply_le_mul_norm_apply_of_isCompactOperator`.
-/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-! ### Constants and means -/

/-- Adding the constant `-m` to a Sobolev function: the value shifts by `-m` and the gradient is
unchanged. -/
theorem exists_sub_const {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1)))) (u : W1p volume Ω p) (m : ℝ) :
    ∃ v : W1p volume Ω p,
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Ambient (n + 1)))),
        (TauCeti.W1p.value v : Ambient (n + 1) → ℝ) x = TauCeti.W1p.value u x - m) ∧
      TauCeti.W1p.gradient v = TauCeti.W1p.gradient u := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  refine ⟨u + TauCeti.W1p.const (-m), ?_, TauCeti.W1p.gradient_add_const u (-m)⟩
  filter_upwards [TauCeti.W1p.value_add_const_ae u (-m)] with x hx
  rw [hx, sub_eq_add_neg]

/-- The norm of a Sobolev function is controlled by the norms of its value and gradient. -/
theorem enorm_le_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p volume Ω p) :
    ‖u‖ₑ ≤ eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) p
        (volume.restrict (Ω : Set (Ambient (n + 1)))) + ‖TauCeti.W1p.gradient u‖ₑ := by
  have h := TauCeti.W1p.norm_le_norm_value_add_norm_gradient u
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (‖TauCeti.W1p.value u‖ +
        ‖TauCeti.W1p.gradient u‖) := ENNReal.ofReal_le_ofReal h
    _ ≤ ENNReal.ofReal ‖TauCeti.W1p.value u‖ + ENNReal.ofReal ‖TauCeti.W1p.gradient u‖ :=
        ENNReal.ofReal_add_le
    _ = _ := by
        rw [ofReal_norm, ofReal_norm, Lp.enorm_def (TauCeti.W1p.value u)]

/-! ### The mean-zero Poincaré inequality, by compactness -/

set_option maxHeartbeats 1000000 in
-- the statement and proof involve large instance unification problems
/-- **Poincaré inequality for functions of mean zero**, `q = p`
(Evans, §5.8.1, Theorem 1, proof by contradiction). -/
theorem exists_eLpNorm_value_le_of_integral_eq_zero
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      ∫ x in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u x = 0 →
        eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) p
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ C * ‖TauCeti.W1p.gradient u‖ₑ := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_integral
    (volume.restrict (Ω : Set (Ambient (n + 1)))) hp
  have hΩpos : 0 < (volume : Measure (Ambient (n + 1))).real (Ω : Set (Ambient (n + 1))) := by
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume ⟨x, hx⟩).ne' hb.measure_lt_top.ne
  let M : Set (W1p volume Ω p) := {u | L (TauCeti.W1p.valueL u) = 0}
  have hM : IsClosed M :=
    isClosed_eq (L.continuous.comp TauCeti.W1p.valueL.continuous) continuous_const
  have hMs : ∀ u ∈ M, ∀ c : ℝ, c • u ∈ M := fun u hu c => by
    simp only [M, Set.mem_ofPred_eq, map_smul] at hu ⊢
    rw [hu, smul_zero]
  have h0 : ∀ u ∈ M, TauCeti.W1p.gradientL u = 0 → TauCeti.W1p.valueL u = 0 := by
    intro u hu hg
    obtain ⟨c, hcu⟩ := exists_value_ae_eq_const_of_gradient_eq_zero hc u hg
    have h1 : ∫ x in (Ω : Set (Ambient (n + 1))), (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) x =
        c * (volume : Measure (Ambient (n + 1))).real (Ω : Set (Ambient (n + 1))) := by
      rw [integral_congr_ae hcu, setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : L (TauCeti.W1p.valueL u) =
        ∫ x in (Ω : Set (Ambient (n + 1))), (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) x := hL _
    have hcz : c = 0 := by
      have : c * (volume : Measure (Ambient (n + 1))).real (Ω : Set (Ambient (n + 1))) = 0 := by
        rw [← h1, ← h2]
        exact hu
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hΩpos.ne'
    rw [TauCeti.W1p.valueL_apply]
    apply Lp.ext
    filter_upwards [hcu, Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (Ambient (n + 1))))]
      with x hx hz
    rw [hx, hcz, hz]
    try rfl
  obtain ⟨C, hC0, hC⟩ := exists_norm_apply_le_mul_norm_apply_of_isCompactOperator
    (isCompactOperator_valueL_of_hasLipschitzBoundary hb hΩ hp)
    (G := TauCeti.W1p.gradientL) (fun u => TauCeti.W1p.norm_le_norm_value_add_norm_gradient u)
    hM hMs h0
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun u hu => ?_⟩
  have hum : u ∈ M := by
    change L (TauCeti.W1p.valueL u) = 0
    rw [hL]
    exact hu
  have h := enorm_le_mul_of_norm_le (a := TauCeti.W1p.value u)
    (b := TauCeti.W1p.gradient u) (K := ENNReal.ofReal C) ENNReal.ofReal_ne_top
    (by rw [ENNReal.toReal_ofReal hC0]; exact hC u hum)
  rwa [Lp.enorm_def (TauCeti.W1p.value u)] at h

/-- **Poincaré inequality with mean**, `q = p < ∞`. -/
theorem exists_eLpNorm_sub_setAverage_le_self_of_ne_top
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) p
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ C * ‖TauCeti.W1p.gradient u‖ₑ := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  obtain ⟨C, hC, hCf⟩ := exists_eLpNorm_value_le_of_integral_eq_zero hb hc hΩ hp
  refine ⟨C, hC, fun u => ?_⟩
  obtain ⟨v, hv, hgv⟩ := exists_sub_const hb u (⨍ y in (Ω : Set (Ambient (n + 1))),
    TauCeti.W1p.value u y)
  have hzero : ∫ x in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value v x = 0 := by
    rw [integral_congr_ae hv]
    exact integral_sub_average (volume.restrict (Ω : Set (Ambient (n + 1))))
      (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
  have h := hCf v hzero
  rw [hgv] at h
  rwa [eLpNorm_congr_ae hv] at h

end AnalysisBase.Sobolev

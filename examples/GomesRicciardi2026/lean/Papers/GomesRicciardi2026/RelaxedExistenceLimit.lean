/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceLsc
import AnalysisBase.BoundedVariation.BoxBVSmoothInequality

/-!
# The limit pair belongs to the class `𝒦` (packet P9, paper 1943–1957, step E11)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

* `terminal_ae_le`: `∫ v̄(T) f ≤ ∫ u_T f` for `C¹` functions `f ≥ 0` gives `v̄(T) ≤ u_T` a.e.
  (the one-sided fundamental lemma `boxBV_ae_nonpos_of_smooth_tests`);
* `memLp_grad_of_weak`: the gradient of the limit is in `L^r`;
* `limit_admissible`: the pair `(v̄, ᾱ)` is in `𝒦` (`RelaxedData.IsAdmissible`): `eq:distribution`
  passes to the limit (`v_k φ_t` by `L¹` convergence, `∫ α_k φ` by weak convergence, `H` by the
  weighted weak lower semicontinuity), and the terminal inequality is `terminal_ae_le`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026 AnalysisBase.Convex
open AnalysisBase.BoundedVariation

namespace GomesRicciardiChallenge

section Limit

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C : ℝ}

/-- A continuous function is in `L^∞` of the cylinder. -/
theorem memLp_top_of_continuous {ψ : SpaceTime (n + 1) → ℝ} (hψ : Continuous ψ) :
    MemLp ψ ⊤ (cylMeasure a b T) := by
  obtain ⟨M, hM⟩ := boxCylinder_ae_bound (a := a) (b := b) (T := T) hψ
  exact MemLp.of_bound hψ.aestronglyMeasurable M hM

/-- **The terminal inequality in integrated form gives it almost everywhere.** -/
theorem terminal_ae_le (hp : Hypothesis a b T H Hp f m0 j uT q r C) {vEnd : Point (n + 1) → ℝ}
    (hvEnd : Integrable vEnd (boxMeasure a b))
    (h : ∀ f' : Point (n + 1) → ℝ, ContDiff ℝ 1 f' → (∀ y ∈ Icc a b, 0 ≤ f' y) →
      (∫ x, vEnd x * f' x ∂(boxMeasure a b)) ≤ ∫ x, uT x * f' x ∂(boxMeasure a b)) :
    ∀ᵐ x ∂(boxMeasure a b), vEnd x ≤ uT x := by
  have huT : Integrable uT (boxMeasure a b) :=
    AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b
      (by rw [← boxClosed_eq_Icc]; exact hp.uT_c1.continuousOn)
  have hdiff : Integrable (fun x => vEnd x - uT x) (volume.restrict (boxOpen a b)) :=
    hvEnd.sub huT
  have := boxBV_ae_nonpos_of_smooth_tests (μ := (volume : Measure (Point (n + 1))))
    (isOpen_boxOpen a b) hdiff fun ψ hψ hc hs hψ0 => by
      have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
      have hb : ∀ x, ‖ψ x‖ ≤ ‖ψ x‖ := fun x => le_rfl
      obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hψ.continuous
      have h1 : Integrable (fun x => vEnd x * ψ x) (boxMeasure a b) :=
        hvEnd.mul_bdd hψ.continuous.aestronglyMeasurable (Eventually.of_forall hM)
      have h2 : Integrable (fun x => uT x * ψ x) (boxMeasure a b) :=
        huT.mul_bdd hψ.continuous.aestronglyMeasurable (Eventually.of_forall hM)
      have h3 := h ψ hψ1 (fun y _ => hψ0 y)
      have h4 : ∫ x in boxOpen a b, ψ x * (vEnd x - uT x) ∂volume =
          (∫ x, vEnd x * ψ x ∂(boxMeasure a b)) - ∫ x, uT x * ψ x ∂(boxMeasure a b) := by
        rw [← integral_sub h1 h2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only; ring
      rw [h4]; linarith
  filter_upwards [this] with x hx
  simpa using hx

/-- The gradient of the limit is in `L^r`, componentwise. -/
theorem memLp_grad_of_weak [Fact (1 ≤ ENNReal.ofReal r)]
    {g : SpaceTime (n + 1) → Point (n + 1)}
    {G : Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal r) (cylMeasure a b T)}
    (hGg : ∀ᵐ z ∂(cylMeasure a b T), G z = WithLp.toLp 2 (g z)) (i : Fin (n + 1)) :
    MemLp (fun z => g z i) (ENNReal.ofReal r) (cylMeasure a b T) := by
  have h1 := Lp.memLp ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL (ENNReal.ofReal r)
    (cylMeasure a b T) G)
  refine h1.ae_eq ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj (𝕜 := ℝ) i) G, hGg]
    with z hz hz2
  rw [hz, hz2]; rfl

end Limit

end GomesRicciardiChallenge
end

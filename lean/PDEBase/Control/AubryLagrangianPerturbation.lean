/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLagrangianHamiltonian

/-!
# Differentiability of the action of a perturbed curve

Helper file for `PDEBase.Control.AubryLagrangian`. For `L` of class `C²` the function
`x ↦ ∫_{s₀}^{s₁} (L(P(s) + λ(s) (x - y), Q(s) + μ (x - y)) + c) ds`, with `P`, `Q`, `λ`
continuous on `[s₀, s₁]`, is Fréchet differentiable at every `x` (differentiation under the
integral sign). It is the test function `φ` (and `ψ`) of the proof of Theorem 7.6 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines 236–280): the
action of the curve `γ` perturbed by `(x - y)` times an affine weight.

## Main declarations

* `PDEBase.Control.perturbedAction`: the function above.
* `PDEBase.Control.hasFDerivAt_perturbedAction`: it is Fréchet differentiable.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace NNReal Interval

noncomputable section

namespace PDEBase.Control

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- The action of the perturbed curve: `x ↦ ∫_{s₀}^{s₁} (L(P(s) + λ(s) (x - y),
Q(s) + μ (x - y)) + c) ds`. -/
def perturbedAction (L : Euc n → Euc n → ℝ) (c : ℝ) (P Q : ℝ → Euc n) (lam : ℝ → ℝ) (μ : ℝ)
    (y : Euc n) (s₀ s₁ : ℝ) (x : Euc n) : ℝ :=
  ∫ s in s₀..s₁, (L (P s + lam s • (x - y)) (Q s + μ • (x - y)) + c)

/-- **Differentiation under the integral sign for the perturbed action**: for `L` of class `C²`
(here `C¹` suffices) and `P`, `Q`, `λ` continuous on `[s₀, s₁]`, the perturbed action is Fréchet
differentiable at every point. -/
theorem exists_hasFDerivAt_perturbedAction (hL : ContDiff ℝ 1 (Function.uncurry L)) (c : ℝ)
    {P Q : ℝ → Euc n} {lam : ℝ → ℝ} {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    (hP : ContinuousOn P (Icc s₀ s₁)) (hQ : ContinuousOn Q (Icc s₀ s₁))
    (hlam : ContinuousOn lam (Icc s₀ s₁)) (μ : ℝ) (y x₀ : Euc n) :
    ∃ D : Euc n →L[ℝ] ℝ, HasFDerivAt (perturbedAction L c P Q lam μ y s₀ s₁) D x₀ := by
  -- the point at which `L` is evaluated, and the affine map of the parameter
  set w : Euc n → ℝ → Euc n × Euc n :=
    fun x s => (P s + lam s • (x - y), Q s + μ • (x - y)) with hw
  set A : ℝ → Euc n →L[ℝ] Euc n × Euc n :=
    fun s => lam s • ContinuousLinearMap.inl ℝ (Euc n) (Euc n) +
      μ • ContinuousLinearMap.inr ℝ (Euc n) (Euc n) with hA
  set F : Euc n → ℝ → ℝ := fun x s => Function.uncurry L (w x s) + c with hF
  set F' : Euc n → ℝ → Euc n →L[ℝ] ℝ :=
    fun x s => (fderiv ℝ (Function.uncurry L) (w x s)).comp (A s) with hF'
  have hwc : ∀ x, ContinuousOn (w x) (Icc s₀ s₁) := by
    intro x
    refine ContinuousOn.prodMk ?_ ?_
    · exact hP.add (hlam.smul continuousOn_const)
    · exact hQ.add continuousOn_const
  have hwjoint : ContinuousOn (fun z : Euc n × ℝ => w z.1 z.2) (univ ×ˢ Icc s₀ s₁) := by
    refine ContinuousOn.prodMk ?_ ?_
    · refine (hP.comp continuousOn_snd (fun z hz => (mem_prod.mp hz).2)).add ?_
      exact (hlam.comp continuousOn_snd (fun z hz => (mem_prod.mp hz).2)).smul
        ((continuous_fst.sub continuous_const).continuousOn)
    · exact (hQ.comp continuousOn_snd (fun z hz => (mem_prod.mp hz).2)).add
        ((by fun_prop : Continuous fun z : Euc n × ℝ => μ • (z.1 - y)).continuousOn)
  have hAc : ContinuousOn A (Icc s₀ s₁) :=
    (hlam.smul continuousOn_const).add continuousOn_const
  have hLc : Continuous (Function.uncurry L) := hL.continuous
  have hdL : Continuous (fderiv ℝ (Function.uncurry L)) := hL.continuous_fderiv one_ne_zero
  -- joint continuity of the derivative
  have hF'joint : ContinuousOn (fun z : Euc n × ℝ => F' z.1 z.2) (univ ×ˢ Icc s₀ s₁) := by
    have h1 : ContinuousOn (fun z : Euc n × ℝ => fderiv ℝ (Function.uncurry L) (w z.1 z.2))
        (univ ×ˢ Icc s₀ s₁) := hdL.comp_continuousOn hwjoint
    have h2 : ContinuousOn (fun z : Euc n × ℝ => A z.2) (univ ×ˢ Icc s₀ s₁) :=
      hAc.comp continuousOn_snd (fun z hz => (mem_prod.mp hz).2)
    exact h1.clm_comp h2
  -- a bound
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x ∈ Metric.closedBall x₀ 1, ∀ s ∈ Icc s₀ s₁, ‖F' x s‖ ≤ B := by
    have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Icc s₀ s₁) :=
      (isCompact_closedBall x₀ 1).prod isCompact_Icc
    have hcont : ContinuousOn (fun z : Euc n × ℝ => F' z.1 z.2)
        (Metric.closedBall x₀ 1 ×ˢ Icc s₀ s₁) :=
      hF'joint.mono (prod_mono (subset_univ _) subset_rfl)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
    exact ⟨B, fun x hx s hs => hB (x, s) ⟨hx, hs⟩⟩
  have hdiff : ∀ s, ∀ x, HasFDerivAt (fun x => F x s) (F' x s) x := by
    intro s x
    have h1 : HasFDerivAt (w · s) (A s) x := by
      have hl : HasFDerivAt (fun x : Euc n => P s + lam s • (x - y))
          (lam s • ContinuousLinearMap.id ℝ (Euc n)) x := by
        have := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul (lam s)
        exact this.const_add (P s)
      have hr : HasFDerivAt (fun x : Euc n => Q s + μ • (x - y))
          (μ • ContinuousLinearMap.id ℝ (Euc n)) x := by
        have := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul μ
        exact this.const_add (Q s)
      have := hl.prodMk hr
      convert this using 1
      ext z <;> simp [hA]
    have h2 : HasFDerivAt (Function.uncurry L) (fderiv ℝ (Function.uncurry L) (w x s)) (w x s) :=
      (hL.differentiable one_ne_zero (w x s)).hasFDerivAt
    exact (h2.comp x h1).add_const c
  have hmeas : ∀ x, AEStronglyMeasurable (F x) (volume.restrict (Ι s₀ s₁)) := by
    intro x
    have hc : ContinuousOn (F x) (Icc s₀ s₁) :=
      (hLc.comp_continuousOn (hwc x)).add continuousOn_const
    rw [Set.uIoc_of_le hle]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hint : ∀ x, IntervalIntegrable (F x) volume s₀ s₁ := by
    intro x
    have hc : ContinuousOn (F x) (Icc s₀ s₁) :=
      (hLc.comp_continuousOn (hwc x)).add continuousOn_const
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    exact hc.integrableOn_Icc
  have hmeas' : AEStronglyMeasurable (F' x₀) (volume.restrict (Ι s₀ s₁)) := by
    have hc : ContinuousOn (F' x₀) (Icc s₀ s₁) := by
      have := hF'joint.comp (f := fun s : ℝ => (x₀, s)) (by fun_prop : Continuous _).continuousOn
        (fun s hs => ⟨mem_univ _, hs⟩)
      exact this
    rw [Set.uIoc_of_le hle]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine ⟨∫ s in s₀..s₁, F' x₀ s, ?_⟩
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (a := s₀) (b := s₁) (F := F) (F' := F') (x₀ := x₀) (bound := fun _ => B)
    (s := Metric.closedBall x₀ 1) (Metric.closedBall_mem_nhds x₀ one_pos)
    (Eventually.of_forall hmeas) (hint x₀) hmeas'
    (Eventually.of_forall fun s hs' x hx => by
      rw [Set.uIoc_of_le hle] at hs'
      exact hB x hx s (Ioc_subset_Icc_self hs'))
    intervalIntegrable_const
    (Eventually.of_forall fun s _ x _ => hdiff s x)
  exact key

end PDEBase.Control

end

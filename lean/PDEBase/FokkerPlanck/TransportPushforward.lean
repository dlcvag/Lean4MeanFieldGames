/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Push-forward by a flow solves the transport equation

This file formalizes Proposition 1.2 (printed p. 11) of Diogo A. Gomes, Edgard A. Pimentel, and
Vardan Voskanyan, *Regularity Theory for Mean-Field Game Systems* (SpringerBriefs in Mathematics,
2016): for a probability measure `m₀` on `ℝ^d` and the flow `Φ_t` of a continuous vector field
`b(x, t)`, the push-forward measure `m_t = Φ_t # m₀` is weakly continuous in `t` and solves the
transport equation `∂_t m + div(b m) = 0`, `m(0) = m₀`, in the sense of distributions.

Because `AnalysisBase.TimeSpaces.CauchyLipschitz` and
`AnalysisBase.FunctionalAnalysis.GlobalCauchyLipschitz` treat autonomous vector fields, we take
the flow `Φ` satisfying `Φ 0 x = x`, `HasDerivAt (fun s => Φ s x) (b (Φ t x) t) t`, and
`Continuous (Φ t)` as explicit hypotheses.

## Main declarations

* `PDEBase.FokkerPlanck.transport_pushforward_solution`: GPV Proposition 1.2 (printed p. 11).
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace PDEBase.FokkerPlanck

section Helpers

variable {d : ℕ}

private lemma partial_hasDerivAt_time {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s => φ x s) (fderiv ℝ (Function.uncurry φ) (x, t) (0, 1)) t := by
  have hF : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (x, t)) (x, t) :=
    (hφ.differentiable one_ne_zero (x, t)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => (x, s)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hF.comp_hasDerivAt t hline

private lemma partial_hasFDerivAt_space {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasFDerivAt (fun y => φ y t)
      ((fderiv ℝ (Function.uncurry φ) (x, t)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) x := by
  have hF : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (x, t)) (x, t) :=
    (hφ.differentiable one_ne_zero (x, t)).hasFDerivAt
  have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact hF.comp x hinl

private lemma deriv_time_eq {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (fun s => φ x s) t = fderiv ℝ (Function.uncurry φ) (x, t) (0, 1) :=
  (partial_hasDerivAt_time hφ x t).deriv

private lemma fderiv_space_apply_eq {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fderiv ℝ (fun y => φ y t) x v = fderiv ℝ (Function.uncurry φ) (x, t) (v, 0) := by
  rw [(partial_hasFDerivAt_space hφ x t).fderiv]
  rfl

private lemma hasDerivAt_comp_flow {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ_deriv : ∀ x t, HasDerivAt (fun s => Φ s x) (b (Φ t x) t) t)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s => φ (Φ s x) s)
      (deriv (fun s => φ (Φ t x) s) t + fderiv ℝ (fun y => φ y t) (Φ t x) (b (Φ t x) t)) t := by
  have hF : HasFDerivAt (Function.uncurry φ)
      (fderiv ℝ (Function.uncurry φ) (Φ t x, t)) (Φ t x, t) :=
    (hφ.differentiable one_ne_zero (Φ t x, t)).hasFDerivAt
  have hpath : HasDerivAt (fun s => (Φ s x, s)) (b (Φ t x) t, (1 : ℝ)) t :=
    (hΦ_deriv x t).prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s => φ (Φ s x) s)
      (fderiv ℝ (Function.uncurry φ) (Φ t x, t) (b (Φ t x) t, (1 : ℝ))) t :=
    hF.comp_hasDerivAt (f := fun s => (Φ s x, s)) t hpath
  have hval : fderiv ℝ (Function.uncurry φ) (Φ t x, t) (b (Φ t x) t, (1 : ℝ)) =
      deriv (fun s => φ (Φ t x) s) t + fderiv ℝ (fun y => φ y t) (Φ t x) (b (Φ t x) t) := by
    rw [deriv_time_eq hφ, fderiv_space_apply_eq hφ]
    have hsplit : ((b (Φ t x) t, (1 : ℝ)) : EuclideanSpace ℝ (Fin d) × ℝ) =
        (0, (1 : ℝ)) + (b (Φ t x) t, 0) := by
      ext <;> simp
    rw [hsplit, map_add]
  exact hval ▸ hcomp

private lemma continuous_rhs {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hb_cont : Continuous (Function.uncurry b))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      deriv (fun s => φ p.1 s) p.2 + fderiv ℝ (fun y => φ y p.2) p.1 (b p.1 p.2)) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      deriv (fun s => φ p.1 s) p.2 + fderiv ℝ (fun y => φ y p.2) p.1 (b p.1 p.2)) =
      fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        fderiv ℝ (Function.uncurry φ) p (0, 1) +
          fderiv ℝ (Function.uncurry φ) p (b p.1 p.2, 0) := by
    ext ⟨x, t⟩
    rw [deriv_time_eq hφ, fderiv_space_apply_eq hφ]
  rw [heq]
  have hfderiv_cont : Continuous (fderiv ℝ (Function.uncurry φ)) :=
    hφ.continuous_fderiv one_ne_zero
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderiv ℝ (Function.uncurry φ) p (0, 1)) :=
    hfderiv_cont.clm_apply continuous_const
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderiv ℝ (Function.uncurry φ) p (b p.1 p.2, 0)) :=
    hfderiv_cont.clm_apply (hb_cont.prodMk continuous_const)
  exact h1.add h2

private lemma rhs_eq_zero_of_not_mem {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hsupp : ∀ t, ∀ x ∉ K, φ x t = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) (t : ℝ) :
    deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t) = 0 := by
  have h1 : deriv (fun s => φ x s) t = 0 := by
    have hconst : (fun s => φ x s) = fun _ => (0 : ℝ) := funext fun s => hsupp s x hx
    rw [hconst, deriv_const]
  have h2 : fderiv ℝ (fun y => φ y t) x = 0 := by
    have hzero : (fun y => φ y t) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hsupp t y hy
    rw [hzero.fderiv_eq, fderiv_const_apply]
  simp [h1, h2]

private lemma exists_bound_on_compact_time
    {g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hg_cont : Continuous (Function.uncurry g))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hg_zero : ∀ t, ∀ x ∉ K, g x t = 0) (a c : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ uIcc a c, ∀ x, ‖g x t‖ ≤ M := by
  have hS : IsCompact (K ×ˢ uIcc a c) := hK.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun t ht x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hM (x, t) ⟨hx, ht⟩).trans (le_max_left M 0)
  · rw [hg_zero t x hx, norm_zero]
    exact le_max_right M 0

end Helpers

/-- **GPV Proposition 1.2 (printed p. 11): Push-forward by a flow solves the transport equation.**

For a probability measure `m₀` on `ℝ^d`, a continuous vector field `b : ℝ^d × ℝ → ℝ^d`, and a flow
`Φ : ℝ → ℝ^d → ℝ^d` solving `∂_t Φ(t, x) = b(Φ(t, x), t)` with `Φ(0, x) = x` and `Φ(t, ·)`
continuous for every `t`, the push-forward measure `m_t = Φ_t # m₀` satisfies:
1. `m 0 = m₀`, and `m t` is a probability measure for every `t`.
2. Weak continuity: `t ↦ ∫ ψ dm_t` is continuous for every bounded continuous `ψ : ℝ^d → ℝ`.
3. Differential form of the transport equation: for every `φ ∈ C¹(ℝ^d × ℝ)` supported in `K × ℝ`
   for some compact `K ⊆ ℝ^d`, both `φ(·, t)` and `∂_t φ(·, t) + D_x φ(·, t)(b(·, t))` are
   integrable with respect to `m t`, and
   `d/dt ∫ φ(x, t) dm_t = ∫ (∂_t φ(x, t) + D_x φ(x, t)(b(x, t))) dm_t`.
4. Distributional form (GPV (1.17)): if additionally `φ(·, T) = 0`, then
   `- ∫₀ᵀ ∫ (∂_t φ(x, t) + D_x φ(x, t)(b(x, t))) dm_t dt = ∫ φ(x, 0) dm₀`.

In GPV Proposition 1.2, `b(x, t)` is assumed Lipschitz in `x` to guarantee the existence and
uniqueness of the flow `Φ_t` of (1.15); here `Φ` is taken as a hypothesis because the library's
global Cauchy–Lipschitz modules treat autonomous vector fields. -/
theorem transport_pushforward_solution {d : ℕ}
    {m₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure m₀]
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hb_cont : Continuous (Function.uncurry b))
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ_zero : ∀ x, Φ 0 x = x)
    (hΦ_deriv : ∀ x t, HasDerivAt (fun s => Φ s x) (b (Φ t x) t) t)
    (hΦ_cont : ∀ t, Continuous (Φ t)) :
    let m : ℝ → Measure (EuclideanSpace ℝ (Fin d)) := fun t => m₀.map (Φ t)
    m 0 = m₀ ∧
      (∀ t, IsProbabilityMeasure (m t)) ∧
      (∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous ψ → (∃ C : ℝ, ∀ x, |ψ x| ≤ C) →
        Continuous (fun t => ∫ x, ψ x ∂(m t))) ∧
      (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
        ContDiff ℝ 1 (Function.uncurry φ) →
        (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ ∀ t, ∀ x ∉ K, φ x t = 0) →
        ∀ t : ℝ,
          Integrable (fun x => φ x t) (m t) ∧
          Integrable (fun x =>
            deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)) (m t) ∧
          HasDerivAt (fun s => ∫ x, φ x s ∂(m s))
            (∫ x, (deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)) ∂(m t)) t) ∧
      (∀ T : ℝ, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
        ContDiff ℝ 1 (Function.uncurry φ) →
        (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ ∀ t, ∀ x ∉ K, φ x t = 0) →
        (∀ x, φ x T = 0) →
        -(∫ t in (0 : ℝ)..T, ∫ x,
          (deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)) ∂(m t)) =
          ∫ x, φ x 0 ∂m₀) := by
  dsimp only
  have hm0 : m₀.map (Φ 0) = m₀ := by
    have hfun : Φ 0 = id := funext hΦ_zero
    rw [hfun, Measure.map_id]
  have hprob : ∀ t, IsProbabilityMeasure (m₀.map (Φ t)) := fun t =>
    ⟨by rw [Measure.map_apply (hΦ_cont t).measurable MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hΦ_t_cont : ∀ x, Continuous (fun t => Φ t x) := fun x =>
    continuous_iff_continuousAt.mpr fun t => (hΦ_deriv x t).continuousAt
  have hweak : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous ψ → (∃ C : ℝ, ∀ x, |ψ x| ≤ C) →
      Continuous (fun t => ∫ x, ψ x ∂(m₀.map (Φ t))) := by
    intro ψ hψ_cont ⟨C, hC⟩
    have hrew : (fun t => ∫ x, ψ x ∂(m₀.map (Φ t))) = fun t => ∫ x, ψ (Φ t x) ∂m₀ := by
      ext t
      exact integral_map (hΦ_cont t).aemeasurable hψ_cont.aestronglyMeasurable
    rw [hrew]
    refine continuous_of_dominated (bound := fun _ => C)
      (fun t => (hψ_cont.comp (hΦ_cont t)).aestronglyMeasurable)
      (fun t => Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC (Φ t x))
      (integrable_const C)
      (Filter.Eventually.of_forall fun x => hψ_cont.comp (hΦ_t_cont x))
  have hdiff : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
      ContDiff ℝ 1 (Function.uncurry φ) →
      (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ ∀ t, ∀ x ∉ K, φ x t = 0) →
      ∀ t : ℝ,
        Integrable (fun x => φ x t) (m₀.map (Φ t)) ∧
        Integrable (fun x =>
          deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)) (m₀.map (Φ t)) ∧
        HasDerivAt (fun s => ∫ x, φ x s ∂(m₀.map (Φ s)))
          (∫ x, (deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t))
            ∂(m₀.map (Φ t))) t := by
    intro φ hφ ⟨K, hK, hsupp⟩ t₀
    have : IsProbabilityMeasure (m₀.map (Φ t₀)) := hprob t₀
    let g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t =>
      deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)
    have hφ_cont : Continuous (Function.uncurry φ) := hφ.continuous
    have hg_cont : Continuous (Function.uncurry g) := continuous_rhs hb_cont hφ
    have hg_zero : ∀ t, ∀ x ∉ K, g x t = 0 := fun t x hx => rhs_eq_zero_of_not_mem hK hsupp hx t
    obtain ⟨M₀, _, hM₀⟩ := exists_bound_on_compact_time hφ_cont hK hsupp t₀ t₀
    obtain ⟨M₁, _, hM₁⟩ := exists_bound_on_compact_time hg_cont hK hg_zero (t₀ - 1) (t₀ + 1)
    have hφ_int_m : Integrable (fun x => φ x t₀) (m₀.map (Φ t₀)) := by
      have hmeas : AEStronglyMeasurable (fun x => φ x t₀) (m₀.map (Φ t₀)) :=
        (hφ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      exact Integrable.of_bound hmeas M₀ (Filter.Eventually.of_forall fun x =>
        hM₀ t₀ (left_mem_uIcc) x)
    have hg_int_m : Integrable (fun x => g x t₀) (m₀.map (Φ t₀)) := by
      have hmeas : AEStronglyMeasurable (fun x => g x t₀) (m₀.map (Φ t₀)) :=
        (hg_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      have ht₀_mem : t₀ ∈ uIcc (t₀ - 1) (t₀ + 1) := by
        rw [uIcc_of_le (by linarith)]
        exact ⟨by linarith, by linarith⟩
      exact Integrable.of_bound hmeas M₁ (Filter.Eventually.of_forall fun x => hM₁ t₀ ht₀_mem x)
    have hrew_lhs : (fun s => ∫ x, φ x s ∂(m₀.map (Φ s))) = fun s => ∫ x, φ (Φ s x) s ∂m₀ := by
      ext s
      exact integral_map (hΦ_cont s).aemeasurable
        (hφ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have hrew_rhs : ∫ x, g x t₀ ∂(m₀.map (Φ t₀)) = ∫ x, g (Φ t₀ x) t₀ ∂m₀ :=
      integral_map (hΦ_cont t₀).aemeasurable
        (hg_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have hφ_int_0 : Integrable (fun x => φ (Φ t₀ x) t₀) m₀ := by
      have hmeas : AEStronglyMeasurable (fun x => φ (Φ t₀ x) t₀) m₀ :=
        (hφ_cont.comp ((hΦ_cont t₀).prodMk continuous_const)).aestronglyMeasurable
      exact Integrable.of_bound hmeas M₀ (Filter.Eventually.of_forall fun x =>
        hM₀ t₀ (left_mem_uIcc) (Φ t₀ x))
    have hderiv_param := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x => φ (Φ s x) s)
      (F' := fun s x => g (Φ s x) s)
      (s := ball t₀ 1) (x₀ := t₀) (μ := m₀) (bound := fun _ => M₁)
      (ball_mem_nhds t₀ zero_lt_one)
      (Filter.Eventually.of_forall fun s =>
        (hφ_cont.comp ((hΦ_cont s).prodMk continuous_const)).aestronglyMeasurable)
      hφ_int_0
      ((hg_cont.comp ((hΦ_cont t₀).prodMk continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x s hs => by
        have hs_mem : s ∈ uIcc (t₀ - 1) (t₀ + 1) := by
          rw [uIcc_of_le (by linarith)]
          rw [mem_ball, Real.dist_eq, abs_lt] at hs
          exact ⟨by linarith, by linarith⟩
        exact hM₁ s hs_mem (Φ s x))
      (integrable_const M₁)
      (Filter.Eventually.of_forall fun x s _ => hasDerivAt_comp_flow hΦ_deriv hφ x s)
    refine ⟨hφ_int_m, hg_int_m, ?_⟩
    rw [hrew_lhs, hrew_rhs]
    exact hderiv_param.2
  refine ⟨hm0, hprob, hweak, hdiff, ?_⟩
  intro T φ hφ ⟨K, hK, hsupp⟩ hφT
  let g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t =>
    deriv (fun s => φ x s) t + fderiv ℝ (fun y => φ y t) x (b x t)
  have hg_cont : Continuous (Function.uncurry g) := continuous_rhs hb_cont hφ
  have hg_zero : ∀ t, ∀ x ∉ K, g x t = 0 := fun t x hx => rhs_eq_zero_of_not_mem hK hsupp hx t
  obtain ⟨M, _, hM⟩ := exists_bound_on_compact_time hg_cont hK hg_zero 0 T
  have hcont_rhs_int : ContinuousOn (fun t => ∫ x, g x t ∂(m₀.map (Φ t))) (uIcc 0 T) := by
    have hrew : (fun t => ∫ x, g x t ∂(m₀.map (Φ t))) = fun t => ∫ x, g (Φ t x) t ∂m₀ := by
      ext t
      exact integral_map (hΦ_cont t).aemeasurable
        (hg_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    rw [hrew]
    refine continuousOn_of_dominated (bound := fun _ => M)
      (fun t _ => (hg_cont.comp ((hΦ_cont t).prodMk continuous_const)).aestronglyMeasurable)
      (fun t ht => Filter.Eventually.of_forall fun x => hM t ht (Φ t x))
      (integrable_const M)
      (Filter.Eventually.of_forall fun x =>
        (hg_cont.comp ((hΦ_t_cont x).prodMk continuous_id)).continuousOn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => ∫ x, φ x s ∂(m₀.map (Φ s)))
    (f' := fun t => ∫ x, g x t ∂(m₀.map (Φ t)))
    (a := (0 : ℝ)) (b := T)
    (fun t _ => (hdiff φ hφ ⟨K, hK, hsupp⟩ t).2.2)
    hcont_rhs_int.intervalIntegrable
  have hT_zero : ∫ x, φ x T ∂(m₀.map (Φ T)) = 0 := by
    simp [hφT]
  rw [hT_zero, hm0, zero_sub] at hftc
  linarith

end PDEBase.FokkerPlanck

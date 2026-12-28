/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DiffusionMarkovProperty
import AnalysisBase.Stochastic.ItoDiffusionBasic
import AnalysisBase.Stochastic.ProcessLaw
import AnalysisBase.Stochastic.SDEGlobalSolution
import AnalysisBase.Stochastic.SDEUniqueness
import AnalysisBase.Stochastic.WeakUniqueness

/-! # Itô diffusions: existence, uniqueness, time-homogeneity and the Markov property

Øksendal, *Stochastic Differential Equations*, Section 7.1, for the Itô diffusions of
Definition 7.1.1: solutions `X^{s,x}` of `dX_t = b(X_t) dt + σ(X_t) dB_t`, `t ≥ s`, `X_s = x`
(7.1.4), with Lipschitz `b` and `σ` (7.1.5).

* By (7.1.6) (`IsItoDiffusion.shift` and `IsItoDiffusion.of_shift`), the diffusions started at time
  `s` for `B` and `ℱ` are those started at time `0` for `B_{s+v} - B_s` and `ℱ_{s+v}`, shifted by
  `s`. So everything reduces to starting time `0`.
* A diffusion started at time `0` is a solution on `[0, T]` for every `T`. Existence is
  `exists_forall_isSDESolution`, which glues the solutions of Theorem 5.2.1 on the intervals
  `[0, N]`. Uniqueness is that of Theorem 5.2.1 (`ae_eq_of_isSDESolution`) on each `[0, N]`.
* Time-homogeneity is weak uniqueness (Lemma 5.3.1, `map_eq_map_of_isSDESolution`) on `[0, T]`, for
  the finitely many times at which two laws on the path space have to be compared.
* The Markov property is Theorem 7.1.2 on the horizon `[0, t + h]`.

## Main results

* `AnalysisBase.Stochastic.exists_isItoDiffusion`: existence, from every point at every time.
* `AnalysisBase.Stochastic.ae_eq_of_isItoDiffusion`: uniqueness, up to a null set.
* `AnalysisBase.Stochastic.exists_isItoDiffusion_shift`: (7.1.6).
* `AnalysisBase.Stochastic.map_eq_map_of_isItoDiffusion`: time-homogeneity.
* `AnalysisBase.Stochastic.condExp_comp_ae_eq_of_isItoDiffusion`: the Markov property (7.1.8). -/

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Existence of Itô diffusions** (Øksendal, after Definition 7.1.1): let `b` and `σ` satisfy
(7.1.5), and let `B` be an `m`-dimensional Brownian motion for `ℱ`. For every time `s` and point `x`
there is an Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t`, `t ≥ s`, `X_s = x`. -/
theorem exists_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {D : ℝ}
    (hD : ∀ x y, ‖b x - b y‖ + Real.sqrt (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ D * ‖x - y‖)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), IsItoDiffusion X b σ s x B ℱ P := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨C, hC⟩ := exists_growth_of_lipschitz hD
  obtain ⟨hbm, hσm⟩ := measurable_of_lipschitz hD
  -- the diffusion from time `0` for the restarted Brownian motion
  obtain ⟨Y, hY⟩ := exists_forall_isSDESolution (hB.shift s) (measurable_uncurry_shift_sub hBm)
    (ae_continuous_shift_sub hBc) hbm hσm (fun _ ↦ ⟨C, fun _ _ ↦ hC⟩) (fun _ ↦ ⟨D, fun _ _ ↦ hD⟩)
    (Z := fun _ ↦ x) measurable_const (by simp)
  exact ⟨_, IsItoDiffusion.of_shift hB hBm hBc (isItoDiffusion_of_forall_isSDESolution hD
    (hB.shift s) (measurable_uncurry_shift_sub hBm) (ae_continuous_shift_sub hBc) hY)⟩

/-- **Uniqueness of Itô diffusions** (Øksendal, after Definition 7.1.1): two Itô diffusions with the
same coefficients, Brownian motion and filtration, started at the same point `x` at the same time
`s`, agree at all times `t ≥ s`, almost surely. -/
theorem ae_eq_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {s : ℝ≥0}
    {x : EuclideanSpace ℝ (Fin n)} {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ s x B ℱ P) (hX' : IsItoDiffusion X' b σ s x B ℱ P) :
    ∀ᵐ ω ∂P, ∀ t ≥ s, X t ω = X' t ω := by
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  obtain ⟨C, hC⟩ := exists_growth_of_lipschitz hD
  obtain ⟨hbm, hσm⟩ := measurable_of_lipschitz hD
  have h : ∀ N : ℕ, ∀ᵐ ω ∂P, ∀ v ≤ (N : ℝ≥0), X (s + v) ω = X' (s + v) ω := fun N ↦
    ae_eq_of_isSDESolution (hX.brownian.shift s) hbm hσm (fun _ _ ↦ hC) (fun _ _ ↦ hD)
      (hX.shift.isSDESolution N) (hX'.shift.isSDESolution N)
  filter_upwards [ae_all_iff.2 h] with ω hω t ht
  obtain ⟨v, rfl⟩ := exists_add_of_le ht
  obtain ⟨N, hN⟩ := exists_nat_ge v
  exact hω N v hN

/-- **A diffusion seen from its starting time** (Øksendal, (7.1.6)): if `X` is the Itô diffusion
started at `x` at time `s`, then `v ↦ X_{s+v}` is the Itô diffusion with the same coefficients
started at `x` at time `0`, for the Brownian motion `v ↦ B_{s+v} - B_s` and the filtration
`v ↦ ℱ_{s+v}`. -/
theorem exists_isItoDiffusion_shift {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {s : ℝ≥0}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ s x B ℱ P) :
    ∃ 𝒢 : Filtration ℝ≥0 mΩ, (∀ v, 𝒢 v = ℱ (s + v)) ∧
      IsItoDiffusion (fun v ω ↦ X (s + v) ω) b σ 0 x (fun v ω ↦ B (s + v) ω - B s ω) 𝒢 P := by
  exact ⟨shiftFiltration ℱ s, fun _ ↦ rfl, hX.shift⟩

/-- **Itô diffusions are time-homogeneous** (Øksendal, after (7.1.6)): let `X` and `X'` be Itô
diffusions with the same coefficients, started at the same point `x` at times `s` and `s'`,
possibly on different probability spaces. Then `{X_{s+h}}_{h≥0}` and `{X'_{s'+h}}_{h≥0}` have the
same law, as random elements of the space of all paths `ℝ≥0 → ℝⁿ` with the product σ-algebra, that
is, the same finite-dimensional distributions. The book's case is `s' = 0`. -/
theorem map_eq_map_of_isItoDiffusion {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {s s' : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {X' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)} (hX : IsItoDiffusion X b σ s x B ℱ P)
    (hX' : IsItoDiffusion X' b σ s' x B' ℱ' P') :
    P.map (fun ω h ↦ X (s + h) ω) = P'.map (fun ω h ↦ X' (s' + h) ω) := by
  have hP := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hP' := hX'.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  obtain ⟨C, hC⟩ := exists_growth_of_lipschitz hD
  obtain ⟨hbm, hσm⟩ := measurable_of_lipschitz hD
  have h₁ := hX.shift
  have h₂ := hX'.shift
  have hm₁ : ∀ h, Measurable (X (s + h)) := fun h ↦ hX.measurable.of_uncurry_left
  have hm₂ : ∀ h, Measurable (X' (s' + h)) := fun h ↦ hX'.measurable.of_uncurry_left
  refine map_eq_map_of_forall_finset (measurable_pi_iff.2 hm₁) (measurable_pi_iff.2 hm₂)
    fun I ↦ ?_
  -- weak uniqueness at the times of the finite set `I`, listed by `Fin I.card`
  have hw := map_eq_map_of_isSDESolution hbm hσm (T := I.sup id) (fun _ _ ↦ hC) (fun _ _ ↦ hD)
    h₁.brownian h₁.measurable_brownian h₁.ae_continuous_brownian (Z := fun _ ↦ x) measurable_const
    (by simp) (h₁.isSDESolution _) h₂.brownian h₂.measurable_brownian h₂.ae_continuous_brownian
    (Z' := fun _ ↦ x) measurable_const (by simp [Measure.map_const]) (h₂.isSDESolution _)
    (fun k ↦ (I.equivFin.symm k : ℝ≥0))
    fun k ↦ Finset.le_sup (f := id) (I.equivFin.symm k).2
  have hre : Measurable fun (y : Fin I.card → EuclideanSpace ℝ (Fin n)) (i : I) ↦
      y (I.equivFin i) := measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  have hw' := congrArg (Measure.map fun (y : Fin I.card → EuclideanSpace ℝ (Fin n)) (i : I) ↦
    y (I.equivFin i)) hw
  rw [Measure.map_map hre (measurable_pi_iff.2 fun k ↦ hm₁ _),
    Measure.map_map hre (measurable_pi_iff.2 fun k ↦ hm₂ _)] at hw'
  simpa [Function.comp_def] using hw'

/-- **The Markov property for Itô diffusions** (Øksendal, Theorem 7.1.2): let `X` be the Itô
diffusion started at `x` at time `0`, and let `Y y`, `y ∈ ℝⁿ`, be Itô diffusions with the same
coefficients, `Y y` started at `y` at time `0`, on one probability space `(Ω', P')`. Then
`E[f(X_{t+h}) | ℱ_t](ω) = E'[f(Y y h)]` at `y = X_t(ω)` (7.1.8), for almost every `ω`, for every
bounded Borel function `f` and all `t, h ≥ 0`. The right side is the book's `E^{X_t(ω)}[f(X_h)]`. -/
theorem condExp_comp_ae_eq_of_isItoDiffusion {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ y, |f y| ≤ M)
    (t h : ℝ≥0) :
    P[fun ω ↦ f (X (t + h) ω) | ℱ t] =ᵐ[P] fun ω ↦ ∫ ω', f (Y (X t ω) h ω') ∂P' := by
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  exact condExp_comp_ae_eq_of_isSDESolution hD hX.brownian hX.measurable_brownian
    hX.ae_continuous_brownian (hX.isSDESolution (t + h)) (hY 0).brownian
    (hY 0).measurable_brownian (hY 0).ae_continuous_brownian (fun y ↦ (hY y).isSDESolution h) hf hfb
    le_rfl le_rfl

end AnalysisBase.Stochastic

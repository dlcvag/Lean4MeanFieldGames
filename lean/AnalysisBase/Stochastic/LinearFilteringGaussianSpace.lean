/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFiltering
import AnalysisBase.Stochastic.BrownianMotionGaussian
import AnalysisBase.Stochastic.FilteredBrownianMotionLaw
import AnalysisBase.Stochastic.GaussianSpace

/-! # The Gaussian space of the linear filtering problem

Groundwork for Øksendal, *Stochastic Differential Equations*, Lemma 6.2.3: in the linear filtering
problem (6.2.3)–(6.2.4), `(X_t, Z_t)` is a Gaussian process. Let `𝓗` be the closure in `L²(P)` of
the linear span of `1`, `X_0` and the noises `U_s`, `V_s`, `s ≥ 0`. This file shows that every
element of `𝓗` is a Gaussian random variable.

An element of the span is, almost everywhere, `c₀ + c₁ X_0 + Σᵢ (aᵢ U_{tᵢ} + bᵢ V_{tᵢ})` for
finitely many times `tᵢ`. With `W_t = (U_t, V_t)`, this is a continuous linear function of the
pair `(X_0, (W_{t₁}, …, W_{t_k}))` plus a constant. The vector `(W_{t₁}, …, W_{t_k})` is Gaussian,
since the 2-dimensional Brownian motion `W` is a Gaussian process, and it is independent of `X_0`,
which is Gaussian and `ℱ_0`-measurable, so the pair is jointly Gaussian
(`ProbabilityTheory.IndepFun.hasGaussianLaw`). The closure of the span is then Gaussian by
Theorem A.7, through `hasGaussianLaw_of_mem_topologicalClosure`.

## Main definitions

* `AnalysisBase.Stochastic.linearFilteringGenerators`: the classes in `L²(P)` of `1`, `X_0`, `U_s`
  and `V_s`.

## Main results

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.hasGaussianLaw_of_mem_closure_span`: every
  element of the closure in `L²(P)` of the span of `1`, `X_0`, `U_s` and `V_s` is Gaussian. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- The generators of the Gaussian space of the linear filtering problem: the classes in `L²(P)`
of `1`, of `X₀`, and of `U_s`, `V_s` for `s ≥ 0`. -/
def linearFilteringGenerators {Ω : Type*} {mΩ : MeasurableSpace Ω} (X₀ : Ω → ℝ)
    (U V : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Set (Lp ℝ 2 P) :=
  {Y | (Y : Ω → ℝ) =ᵐ[P] (fun _ ↦ 1) ∨ (Y : Ω → ℝ) =ᵐ[P] X₀ ∨ (∃ s, (Y : Ω → ℝ) =ᵐ[P] U s) ∨
    ∃ s, (Y : Ω → ℝ) =ᵐ[P] V s}

/-- A translate of a Gaussian random variable is Gaussian. -/
private lemma hasGaussianLaw_add_const {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {f : Ω → E}
    (hf : HasGaussianLaw f P) (c : E) :
    HasGaussianLaw (fun ω ↦ f ω + c) P := by
  have hc : Measurable fun x : E ↦ x + c := by fun_prop
  refine ⟨hc.comp_aemeasurable hf.aemeasurable, ?_⟩
  have := hf.isGaussian_map
  have h : P.map (fun ω ↦ f ω + c) = (P.map f).map (fun x ↦ x + c) :=
    (AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hf.aemeasurable).symm
  rw [h]
  infer_instance

/-- An element of the span of the generators is, almost everywhere,
`c₀ + c₁ X₀ + Σᵢ (aᵢ U_{tᵢ} + bᵢ V_{tᵢ})` for finitely many times `tᵢ`. -/
private lemma exists_ae_eq_affine_of_mem_span {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X₀ : Ω → ℝ} {U V : ℝ≥0 → Ω → ℝ} {Y : Lp ℝ 2 P}
    (hY : Y ∈ Submodule.span ℝ (linearFilteringGenerators X₀ U V P)) :
    ∃ (c₀ c₁ : ℝ) (k : ℕ) (t : Fin k → ℝ≥0) (a b : Fin k → ℝ),
      (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ c₀ + c₁ * X₀ ω + ∑ i, (a i * U (t i) ω + b i * V (t i) ω) := by
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    rcases hY with h | h | ⟨s, h⟩ | ⟨s, h⟩
    · refine ⟨1, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      filter_upwards [h] with ω hω
      rw [hω]
      simp
    · refine ⟨0, 1, 0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      filter_upwards [h] with ω hω
      rw [hω]
      simp
    · refine ⟨0, 0, 1, fun _ ↦ s, fun _ ↦ 1, fun _ ↦ 0, ?_⟩
      filter_upwards [h] with ω hω
      rw [hω]
      simp
    · refine ⟨0, 0, 1, fun _ ↦ s, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
      filter_upwards [h] with ω hω
      rw [hω]
      simp
  | zero =>
    refine ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    rw [hω]
    simp
  | add Y₁ Y₂ _ _ h₁ h₂ =>
    obtain ⟨c₀, c₁, k, t, a, b, e₁⟩ := h₁
    obtain ⟨d₀, d₁, l, s, a', b', e₂⟩ := h₂
    refine ⟨c₀ + d₀, c₁ + d₁, k + l, Fin.append t s, Fin.append a a', Fin.append b b', ?_⟩
    filter_upwards [Lp.coeFn_add Y₁ Y₂, e₁, e₂] with ω h h₁ h₂
    rw [h, Pi.add_apply, h₁, h₂, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  | smul r Y _ h =>
    obtain ⟨c₀, c₁, k, t, a, b, e⟩ := h
    refine ⟨r * c₀, r * c₁, k, t, fun i ↦ r * a i, fun i ↦ r * b i, ?_⟩
    filter_upwards [Lp.coeFn_smul r Y, e] with ω h h'
    have hs : ∀ i, r * (a i * U (t i) ω + b i * V (t i) ω) =
        r * a i * U (t i) ω + r * b i * V (t i) ω := fun i ↦ by ring
    rw [h, Pi.smul_apply, h', smul_eq_mul, mul_add, Finset.mul_sum]
    simp only [hs]
    ring

/-- In the linear filtering problem, `c₀ + c₁ X₀ + Σᵢ (aᵢ U_{tᵢ} + bᵢ V_{tᵢ})` is Gaussian. -/
private lemma IsLinearFilteringProblem.hasGaussianLaw_affine {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (c₀ c₁ : ℝ)
    {k : ℕ} (t : Fin k → ℝ≥0) (a b : Fin k → ℝ) :
    HasGaussianLaw (fun ω ↦ c₀ + c₁ * X 0 ω + ∑ i, (a i * U (t i) ω + b i * V (t i) ω)) P := by
  -- `(W_{t₁}, …, W_{t_k})` is Gaussian, for the 2-dimensional Brownian motion `W = (U, V)`
  have hW : HasGaussianLaw (fun ω (i : Fin k) ↦ !₂[U (t i) ω, V (t i) ω]) P :=
    (((h.brownian.toIsPreBrownianMotion.isGaussianProcess.comp_right t).hasGaussianLaw
      Finset.univ).map_fun (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj
        (R := ℝ) (φ := fun _ ↦ EuclideanSpace ℝ (Fin 2))
        (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin k))))).congr
      (ae_of_all _ fun _ ↦ rfl)
  -- `X₀` is independent of `(W_{t₁}, …, W_{t_k})`, so the pair is Gaussian
  have hpair : HasGaussianLaw (fun ω ↦ (X 0 ω, fun i ↦ !₂[U (t i) ω, V (t i) ω])) P :=
    IndepFun.hasGaussianLaw h.hasGaussianLaw_initial hW
      (h.brownian.indepFun_initial (h.system.adapted 0) t)
  let π : Fin k → Fin 2 → ℝ × (Fin k → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ := fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) i).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin k → EuclideanSpace ℝ (Fin 2))))
  let Λ : ℝ × (Fin k → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    c₁ • ContinuousLinearMap.fst ℝ ℝ (Fin k → EuclideanSpace ℝ (Fin 2)) +
      ∑ i, (a i • π i 0 + b i • π i 1)
  refine (hasGaussianLaw_add_const (hpair.map_fun Λ) c₀).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Fin.isValue, add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
    sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Λ, π]
  ring

/-- **The Gaussian space of the linear filtering problem** (groundwork for Øksendal,
Lemma 6.2.3): in the linear filtering problem (6.2.3)–(6.2.4), every element of the closure in
`L²(P)` of the linear span of `1`, `X_0` and the noises `U_s`, `V_s`, `s ≥ 0`, is a Gaussian
random variable. -/
theorem IsLinearFilteringProblem.hasGaussianLaw_of_mem_closure_span {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {Y : Lp ℝ 2 P}
    (hY : Y ∈ (Submodule.span ℝ (linearFilteringGenerators (X 0) U V P)).topologicalClosure) :
    HasGaussianLaw (Y : Ω → ℝ) P := by
  have := h.brownian.toIsPreBrownianMotion.isProbabilityMeasure
  refine hasGaussianLaw_of_mem_topologicalClosure (fun Y hY ↦ ?_) hY
  obtain ⟨c₀, c₁, k, t, a, b, e⟩ := exists_ae_eq_affine_of_mem_span hY
  exact (h.hasGaussianLaw_affine c₀ c₁ t a b).congr e.symm

end AnalysisBase.Stochastic

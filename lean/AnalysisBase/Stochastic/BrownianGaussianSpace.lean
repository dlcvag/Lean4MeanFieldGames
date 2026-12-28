/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.AffineClosedSpan
import AnalysisBase.Stochastic.BrownianMotionGaussian
import AnalysisBase.Stochastic.FilteredBrownianMotionLaw

/-! # The Gaussian space of a normal initial vector and a Brownian motion

Groundwork for Øksendal, *Stochastic Differential Equations*, Section 6.3. Let `W` be a
`q`-dimensional Brownian motion for a filtration `ℱ`, and `X₀` a normal random vector in `ℝⁿ` that
is `ℱ_0`-measurable. This file shows that every element of the closed span in `L²(P)` of `1`, the
coordinates of `X₀` and the coordinates `W_s^l`, `s ≥ 0`, is a Gaussian random variable. It is the
multidimensional form of
`AnalysisBase.Stochastic.IsLinearFilteringProblem.hasGaussianLaw_of_mem_closure_span`, with the
same proof: a finite linear combination of the generators is a constant plus a continuous linear
function of the pair `(X₀, (W_{t₁}, …, W_{t_k}))`, which is Gaussian because `X₀` and
`(W_{t₁}, …, W_{t_k})` are independent and Gaussian, and limits in `L²(P)` of Gaussian variables
are Gaussian (Theorem A.7).

## Main results

* `AnalysisBase.Stochastic.IsFilteredPreBrownianMotion.hasGaussianLaw_of_mem_affineClosedSpan` -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- A translate of a Gaussian random variable is Gaussian. (A copy of the private
`hasGaussianLaw_add_const` of `AnalysisBase.Stochastic.LinearFilteringGaussianSpace`.) -/
private lemma hasGaussianLaw_add_const_bgs {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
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

/-- An element of the span of `1` and a family `V` of random variables is, almost everywhere,
`c₀ + Σ_j c_j V_{a_j}` for finitely many indices `a_j`. (Adapted from the private
`exists_ae_eq_affine_of_mem_span` of `AnalysisBase.Stochastic.LinearFilteringGaussianSpace`.) -/
private lemma exists_ae_eq_affine_of_mem_span_bgs {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {V : α → Ω → ℝ} {Y : Lp ℝ 2 P}
    (hY : Y ∈ Submodule.span ℝ {Y : Lp ℝ 2 P | (Y : Ω → ℝ) =ᵐ[P] (fun _ ↦ (1 : ℝ)) ∨
      ∃ a, (Y : Ω → ℝ) =ᵐ[P] V a}) :
    ∃ (c₀ : ℝ) (k : ℕ) (a : Fin k → α) (c : Fin k → ℝ),
      (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ c₀ + ∑ j, c j * V (a j) ω := by
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    rcases hY with h | ⟨a, h⟩
    · refine ⟨1, 0, Fin.elim0, Fin.elim0, ?_⟩
      filter_upwards [h] with ω hω
      rw [hω]
      simp
    · refine ⟨0, 1, fun _ ↦ a, fun _ ↦ 1, ?_⟩
      filter_upwards [h] with ω hω
      rw [hω]
      simp
  | zero =>
    refine ⟨0, 0, Fin.elim0, Fin.elim0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    rw [hω]
    simp
  | add Y₁ Y₂ _ _ h₁ h₂ =>
    obtain ⟨c₀, k, a, c, e₁⟩ := h₁
    obtain ⟨d₀, l, b, d, e₂⟩ := h₂
    refine ⟨c₀ + d₀, k + l, Fin.append a b, Fin.append c d, ?_⟩
    filter_upwards [Lp.coeFn_add Y₁ Y₂, e₁, e₂] with ω h h₁ h₂
    rw [h, Pi.add_apply, h₁, h₂, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  | smul r Y _ h =>
    obtain ⟨c₀, k, a, c, e⟩ := h
    refine ⟨r * c₀, k, a, fun j ↦ r * c j, ?_⟩
    filter_upwards [Lp.coeFn_smul r Y, e] with ω h h'
    rw [h, Pi.smul_apply, h', smul_eq_mul, mul_add, Finset.mul_sum]
    simp only [mul_assoc]

/-- A constant plus a linear combination of finitely many coordinates of `X₀` and of `W_s^l`,
`s ≥ 0`, is Gaussian, for `X₀` normal and `ℱ_0`-measurable and `W` a Brownian motion for `ℱ`: it is
a constant plus a continuous linear function of the pair `(X₀, (W_{t₁}, …, W_{t_k}))`. -/
private lemma IsFilteredPreBrownianMotion.hasGaussianLaw_affine_bgs {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {n q : ℕ} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin q)}
    {ℱ : Filtration ℝ≥0 mΩ} (hW : IsFilteredPreBrownianMotion W ℱ P)
    {X₀ : Ω → EuclideanSpace ℝ (Fin n)} (hX₀m : Measurable[ℱ 0] X₀) (hX₀ : HasGaussianLaw X₀ P)
    (c₀ : ℝ) {k : ℕ} (a : Fin k → Fin n ⊕ ℝ≥0 × Fin q) (c : Fin k → ℝ) :
    HasGaussianLaw (fun ω ↦ c₀ + ∑ j, c j * Sum.elim (fun (i : Fin n) ω ↦ X₀ ω i)
      (fun (b : ℝ≥0 × Fin q) ω ↦ W b.1 ω b.2) (a j) ω) P := by
  -- the times `t_j` of the terms `W_{t_j}^l`, and `0` for the coordinates of `X₀`
  let t : Fin k → ℝ≥0 := fun j ↦ Sum.elim (fun _ ↦ 0) Prod.fst (a j)
  -- `(W_{t₁}, …, W_{t_k})` is Gaussian
  have hWt : HasGaussianLaw (fun ω (j : Fin k) ↦ W (t j) ω) P :=
    (((hW.toIsPreBrownianMotion.isGaussianProcess.comp_right t).hasGaussianLaw
      Finset.univ).map_fun (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj
        (R := ℝ) (φ := fun _ ↦ EuclideanSpace ℝ (Fin q))
        (⟨j, Finset.mem_univ j⟩ : (Finset.univ : Finset (Fin k))))).congr
      (ae_of_all _ fun _ ↦ rfl)
  -- `X₀` is independent of `(W_{t₁}, …, W_{t_k})`, so the pair is Gaussian
  have hpair : HasGaussianLaw (fun ω ↦ (X₀ ω, fun j ↦ W (t j) ω)) P :=
    IndepFun.hasGaussianLaw hX₀ hWt (hW.indepFun_initial hX₀m t)
  -- the `j`-th term as a continuous linear function of the pair
  let π : Fin k → EuclideanSpace ℝ (Fin n) × (Fin k → EuclideanSpace ℝ (Fin q)) →L[ℝ] ℝ :=
    fun j ↦ Sum.elim
      (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (Fin n)) (Fin k → EuclideanSpace ℝ (Fin q))))
      (fun b ↦ (EuclideanSpace.proj (𝕜 := ℝ) b.2).comp ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin k ↦ EuclideanSpace ℝ (Fin q)) j).comp (ContinuousLinearMap.snd ℝ
          (EuclideanSpace ℝ (Fin n)) (Fin k → EuclideanSpace ℝ (Fin q)))))
      (a j)
  have hπ : ∀ j ω, π j (X₀ ω, fun j ↦ W (t j) ω) = Sum.elim (fun (i : Fin n) ω ↦ X₀ ω i)
      (fun (b : ℝ≥0 × Fin q) ω ↦ W b.1 ω b.2) (a j) ω := by
    intro j ω
    rcases h : a j with i | ⟨s, l⟩ <;> simp [π, t, h]
  refine (hasGaussianLaw_add_const_bgs (hpair.map_fun (∑ j, c j • π j)) c₀).congr
    (ae_of_all _ fun ω ↦ ?_)
  simp only [sum_apply, smul_apply, smul_eq_mul, hπ]
  ring

/-- **The Gaussian space of a normal initial vector and a Brownian motion** (groundwork for
Øksendal, Theorem 6.3.1): let `W` be a `q`-dimensional Brownian motion for `ℱ`, and `X₀` a normal
random vector in `ℝⁿ` that is `ℱ_0`-measurable. Every element of the closed span in `L²(P)` of `1`,
the coordinates of `X₀` and the `W_s^l`, `s ≥ 0`, is a Gaussian random variable. -/
theorem IsFilteredPreBrownianMotion.hasGaussianLaw_of_mem_affineClosedSpan {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n q : ℕ}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin q)} {ℱ : Filtration ℝ≥0 mΩ}
    (hW : IsFilteredPreBrownianMotion W ℱ P) {X₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hX₀m : Measurable[ℱ 0] X₀) (hX₀ : HasGaussianLaw X₀ P) {Y : Lp ℝ 2 P}
    (hY : Y ∈ affineClosedSpan (Sum.elim (fun (i : Fin n) ω ↦ X₀ ω i)
      (fun (a : ℝ≥0 × Fin q) ω ↦ W a.1 ω a.2)) P) :
    HasGaussianLaw (Y : Ω → ℝ) P := by
  rw [affineClosedSpan] at hY
  refine hasGaussianLaw_of_mem_topologicalClosure (fun Y hY ↦ ?_) hY
  obtain ⟨c₀, k, a, c, e⟩ := exists_ae_eq_affine_of_mem_span_bgs hY
  exact (hW.hasGaussianLaw_affine_bgs hX₀m hX₀ c₀ a c).congr e.symm

end AnalysisBase.Stochastic

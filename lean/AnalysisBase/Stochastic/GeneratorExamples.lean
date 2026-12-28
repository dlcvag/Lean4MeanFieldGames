/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.Generator
import AnalysisBase.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.ItoIntegralWLinear
import AnalysisBase.Stochastic.ItoProcessMultidimBrownian

/-! # The generators of Brownian motion and of its graph

Øksendal, *Stochastic Differential Equations*, Examples 7.3.4 and 7.3.5: the `n`-dimensional
Brownian motion `x + B_t` is the Itô diffusion `dX = dB`, with generator `½ Δ`, and the graph
`(t_0 + t, x_0 + B_t)` of a one-dimensional Brownian motion is an Itô diffusion in `ℝ²`, whose
generator is the heat operator `∂f/∂t + ½ ∂²f/∂x²`.

**Proof.** In both examples the process is compared with the diffusion `Z` that
`exists_isItoDiffusion` gives for the same coefficients. For each time, the integral equation
of the process holds almost surely, since `∫_0^t 1 dB = B_t` and `∫_0^t 0 dB = 0` almost surely
and `B_0 = 0` almost surely. Then `Z_t` and the process agree almost surely at each time, and
Tonelli's theorem passes the finite `L²(dt ⊗ P)` bound of `Z` to the process. The other fields
are measurability, adaptedness and continuity of a constant plus `B`, with the coordinates put
together in `ℝ²` for the graph. The generators come from `hasGeneratorAt_of_isItoDiffusion`.
The operator is `½ Δ` by Mathlib's formula for `Δ` in an orthonormal basis, and the heat operator
by the chain rule along the lines `t ↦ (t, x_0)` and `y ↦ (t_0, y)`.

## Main results

* `AnalysisBase.Stochastic.isItoDiffusion_add_brownian`,
  `AnalysisBase.Stochastic.hasGeneratorAt_add_brownian`: Example 7.3.4.
* `AnalysisBase.Stochastic.isItoDiffusion_graph_brownian`,
  `AnalysisBase.Stochastic.hasGeneratorAt_graph_brownian`: Example 7.3.5. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Laplacian

namespace AnalysisBase.Stochastic

/-- A jointly measurable process that agrees almost surely at each time with an Itô diffusion `Z`
has the same finite `L²(dt ⊗ P)` norm on `[s, T]`, by Tonelli's theorem. -/
private lemma lintegral_sq_lt_top_of_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {s : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hZ : IsItoDiffusion Z b σ s x B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (h : ∀ t, X t =ᵐ[P] Z t) (T : ℝ≥0) :
    ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume s T) ∂P < ∞ := by
  have : IsProbabilityMeasure P := hZ.brownian.iIndepFun_coord.isProbabilityMeasure
  have hmX : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ≥0) ↦ ‖X t ω‖ₑ ^ 2) :=
    (hXm.comp measurable_swap).enorm.pow_const 2
  have hmZ : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ≥0) ↦ ‖Z t ω‖ₑ ^ 2) :=
    (hZ.measurable.comp measurable_swap).enorm.pow_const 2
  have hz := hZ.lintegral_sq_lt_top T
  rw [lintegral_lintegral_swap hmZ.aemeasurable] at hz
  rw [lintegral_lintegral_swap hmX.aemeasurable]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun t ↦ ?_)) hz
  exact lintegral_congr_ae ((h t).mono fun ω hω ↦ by simp only [hω])

/-- For a `C²` function, the derivative of `y ↦ f'(y) e` in the direction `e'` is `f''(x) e' e`. -/
private lemma fderiv_fderiv_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x e e' : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y e) x e' = fderiv ℝ (fderiv ℝ f) x e' e := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  rw [fderiv_clm_apply hd (differentiableAt_const e)]
  simp

/-- For a `C²` function on `ℝⁿ`, the operator of `dX = dB` is `½ Δ`. -/
private lemma diffusionOperator_brownian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    diffusionOperator (fun _ ↦ 0) (fun _ i j ↦ if i = j then (1 : ℝ) else 0) f x = Δ f x / 2 := by
  have h1 : diffusionOperator (fun _ ↦ 0) (fun _ i j ↦ if i = j then (1 : ℝ) else 0) f x =
      (∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) / 2 := by
    unfold diffusionOperator
    simp [ite_mul, Finset.sum_ite_eq]
  rw [h1, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_fderiv_apply_eq hf, iteratedFDeriv_two_apply]
  simp

/-- A pair of measurable real functions is a measurable function into `ℝ²`. -/
private lemma measurable_pair {α : Type*} {m : MeasurableSpace α} {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ !₂[f a, g a] := by
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp ?_
  refine measurable_pi_iff.2 fun i ↦ ?_
  fin_cases i
  · exact hf
  · exact hg

/-- The chain rule along a line: `(g ∘ L)'(y) = g'(L y) v` when `L' = v`. -/
private lemma deriv_comp_line {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Differentiable ℝ g)
    {L : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} (hL : ∀ y, HasDerivAt L v y)
    (y : ℝ) : deriv (fun y ↦ g (L y)) y = fderiv ℝ g (L y) v :=
  ((hg (L y)).hasFDerivAt.comp_hasDerivAt y (hL y)).deriv

/-- The line `t ↦ (t, x₀)` has velocity `(1, 0)`. -/
private lemma hasDerivAt_time (x₀ t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (!₂[t, x₀] : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 0 1) t := by
  have h : (fun t : ℝ ↦ (!₂[t, x₀] : EuclideanSpace ℝ (Fin 2))) =
      fun t ↦ !₂[0, x₀] + t • EuclideanSpace.single 0 (1 : ℝ) := by
    ext t i
    fin_cases i <;> simp
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add
    (!₂[0, x₀] : EuclideanSpace ℝ (Fin 2))

/-- The line `y ↦ (t₀, y)` has velocity `(0, 1)`. -/
private lemma hasDerivAt_space (t₀ y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (!₂[t₀, y] : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 1 1) y := by
  have h : (fun y : ℝ ↦ (!₂[t₀, y] : EuclideanSpace ℝ (Fin 2))) =
      fun y ↦ !₂[t₀, 0] + y • EuclideanSpace.single 1 (1 : ℝ) := by
    ext y i
    fin_cases i <;> simp
  rw [h]
  simpa using ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (!₂[t₀, 0] : EuclideanSpace ℝ (Fin 2))

/-- **Brownian motion is the diffusion `dX = dB`** (Øksendal, Example 7.3.4): the Brownian motion
`x + B_t` started at `x` is the Itô diffusion with `b = 0` and `σ` the identity matrix. -/
theorem isItoDiffusion_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (x : EuclideanSpace ℝ (Fin n)) :
    IsItoDiffusion (fun t ω ↦ x + B t ω) (fun _ ↦ 0) (fun _ i j ↦ if i = j then 1 else 0) 0 x
      B ℱ P := by
  have hP : IsProbabilityMeasure P := hB.iIndepFun_coord.isProbabilityMeasure
  have hS := isItoProcessMultidim_self hB hBc
  have heq : ∀ t i, (fun ω ↦ x i + B t ω i) =ᵐ[P] fun ω ↦
      x i + ∫ _, (0 : ℝ) ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun r ω ↦ B r ω j) ℱ P 0 t (fun _ _ ↦ if i = j then 1 else 0) ω := by
    intro t i
    filter_upwards [hS.ae_eq i t, hB.ae_eq_start] with ω h h0
    have h0' : B 0 ω i = 0 := by rw [h0]; rfl
    have h' : B t ω i = B 0 ω i + ∫ _, (0 : ℝ) ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun r ω ↦ B r ω j) ℱ P 0 t (fun _ _ ↦ if i = j then 1 else 0) ω := h
    rw [h0'] at h'
    rw [h', zero_add]
    ring
  have hmX : Measurable (Function.uncurry fun t ω ↦ x + B t ω) := hBm.const_add x
  obtain ⟨Z, hZ⟩ := exists_isItoDiffusion (b := fun _ ↦ 0)
    (σ := fun _ i j ↦ if i = j then (1 : ℝ) else 0) (D := 0)
    (fun y z ↦ by simp) hB hBm hBc 0 x
  refine ⟨⟨0, fun y z ↦ by simp⟩, hB, hBm, hBc, hmX, fun t ↦ (hB.adapted t).const_add x,
    hBc.mono fun ω hω ↦ (continuous_const.add hω).continuousOn, ?_, ?_⟩
  · refine lintegral_sq_lt_top_of_ae_eq hZ hmX fun t ↦ ?_
    have hz : ∀ i, (fun ω ↦ Z t ω i) =ᵐ[P] fun ω ↦ x i + B t ω i := fun i ↦
      (hZ.ae_eq t zero_le i).trans (heq t i).symm
    filter_upwards [ae_all_iff.2 hz] with ω hω
    ext i
    exact (hω i).symm
  · intro t _ i
    exact heq t i

/-- **The generator of Brownian motion is `½ Δ`** (Øksendal, Example 7.3.4): for a `C²` function `f`
with compact support, `A f = ½ ∑_i ∂²f/∂x_i²` for the Brownian motion `x + B_t` started at `x`. -/
theorem hasGeneratorAt_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (x : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    HasGeneratorAt (fun t ω ↦ x + B t ω) P f x (Δ f x / 2) := by
  have h := hasGeneratorAt_of_isItoDiffusion (isItoDiffusion_add_brownian hB hBm hBc x) hf hfc
  rwa [diffusionOperator_brownian hf] at h

/-- **The graph of Brownian motion is a diffusion** (Øksendal, Example 7.3.5): for a one-dimensional
Brownian motion `B`, the process `X_t = (t_0 + t, x_0 + B_t)` is the Itô diffusion in `ℝ²` with
`b = (1, 0)` and `σ = (0, 1)ᵀ`. -/
theorem isItoDiffusion_graph_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (t₀ x₀ : ℝ) :
    IsItoDiffusion (fun t ω ↦ !₂[t₀ + t, x₀ + B t ω 0]) (fun _ ↦ !₂[1, 0])
      (fun _ i _ ↦ ![0, 1] i) 0 !₂[t₀, x₀] B ℱ P := by
  have hP : IsProbabilityMeasure P := hB.iIndepFun_coord.isProbabilityMeasure
  have hBc' : ∀ᵐ ω ∂P, Continuous fun s ↦ B s ω 0 :=
    hBc.mono fun ω hω ↦ (PiLp.continuous_apply 2 _ 0).comp hω
  have hone := itoIntegralW_one_ae (hB.isFilteredPreBrownianReal_coord 0) hBc'
  have hzero : ∀ t : ℝ≥0, itoIntegralW (fun s ω ↦ B s ω 0) ℱ P 0 t (fun _ _ ↦ 0) =ᵐ[P] 0 :=
    fun t ↦ itoIntegralW_zero_ae (hB.isFilteredPreBrownianReal_coord 0) zero_le
  have hint : ∀ t : ℝ≥0, ∫ _, (1 : ℝ) ∂(timeVolume 0 t) = t := fun t ↦ by
    rw [integral_const, measureReal_def, timeVolume_univ]
    simp
  have hmX : Measurable (Function.uncurry fun (t : ℝ≥0) ω ↦ !₂[t₀ + t, x₀ + B t ω 0]) := by
    refine measurable_pair ?_ ?_
    · exact measurable_const.add (measurable_coe_nnreal_real.comp measurable_fst)
    · exact measurable_const.add
        ((measurable_pi_apply 0).comp ((WithLp.measurable_ofLp 2 _).comp hBm))
  have heq : ∀ t : ℝ≥0, ∀ i, (fun ω ↦ !₂[t₀ + t, x₀ + B t ω 0] i) =ᵐ[P] fun ω ↦
      !₂[t₀, x₀] i + ∫ _, (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun r ω ↦ B r ω j) ℱ P 0 t (fun _ _ ↦ ![0, 1] i) ω := by
    intro t i
    fin_cases i
    · filter_upwards [hzero t] with ω h
      simp [hint, h]
    · filter_upwards [hone t] with ω h
      simp [h]
  obtain ⟨Z, hZ⟩ := exists_isItoDiffusion (b := fun _ ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
    (σ := fun _ i _ ↦ ![(0 : ℝ), 1] i) (D := 0) (fun y z ↦ by simp) hB hBm hBc 0 !₂[t₀, x₀]
  refine ⟨⟨0, fun y z ↦ by simp⟩, hB, hBm, hBc, hmX, fun t ↦ ?_,
    hBc.mono fun ω hω ↦ ?_, ?_, ?_⟩
  · refine measurable_pair measurable_const ?_
    exact measurable_const.add
      ((measurable_pi_apply 0).comp ((WithLp.measurable_ofLp 2 _).comp (hB.adapted t)))
  · refine Continuous.continuousOn ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const.add NNReal.continuous_coe
    · exact continuous_const.add ((PiLp.continuous_apply 2 _ 0).comp hω)
  · refine lintegral_sq_lt_top_of_ae_eq hZ hmX fun t ↦ ?_
    have hz : ∀ i, (fun ω ↦ Z t ω i) =ᵐ[P] fun ω ↦ !₂[t₀ + t, x₀ + B t ω 0] i := fun i ↦
      (hZ.ae_eq t zero_le i).trans (heq t i).symm
    filter_upwards [ae_all_iff.2 hz] with ω hω
    ext i
    exact (hω i).symm
  · intro t _ i
    exact heq t i

/-- **The generator of the graph of Brownian motion is the heat operator** (Øksendal, Example
7.3.5): for a `C²` function `f(t, x)` with compact support and the process
`X_t = (t_0 + t, x_0 + B_t)`, `A f = ∂f/∂t + ½ ∂²f/∂x²` at `(t_0, x_0)`. -/
theorem hasGeneratorAt_graph_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (t₀ x₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    HasGeneratorAt (fun t ω ↦ !₂[t₀ + t, x₀ + B t ω 0]) P f !₂[t₀, x₀]
      (deriv (fun t ↦ f !₂[t, x₀]) t₀ + iteratedDeriv 2 (fun y ↦ f !₂[t₀, y]) x₀ / 2) := by
  have h := hasGeneratorAt_of_isItoDiffusion (isItoDiffusion_graph_brownian hB hBm hBc t₀ x₀) hf
    hfc
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hG : ∀ e, Differentiable ℝ (fun y ↦ fderiv ℝ f y e) := fun e y ↦
    (hd2 y).clm_apply (differentiableAt_const e)
  have ha : deriv (fun t ↦ f !₂[t, x₀]) t₀ = fderiv ℝ f !₂[t₀, x₀] (EuclideanSpace.single 0 1) :=
    deriv_comp_line hd1 (hasDerivAt_time x₀) t₀
  have hb : iteratedDeriv 2 (fun y ↦ f !₂[t₀, y]) x₀ =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 1)) !₂[t₀, x₀]
        (EuclideanSpace.single 1 1) := by
    have e : iteratedDeriv 2 (fun y ↦ f !₂[t₀, y]) x₀ =
        deriv (iteratedDeriv 1 (fun y ↦ f !₂[t₀, y])) x₀ :=
      congrFun (iteratedDeriv_succ (n := 1)) x₀
    rw [e, iteratedDeriv_one]
    have : deriv (fun y ↦ f !₂[t₀, y]) =
        fun y ↦ fderiv ℝ f !₂[t₀, y] (EuclideanSpace.single 1 1) := funext fun y ↦
      deriv_comp_line hd1 (hasDerivAt_space t₀) y
    rw [this]
    exact deriv_comp_line (hG _) (hasDerivAt_space t₀) x₀
  rw [ha, hb]
  convert h using 1
  unfold diffusionOperator
  simp [Fin.sum_univ_two]

end AnalysisBase.Stochastic

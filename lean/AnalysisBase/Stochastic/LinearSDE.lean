/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoFormulaMultidim
import AnalysisBase.Stochastic.ItoIntegrationByPartsDeterministic

/-! # The linear equation of the electric circuit

Øksendal, *Stochastic Differential Equations*, Example 5.1.3: the charge `Q_t` of an electric
circuit driven by a noisy force, `L Q'' + R Q' + Q / C = G_t + α W_t`, becomes for `X = (Q, Q')`
the two-dimensional linear equation (5.1.9) `dX = A X dt + H(t) dt + K dB_t`, with a
one-dimensional Brownian motion `B`. The results hold for any dimension `n`, any matrix `A`, any
deterministic `H` and any constant vector `K`.

The general Itô formula (Theorem 4.2.1, `ae_eq_ito_formula_multidim`) applied to the coordinate
`g(s, x) = (exp(-sA) x)_i` has `∂ₛg = -(exp(-sA) A x)_i`, `∂ₖg = exp(-sA)_ik` and second space
derivatives `0`, so its drift `∂ₛg + ∑ₖ ∂ₖg (A X + H)_k` is `(exp(-sA) H(s))_i` and its diffusion
is `(exp(-sA) K)_i`. This gives
`exp(-At) X(t) - X(0) = ∫_0^t exp(-As) H(s) ds + ∫_0^t exp(-As) K dB_s`. Integration by parts for
the deterministic `C¹` integrand `f(s) = (exp(-sA) K)_j` (Theorem 4.1.5,
`itoIntegralW_eq_mul_sub_integral_deriv`) turns the last integral into
`f(t) B_t - ∫_0^t B_s f'(s) ds`, with `f'(s) = -(exp(-sA) A K)_j`, and multiplying by `exp(At)`
gives (5.1.12). The two time integrals are added as Lebesgue integrals, which needs `H` integrable
on `[0, t]`: the hypotheses force it, since the drift `A X + H` is integrable along almost every
path and `A X` is continuous.

The calculus of `s ↦ exp(-sA)` is done entry by entry, so no norm on matrices appears in the
statements. The proofs take Mathlib's `L^∞` operator norm (`Matrix.Norms.Operator`) locally, as
Mathlib's own matrix exponential lemmas do.

## Main results

* `AnalysisBase.Stochastic.hasDerivAt_matrix_exp_neg_smul_apply`: the entries of
  `s ↦ exp(-sA)` have derivative the entries of `-exp(-sA) A`.
* `AnalysisBase.Stochastic.contDiff_matrix_exp_neg_smul_apply`: the entries of `s ↦ exp(-sA)`
  are smooth.
* `AnalysisBase.Stochastic.matrix_exp_smul_mul_exp_neg_smul`: `exp(tA) exp(-tA) = 1`.
* `AnalysisBase.Stochastic.linear_sde_exp_neg_ae_eq`:
  `exp(-At) X(t) - X(0) = ∫_0^t exp(-As) H(s) ds + ∫_0^t exp(-As) K dB_s`.
* `AnalysisBase.Stochastic.linear_sde_ae_eq`: (5.1.12),
  `X(t) = exp(At) [X(0) + exp(-At) K B_t + ∫_0^t exp(-As) [H(s) + A K B_s] ds]`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-! ### The matrix exponential -/

set_option backward.isDefEq.respectTransparency false in
/-- **The derivative of the entries of `s ↦ exp(-sA)`**: for a real square matrix `A`,
`s ↦ exp(-sA)_ij` has derivative `-(exp(-rA) A)_ij` at every `r`. -/
theorem hasDerivAt_matrix_exp_neg_smul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • A) i j)
      (-(NormedSpace.exp (-r • A) * A) i j) r := by
  open scoped Matrix.Norms.Operator in (
  have h : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • -A)) (NormedSpace.exp (r • -A) * -A) r :=
    hasDerivAt_exp_smul_const (-A) r
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have h2 := L.hasFDerivAt.comp_hasDerivAt r h
  convert h2 using 1
  · funext s
    simp [L, smul_neg, neg_smul]
  · simp [L, smul_neg, neg_smul])

set_option backward.isDefEq.respectTransparency false in
/-- **The entries of `s ↦ exp(-sA)` are smooth**: for a real square matrix `A`, `s ↦ exp(-sA)_ij`
is `C^m` for every order `m`, `∞` and `ω` included. -/
theorem contDiff_matrix_exp_neg_smul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun s : ℝ ↦ NormedSpace.exp (-s • A) i j) := by
  open scoped Matrix.Norms.Operator in (
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have hexp : ContDiff ℝ m (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → _) :=
    contDiff_iff_contDiffAt.2 fun M ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) M).contDiffAt
  have hlin : ContDiff ℝ m (fun s : ℝ ↦ -s • A) := by fun_prop
  have h := L.contDiff.comp (hexp.comp hlin)
  convert h using 1
  funext s
  simp [L])

/-- **`exp(-tA)` is the inverse of `exp(tA)`**: `exp(tA) exp(-tA) = 1` for a real square
matrix `A`. -/
theorem matrix_exp_smul_mul_exp_neg_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp (-t • A) = 1 := by
  rw [← Matrix.exp_add_of_commute, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  exact ((Commute.refl A).smul_left t).smul_right (-t)

/-! ### Sums of products of matrices -/

/-- `∑ₖ E_ik ∑ⱼ A_kj x_j = ∑ⱼ (E A)_ij x_j`. -/
private lemma sum_mul_sum_eq_mul_apply {n : ℕ} (E A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ∑ k, E i k * ∑ j, A k j * x j = ∑ j, (E * A) i j * x j := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The drift of `exp(-sA) X_s`: `-(E A x)_i + (E (A x + h))_i = (E h)_i`. -/
private lemma drift_exp_neg_smul {n : ℕ} (E A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x h : Fin n → ℝ) :
    ∑ j, -(E * A) i j * x j + ∑ k, E i k * (∑ j, A k j * x j + h k) = ∑ j, E i j * h j := by
  simp only [mul_add, Finset.sum_add_distrib, sum_mul_sum_eq_mul_apply, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- `∑ₖ E_jk (h_k + (∑ₗ A_kl K_l) b) = ∑ₖ E_jk h_k - b ∑ₖ (-(E A)_jk) K_k`. -/
private lemma sum_exp_mul_drift_add {n : ℕ} (E A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n)
    (h K : Fin n → ℝ) (b : ℝ) :
    ∑ k, E j k * (h k + (∑ l, A k l * K l) * b) =
      ∑ k, E j k * h k - b * ∑ k, -(E * A) j k * K k := by
  simp only [neg_mul, Finset.sum_neg_distrib, ← sum_mul_sum_eq_mul_apply, mul_neg,
    sub_neg_eq_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### Integrability on `[a, b]` -/

/-- A continuous function is integrable for Lebesgue measure on `[a, b]`. -/
private lemma integrable_timeVolume_of_continuous_linearSDE {h : ℝ≥0 → ℝ} (hh : Continuous h)
    (a b : ℝ≥0) : Integrable h (timeVolume a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hh.continuousOn
  exact Integrable.of_bound hh.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hC s hs)

/-- A continuous function times an integrable one is integrable for Lebesgue measure on
`[a, b]`. -/
private lemma integrable_mul_timeVolume_of_continuous_linearSDE {h w : ℝ≥0 → ℝ}
    (hh : Continuous h) {a b : ℝ≥0} (hw : Integrable w (timeVolume a b)) :
    Integrable (fun s ↦ h s * w s) (timeVolume a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hh.continuousOn
  exact hw.bdd_mul hh.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hC s hs)

/-! ### The linear equation -/

/-- **The linear equation, multiplied by `exp(-At)`** (Øksendal, Example 5.1.3, the identity
before (5.1.12)): let `B` be a one-dimensional Brownian motion for `ℱ`, jointly measurable and with
almost every path continuous, and let `X` solve `dX = A X dt + H(t) dt + K dB_t`, jointly
measurable, adapted, with almost every path continuous. Then for each `t`, almost surely,
`exp(-At) X(t) - X(0) = ∫_0^t exp(-As) H(s) ds + ∫_0^t exp(-As) K dB_s`. -/
theorem linear_sde_exp_neg_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (A : Matrix (Fin n) (Fin n) ℝ)
    (H : ℝ≥0 → Fin n → ℝ) (K : Fin n → ℝ) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, A i j * X t ω j + H t i)
      (fun i _ _ _ ↦ K i) B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (t : ℝ≥0) (i : Fin n) :
    (fun ω ↦ ∑ j, NormedSpace.exp (-(t : ℝ) • A) i j * X t ω j - X 0 ω i) =ᵐ[P] fun ω ↦
      ∫ s, ∑ j, NormedSpace.exp (-(s : ℝ) • A) i j * H s j ∂(timeVolume 0 t) +
        itoIntegralW (fun s ω ↦ B s ω 0) ℱ P 0 t
          (fun s _ ↦ ∑ j, NormedSpace.exp (-(s : ℝ) • A) i j * K j) ω := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ ∑ j, NormedSpace.exp (-s • A) i j * x j
  have hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ) := by
    have hE : ∀ j, ContDiff ℝ 2 (fun s : ℝ ↦ NormedSpace.exp (-s • A) i j) :=
      fun j ↦ contDiff_matrix_exp_neg_smul_apply A i j
    have : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ∑ j, NormedSpace.exp (-p.1 • A) i j * p.2 j) := by
      refine ContDiff.sum fun j _ ↦ ?_
      exact ((hE j).comp contDiff_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd)
    exact this.contDiffOn
  have hIto := ae_eq_ito_formula_multidim hB hBm hBc hX hXm hXa hXc hg t
  have hfd : ∀ (s : ℝ) (z : EuclideanSpace ℝ (Fin n)), fderiv ℝ (g s) z =
      ∑ j, NormedSpace.exp (-s • A) i j • EuclideanSpace.proj (𝕜 := ℝ) j := by
    intro s z
    have : g s = ⇑(∑ j, NormedSpace.exp (-s • A) i j • EuclideanSpace.proj (𝕜 := ℝ) j) := by
      funext x
      simp [g]
    rw [this, ContinuousLinearMap.fderiv]
  have hfd1 : ∀ (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : Fin n),
      fderiv ℝ (g s) z (EuclideanSpace.single k 1) = NormedSpace.exp (-s • A) i k := by
    intro s z k
    rw [hfd]
    simp
  have hdt : ∀ (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)),
      derivWithin (fun r ↦ g r x) (Set.Ici 0) (s : ℝ) =
        ∑ j, -(NormedSpace.exp (-(s : ℝ) • A) * A) i j * x j := by
    intro s x
    have h : HasDerivAt (fun r ↦ g r x)
        (∑ j, -(NormedSpace.exp (-(s : ℝ) • A) * A) i j * x j) s :=
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_matrix_exp_neg_smul_apply A i j s).mul_const (x j)
    exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ (Set.mem_Ici.2 s.coe_nonneg))
  have h0 : ∀ x : EuclideanSpace ℝ (Fin n), g 0 x = x i := by
    intro x
    simp [g, Matrix.one_apply]
  filter_upwards [hIto] with ω hω
  simp only [hdt, hfd1, fderiv_const_apply, zero_apply, zero_mul,
    Finset.sum_const_zero, zero_div, add_zero, Fin.sum_univ_one, h0, drift_exp_neg_smul] at hω
  change g t (X t ω) - X 0 ω i = _
  rw [hω]
  ring

/-- **The solution of the linear equation** (Øksendal, Example 5.1.3, (5.1.12)): let `B` be a
one-dimensional Brownian motion for `ℱ`, jointly measurable and with almost every path continuous,
and let `X` solve `dX = A X dt + H(t) dt + K dB_t`, jointly measurable, adapted, with almost every
path continuous. Then for each `t`, almost surely,
`X(t) = exp(At) [X(0) + exp(-At) K B_t + ∫_0^t exp(-As) [H(s) + A K B_s] ds]`. -/
theorem linear_sde_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (A : Matrix (Fin n) (Fin n) ℝ)
    (H : ℝ≥0 → Fin n → ℝ) (K : Fin n → ℝ) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, A i j * X t ω j + H t i)
      (fun i _ _ _ ↦ K i) B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (t : ℝ≥0) (i : Fin n) :
    (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ ∑ j, NormedSpace.exp ((t : ℝ) • A) i j *
      (X 0 ω j + (∑ k, NormedSpace.exp (-(t : ℝ) • A) j k * K k) * B t ω 0 +
        ∫ s, ∑ k, NormedSpace.exp (-(s : ℝ) • A) j k *
          (H s k + (∑ l, A k l * K l) * B s ω 0) ∂(timeVolume 0 t)) := by
  have hB0 : IsFilteredPreBrownianReal (fun s ω ↦ B s ω 0) ℱ P :=
    hB.isFilteredPreBrownianReal_coord 0
  have hBc0 : ∀ᵐ ω ∂P, Continuous fun s ↦ B s ω 0 :=
    hBc.mono fun ω h ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp h
  have hEc : ∀ j k, Continuous fun s : ℝ ↦ NormedSpace.exp (-s • A) j k :=
    fun j k ↦ (contDiff_matrix_exp_neg_smul_apply A j k (m := 0)).continuous
  have hEAc : ∀ j k, Continuous fun s : ℝ ↦ -(NormedSpace.exp (-s • A) * A) j k := by
    intro j k
    simp only [Matrix.mul_apply]
    exact (continuous_finsetSum _ fun l _ ↦ (hEc j l).mul continuous_const).neg
  have hf : ∀ j (r : ℝ), HasDerivAt (fun r : ℝ ↦ ∑ k, NormedSpace.exp (-r • A) j k * K k)
      (∑ k, -(NormedSpace.exp (-r • A) * A) j k * K k) r := fun j r ↦
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_matrix_exp_neg_smul_apply A j k r).mul_const (K k)
  have hf' : ∀ j, Continuous fun r : ℝ ↦ ∑ k, -(NormedSpace.exp (-r • A) * A) j k * K k :=
    fun j ↦ continuous_finsetSum _ fun k _ ↦ (hEAc j k).mul continuous_const
  have hT1 : ∀ᵐ ω ∂P, ∀ j, ∑ k, NormedSpace.exp (-(t : ℝ) • A) j k * X t ω k - X 0 ω j =
      ∫ s, ∑ k, NormedSpace.exp (-(s : ℝ) • A) j k * H s k ∂(timeVolume 0 t) +
        itoIntegralW (fun s ω ↦ B s ω 0) ℱ P 0 t
          (fun s _ ↦ ∑ k, NormedSpace.exp (-(s : ℝ) • A) j k * K k) ω :=
    ae_all_iff.2 fun j ↦ linear_sde_exp_neg_ae_eq hB hBm hBc A H K hX hXm hXa hXc t j
  have hIBP : ∀ᵐ ω ∂P, ∀ j, itoIntegralW (fun s ω ↦ B s ω 0) ℱ P 0 t
      (fun s _ ↦ ∑ k, NormedSpace.exp (-(s : ℝ) • A) j k * K k) ω =
        (∑ k, NormedSpace.exp (-(t : ℝ) • A) j k * K k) * B t ω 0 -
          ∫ s, B s ω 0 * ∑ k, -(NormedSpace.exp (-(s : ℝ) • A) * A) j k * K k
            ∂(timeVolume 0 t) :=
    ae_all_iff.2 fun j ↦ itoIntegralW_eq_mul_sub_integral_deriv hB0 hBc0 (hf j) (hf' j) t
  have hfin : ∀ᵐ ω ∂P, ∀ k, ∀ T : ℝ≥0,
      ∫⁻ s, ‖∑ j, A k j * X s ω j + H s k‖ₑ ∂(timeVolume 0 T) < ⊤ :=
    ae_all_iff.2 fun k ↦ hX.ae_lintegral_drift_lt_top k
  filter_upwards [hT1, hIBP, hfin, hBc0, hXc] with ω hT1ω hIBPω hfinω hBcω hXcω
  have hXj : ∀ j, Continuous fun s ↦ X s ω j :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hXcω
  have hH : ∀ k, Integrable (fun s ↦ H s k) (timeVolume 0 t) := by
    intro k
    have hu : Integrable (fun s ↦ ∑ j, A k j * X s ω j + H s k) (timeVolume 0 t) :=
      ⟨(hX.measurable_drift k).of_uncurry_right.aestronglyMeasurable, hfinω k t⟩
    have hAX : Integrable (fun s ↦ ∑ j, A k j * X s ω j) (timeVolume 0 t) :=
      integrable_timeVolume_of_continuous_linearSDE
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hXj j)) 0 t
    refine (hu.sub hAX).congr (ae_of_all _ fun s ↦ ?_)
    simp
  have hInt1 : ∀ j, Integrable (fun s : ℝ≥0 ↦
      ∑ k, NormedSpace.exp (-(s : ℝ) • A) j k * H s k) (timeVolume 0 t) :=
    fun j ↦ integrable_finsetSum _ fun k _ ↦ integrable_mul_timeVolume_of_continuous_linearSDE
      ((hEc j k).comp NNReal.continuous_coe) (hH k)
  have hInt2 : ∀ j, Integrable (fun s : ℝ≥0 ↦
      B s ω 0 * ∑ k, -(NormedSpace.exp (-(s : ℝ) • A) * A) j k * K k) (timeVolume 0 t) :=
    fun j ↦ integrable_timeVolume_of_continuous_linearSDE
      (hBcω.mul ((hf' j).comp NNReal.continuous_coe)) 0 t
  have hrow : ∀ j, X 0 ω j + (∑ k, NormedSpace.exp (-(t : ℝ) • A) j k * K k) * B t ω 0 +
      ∫ s, ∑ k, NormedSpace.exp (-(s : ℝ) • A) j k *
        (H s k + (∑ l, A k l * K l) * B s ω 0) ∂(timeVolume 0 t) =
      ∑ k, NormedSpace.exp (-(t : ℝ) • A) j k * X t ω k := by
    intro j
    have hsplit : ∫ s, ∑ k, NormedSpace.exp (-(s : ℝ) • A) j k *
        (H s k + (∑ l, A k l * K l) * B s ω 0) ∂(timeVolume 0 t) =
        ∫ s, ∑ k, NormedSpace.exp (-(s : ℝ) • A) j k * H s k ∂(timeVolume 0 t) -
          ∫ s, B s ω 0 * ∑ k, -(NormedSpace.exp (-(s : ℝ) • A) * A) j k * K k
            ∂(timeVolume 0 t) := by
      rw [← integral_sub (hInt1 j) (hInt2 j)]
      congr 1
      funext s
      exact sum_exp_mul_drift_add _ _ _ _ _ _
    rw [hsplit]
    have h1 := hT1ω j
    have h2 := hIBPω j
    linarith
  simp only [hrow]
  rw [sum_mul_sum_eq_mul_apply, matrix_exp_smul_mul_exp_neg_smul]
  simp [Matrix.one_apply]

end AnalysisBase.Stochastic

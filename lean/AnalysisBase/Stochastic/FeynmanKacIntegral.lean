/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DiffusionOperator
import AnalysisBase.Stochastic.DynkinFormula
import AnalysisBase.Stochastic.ItoDiffusionBasic
import AnalysisBase.Stochastic.ItoProcessExpectation
import AnalysisBase.Stochastic.SDEDriftAdapted
import AnalysisBase.Stochastic.TimeIntegralPrimitive

/-! # The time derivative in the Feynman–Kac formula

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 8.2.1 a). Let `X` be an Itô
diffusion started at `x`, let `f` be a `C²` function with compact support, let `q` be continuous and
bounded below, and let `Z_t = exp(-∫_0^t q(X_s) ds)`. Then
`E[Z_t f(X_t)] = f(x) + ∫_0^t E[Z_s (L f - q f)(X_s)] ds`, so `t ↦ E[Z_t f(X_t)]` has the derivative
`E[Z_t (L f - q f)(X_t)]`.

**Proof.** Let `I_t = ∫_0^t L f(X_r) dr` and `M_t = f(X_t) - I_t`, which is a martingale. Fix `t`.
On a continuous path the fundamental theorem of calculus gives, for every constant `c`,
`Z_t (c + I_t) = c + ∫_0^t Z_s (L f(X_s) - q(X_s) (c + I_s)) ds`, since `Z' = -q(X) Z` and
`I' = L f(X)`. Take `c = M_t`, so that the left side is `Z_t f(X_t)`, and take expectations. The
product `Z_s q(X_s)` is integrable on `[0, t] × Ω`: if `C ≤ q`, then
`|q| Z ≤ q Z + 2 |C| Z`, and `∫_0^t q(X_s) Z_s ds = 1 - Z_t ≤ 1` and `Z_s ≤ exp(|C| t)`. So Fubini's
theorem applies. For almost every `s` the variable `Z_s q(X_s)` is integrable, and it is
`ℱ_s`-measurable up to a null set, so the martingale property gives
`E[Z_s q(X_s) M_t] = E[Z_s q(X_s) M_s]`. Since `M_s + I_s = f(X_s)` and `E[M_t] = E[M_0] = f(x)`,
this is the integral equation. No Itô calculus for the product `Z_t f(X_t)` is needed, and `q` need
not be bounded above.

The function `s ↦ E[Z_s (L f - q f)(X_s)]` is continuous by dominated convergence, since `L f - q f`
is bounded and continuous, so the time derivative is the fundamental theorem of calculus.

## Main results

* `AnalysisBase.Stochastic.integral_exp_neg_mul_comp_eq_of_isItoDiffusion`: the integral equation.
* `AnalysisBase.Stochastic.hasDerivWithinAt_integral_exp_neg_mul_comp_of_isItoDiffusion`: the time
  derivative. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace AnalysisBase.Stochastic

/-! ### One path -/

/-- The integral over `[0, 0]` is zero. -/
private lemma integral_timeVolume_zero_zero (u : ℝ≥0 → ℝ) : ∫ s, u s ∂(timeVolume 0 0) = 0 := by
  have h : timeVolume 0 0 = 0 := by
    rw [← Measure.measure_univ_eq_zero, timeVolume_univ]
    simp
  rw [h, integral_zero_measure]

/-- The length of `[0, t]` is `t`. -/
private lemma real_timeVolume_univ (t : ℝ≥0) : (timeVolume 0 t).real Set.univ = t := by
  rw [measureReal_def, timeVolume_univ, NNReal.coe_zero, sub_zero,
    ENNReal.toReal_ofReal t.coe_nonneg]

/-- A continuous function on `[0, ∞)` is integrable on `[0, t]`. -/
private lemma integrable_timeVolume_of_continuous {u : ℝ≥0 → ℝ} (hu : Continuous u) (t : ℝ≥0) :
    Integrable u (timeVolume 0 t) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hu.continuousOn
  have hmem : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t := ae_restrict_mem measurableSet_Icc
  exact Integrable.of_bound hu.aestronglyMeasurable M (hmem.mono hM)

/-- The time integral of a continuous function is continuous in its upper end point. -/
private lemma continuous_integral_timeVolume {u : ℝ≥0 → ℝ} (hu : Continuous u) :
    Continuous fun t ↦ ∫ r, u r ∂(timeVolume 0 t) :=
  continuous_of_eq_add_integral_timeVolume (v := 0) (integrable_timeVolume_of_continuous hu)
    fun _ ↦ (zero_add _).symm

/-- The time integral of a continuous function is differentiable in its upper end point. -/
private lemma hasDerivWithinAt_integral_timeVolume {u : ℝ≥0 → ℝ} (hu : Continuous u) (t : ℝ≥0) :
    HasDerivWithinAt (fun r : ℝ ↦ ∫ s, u s ∂(timeVolume 0 r.toNNReal)) (u t) (Set.Ici 0) t :=
  hasDerivWithinAt_of_eq_add_integral_timeVolume (v := 0)
    (S := fun t ↦ ∫ r, u r ∂(timeVolume 0 t)) hu (fun _ ↦ (zero_add _).symm) t

/-- **The product rule on one path**: for continuous `a` and `g` on `[0, ∞)` and a constant `c`, let
`Z_t = exp(-∫_0^t a ds)` and `G_t = c + ∫_0^t g ds`. Then
`Z_t G_t = c + ∫_0^t Z_s (g_s - a_s G_s) ds`. -/
private lemma exp_neg_integral_mul_eq_add_integral {a g : ℝ≥0 → ℝ} (ha : Continuous a)
    (hg : Continuous g) (c : ℝ) (t : ℝ≥0) :
    Real.exp (-∫ r, a r ∂(timeVolume 0 t)) * (c + ∫ r, g r ∂(timeVolume 0 t)) =
      c + ∫ s, Real.exp (-∫ r, a r ∂(timeVolume 0 s)) *
        (g s - a s * (c + ∫ r, g r ∂(timeVolume 0 s))) ∂(timeVolume 0 t) := by
  have key : ∀ h : ℝ≥0 → ℝ, (∀ s, h s = Real.exp (-∫ r, a r ∂(timeVolume 0 s)) *
      (g s - a s * (c + ∫ r, g r ∂(timeVolume 0 s)))) →
      Real.exp (-∫ r, a r ∂(timeVolume 0 t)) * (c + ∫ r, g r ∂(timeVolume 0 t)) =
        c + ∫ s, h s ∂(timeVolume 0 t) := by
    intro h hh
    have hhc : Continuous h := by
      rw [funext hh]
      exact (Real.continuous_exp.comp (continuous_integral_timeVolume ha).neg).mul
        (hg.sub (ha.mul (continuous_const.add (continuous_integral_timeVolume hg))))
    -- the difference of the two sides has derivative zero
    have hd : ∀ t : ℝ≥0, HasDerivWithinAt (fun r : ℝ ↦
        Real.exp (-∫ s, a s ∂(timeVolume 0 r.toNNReal)) *
            (c + ∫ s, g s ∂(timeVolume 0 r.toNNReal)) -
          ∫ s, h s ∂(timeVolume 0 r.toNNReal)) 0 (Set.Ici 0) t := fun t ↦ by
      have h1 := hasDerivWithinAt_integral_timeVolume ha t
      have h2 := hasDerivWithinAt_integral_timeVolume hg t
      have h3 := hasDerivWithinAt_integral_timeVolume hhc t
      have h4 : HasDerivWithinAt (fun r : ℝ ↦
          Real.exp (-∫ s, a s ∂(timeVolume 0 r.toNNReal)) *
              (c + ∫ s, g s ∂(timeVolume 0 r.toNNReal)) -
            ∫ s, h s ∂(timeVolume 0 r.toNNReal)) _ (Set.Ici 0) t :=
        (h1.neg.exp.mul (h2.const_add c)).sub h3
      refine h4.congr_deriv ?_
      simp only [Pi.neg_apply, Real.toNNReal_coe, hh]
      ring
    have hcont : ContinuousOn (fun r : ℝ ↦
        Real.exp (-∫ s, a s ∂(timeVolume 0 r.toNNReal)) *
            (c + ∫ s, g s ∂(timeVolume 0 r.toNNReal)) -
          ∫ s, h s ∂(timeVolume 0 r.toNNReal)) (Set.Icc 0 (t : ℝ)) := fun r hr ↦
      (hd ⟨r, hr.1⟩).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have h0 := constant_of_has_deriv_right_zero hcont
      (fun r hr ↦ (hd ⟨r, hr.1⟩).mono (Set.Ici_subset_Ici.2 hr.1)) t ⟨t.2, le_rfl⟩
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, integral_timeVolume_zero_zero, neg_zero,
      Real.exp_zero, one_mul, add_zero, sub_zero] at h0
    linarith
  exact key _ fun _ ↦ rfl

/-- If `C ≤ a`, then `exp(-∫_0^t a ds) ≤ exp(|C| t)`. -/
private lemma exp_neg_integral_le {a : ℝ≥0 → ℝ} (ha : Continuous a) {C : ℝ} (hC : ∀ s, C ≤ a s)
    (t : ℝ≥0) : Real.exp (-∫ r, a r ∂(timeVolume 0 t)) ≤ Real.exp (|C| * t) := by
  rw [Real.exp_le_exp, ← integral_neg]
  calc ∫ r, -a r ∂(timeVolume 0 t) ≤ ∫ _, |C| ∂(timeVolume 0 t) := by
        refine integral_mono (integrable_timeVolume_of_continuous ha t).neg
          (integrable_const _) fun s ↦ ?_
        change -a s ≤ |C|
        linarith [hC s, neg_abs_le C]
    _ = |C| * t := by rw [integral_const, real_timeVolume_univ, smul_eq_mul, mul_comm]

/-- If `C ≤ a` and `Z_t = exp(-∫_0^t a ds)`, then `∫_0^t |Z_s a_s| ds ≤ 1 + 2 |C| exp(|C| t) t`,
since `∫_0^t Z_s a_s ds = 1 - Z_t`. -/
private lemma integral_norm_exp_neg_mul_le {a : ℝ≥0 → ℝ} (ha : Continuous a) {C : ℝ}
    (hC : ∀ s, C ≤ a s) (t : ℝ≥0) :
    ∫ s, ‖Real.exp (-∫ r, a r ∂(timeVolume 0 s)) * a s‖ ∂(timeVolume 0 t) ≤
      1 + 2 * |C| * Real.exp (|C| * t) * t := by
  have hZa : Continuous fun s ↦ Real.exp (-∫ r, a r ∂(timeVolume 0 s)) * a s :=
    (Real.continuous_exp.comp (continuous_integral_timeVolume ha).neg).mul ha
  have h1 := exp_neg_integral_mul_eq_add_integral ha (continuous_const (y := (0 : ℝ))) 1 t
  simp only [integral_zero, add_zero, mul_one, zero_sub, mul_neg, integral_neg] at h1
  have hmem : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t := ae_restrict_mem measurableSet_Icc
  calc ∫ s, ‖Real.exp (-∫ r, a r ∂(timeVolume 0 s)) * a s‖ ∂(timeVolume 0 t)
      ≤ ∫ s, (Real.exp (-∫ r, a r ∂(timeVolume 0 s)) * a s + 2 * |C| * Real.exp (|C| * t))
          ∂(timeVolume 0 t) := by
        refine integral_mono_ae (integrable_timeVolume_of_continuous hZa.norm t)
          ((integrable_timeVolume_of_continuous hZa t).add (integrable_const _)) ?_
        filter_upwards [hmem] with s hs
        have h2 : Real.exp (-∫ r, a r ∂(timeVolume 0 s)) ≤ Real.exp (|C| * t) :=
          (exp_neg_integral_le ha hC s).trans (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs.2) (abs_nonneg C)))
        have h3 : |a s| ≤ a s + 2 * |C| :=
          abs_le.2 ⟨by linarith [hC s, neg_abs_le C], by linarith [abs_nonneg C]⟩
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
        have h4 := mul_le_mul_of_nonneg_left h3
          (Real.exp_pos (-∫ r, a r ∂(timeVolume 0 s))).le
        have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * |C|)
        linarith
    _ = ∫ s, Real.exp (-∫ r, a r ∂(timeVolume 0 s)) * a s ∂(timeVolume 0 t) +
          2 * |C| * Real.exp (|C| * t) * t := by
        rw [integral_add (integrable_timeVolume_of_continuous hZa t) (integrable_const _),
          integral_const, real_timeVolume_univ, smul_eq_mul, mul_comm (t : ℝ)]
    _ ≤ 1 + 2 * |C| * Real.exp (|C| * t) * t := by
        linarith [Real.exp_pos (-∫ r, a r ∂(timeVolume 0 t))]

/-! ### Measurability of the time integral -/

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}

/-- **The time integral is known at its end point**: for a diffusion `X` and a continuous function
`h`, the variable `∫_0^t h(X_r) dr` is `ℱ_t`-measurable up to a null set. -/
private lemma aestronglyMeasurable_integral_comp (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Continuous h) (t : ℝ≥0) :
    AEStronglyMeasurable[ℱ t] (fun ω ↦ ∫ r, h (X r ω) ∂(timeVolume 0 t)) P := by
  -- the integrals of the bounded functions `max (-k) (min h k)` have adapted versions
  have hk : ∀ k : ℕ, Continuous fun y ↦ max (-(k : ℝ)) (min (h y) k) := fun k ↦
    continuous_const.max (hh.min continuous_const)
  have hA : ∀ k : ℕ, ∃ A : ℝ≥0 → Ω → ℝ, Adapted ℱ A ∧ ∀ᵐ ω ∂P, ∀ t, A t ω =
      ∫ s, max (-(k : ℝ)) (min (h (X s ω)) k) ∂(timeVolume 0 t) := fun k ↦ by
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine exists_adapted_integral_comp_process (C := k)
      (h := fun _ y ↦ max (-(k : ℝ)) (min (h y) k)) ((hk k).measurable.comp measurable_snd)
      (fun _ ↦ hk k) (fun _ y ↦ ?_) hX.measurable hX.adapted hX.ae_continuous
    have h1 : |max (-(k : ℝ)) (min (h y) k)| ≤ k :=
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    nlinarith [mul_nonneg h0 (norm_nonneg y)]
  choose A hAa hAe using hA
  refine ⟨fun ω ↦ limUnder atTop fun k ↦ A k t ω,
    (adapted_limUnder hAa t).stronglyMeasurable, ?_⟩
  filter_upwards [hX.ae_continuous, ae_all_iff.2 hAe] with ω hω hA
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (hh.comp hω).continuousOn
  have hmem : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t := ae_restrict_mem measurableSet_Icc
  -- on a continuous path `h(X)` is bounded on `[0, t]`, so the integrals agree for large `k`
  have hlim : Tendsto (fun k ↦ A k t ω) atTop (𝓝 (∫ r, h (X r ω) ∂(timeVolume 0 t))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈M⌉₊] with k hk
    rw [hA k t]
    refine integral_congr_ae (hmem.mono fun s hs ↦ ?_)
    have h1 : |h (X s ω)| ≤ k := (hM s hs).trans ((Nat.le_ceil M).trans (by exact_mod_cast hk))
    have h2 := abs_le.1 h1
    simp only [min_eq_left h2.2, max_eq_right h2.1]
  exact hlim.limUnder_eq.symm

/-- **The time integral is jointly measurable** in its end point and `ω`. -/
private lemma measurable_uncurry_integral_comp (hXm : Measurable (Function.uncurry X))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Continuous h) :
    Measurable (Function.uncurry fun (t : ℝ≥0) ω ↦ ∫ r, h (X r ω) ∂(timeVolume 0 t)) := by
  have hμc : IsFiniteMeasureOnCompacts (Measure.comap ((↑) : ℝ≥0 → ℝ) volume) :=
    IsFiniteMeasureOnCompacts.comap' volume NNReal.continuous_coe
      NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hμ : SFinite (Measure.comap ((↑) : ℝ≥0 → ℝ) volume) := inferInstance
  have hF : Measurable fun p : (ℝ≥0 × Ω) × ℝ≥0 ↦ {p : (ℝ≥0 × Ω) × ℝ≥0 | p.2 ≤ p.1.1}.indicator
      (fun p ↦ h (X p.2 p.1.2)) p :=
    (hh.measurable.comp (hXm.comp (measurable_snd.prodMk measurable_fst.snd))).indicator
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hint := (hF.stronglyMeasurable.integral_prod_right'
    (ν := Measure.comap ((↑) : ℝ≥0 → ℝ) volume)).measurable
  convert hint using 1
  funext p
  obtain ⟨t, ω⟩ := p
  simp only [Function.uncurry_apply_pair]
  rw [timeVolume, ← integral_indicator measurableSet_Icc]
  congr 1
  funext s
  simp [Set.indicator_apply]

/-! ### The martingale property and the weight -/

/-- **The martingale property against a factor known at time `s`**: let
`M_t = f(X_t) - ∫_0^t L f(X_r) dr`, and let `Y` be integrable and `ℱ_s`-measurable up to a null set.
Then `Y M_t` is integrable and `E[Y M_t] = E[Y M_s]` for `s ≤ t`. -/
private lemma integral_mul_comp_sub_integral_eq (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ} (hYm : AEStronglyMeasurable[ℱ s] Y P)
    (hY : Integrable Y P) :
    Integrable (fun ω ↦ Y ω *
        (f (X t ω) - ∫ r, diffusionOperator b σ f (X r ω) ∂(timeVolume 0 t))) P ∧
      ∫ ω, Y ω * (f (X t ω) - ∫ r, diffusionOperator b σ f (X r ω) ∂(timeVolume 0 t)) ∂P =
        ∫ ω, Y ω * (f (X s ω) - ∫ r, diffusionOperator b σ f (X r ω) ∂(timeVolume 0 s)) ∂P := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  obtain ⟨C, hC⟩ := exists_forall_abs_le_of_mem_tsupport (continuous_of_lipschitz hD).1
    (continuous_of_lipschitz hD).2 hfc
  have hg : Continuous (diffusionOperator b σ f) :=
    continuous_diffusionOperator (continuous_of_lipschitz hD).1 (continuous_of_lipschitz hD).2 hf
  obtain ⟨F, hF⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨G, hG⟩ := hg.bounded_above_of_compact_support (hasCompactSupport_diffusionOperator hfc)
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0 → Ω → ℝ, ∀ r ω, M r ω =
      f (X r ω) - ∫ q, diffusionOperator b σ f (X q ω) ∂(timeVolume 0 r) := ⟨_, fun _ _ ↦ rfl⟩
  simp only [← hM]
  -- `M_r` is bounded and measurable
  have hMb : ∀ r ω, ‖M r ω‖ ≤ F + G * (timeVolume 0 r).real Set.univ := fun r ω ↦ by
    rw [hM]
    exact (norm_sub_le _ _).trans (add_le_add (hF _)
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦ hG _)))
  have hMm : ∀ r, Measurable (M r) := fun r ↦ by
    rw [funext (hM r)]
    have h1 : Measurable fun ω ↦ f (X r ω) :=
      hf.continuous.measurable.comp (hX.measurable.comp measurable_prodMk_left)
    have h2 : Measurable fun ω ↦ ∫ q, diffusionOperator b σ f (X q ω) ∂(timeVolume 0 r) :=
      (measurable_uncurry_integral_comp hX.measurable hg).comp measurable_prodMk_left
    exact h1.sub h2
  have hMi : ∀ r, Integrable (M r) P := fun r ↦
    Integrable.of_bound (hMm r).aestronglyMeasurable _ (ae_of_all _ (hMb r))
  have hMs : AEStronglyMeasurable[ℱ s] (M s) P := by
    rw [funext (hM s)]
    have h1 : Measurable[ℱ s] fun ω ↦ f (X s ω) := hf.continuous.measurable.comp (hX.adapted s)
    have h2 := aestronglyMeasurable_integral_comp hX hg s
    exact h1.stronglyMeasurable.aestronglyMeasurable.sub h2
  have hcond : M s =ᵐ[P] P[M t | ℱ s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hMi t)
      (fun _ _ _ ↦ (hMi s).integrableOn) (fun A hA _ ↦ ?_) hMs
    simp only [hM]
    exact (setIntegral_comp_sub_integral_eq_of_isItoProcessMultidim hX.brownian
      hX.measurable_brownian hX.ae_continuous_brownian hX.isItoProcessMultidim hX.measurable
      hX.adapted hX.ae_continuous hf hfc ⟨C, fun _ _ h ↦ hC _ h⟩
      (K := fun r ω ↦ diffusionOperator b σ f (X r ω)) (fun _ _ ↦ rfl) hst hA).symm
  have hYM : Integrable (fun ω ↦ Y ω * M t ω) P :=
    hY.mul_bdd (hMm t).aestronglyMeasurable (ae_of_all _ (hMb t))
  refine ⟨hYM, ?_⟩
  have hpull : P[Y * M t | ℱ s] =ᵐ[P] Y * P[M t | ℱ s] :=
    condExp_mul_of_aestronglyMeasurable_left hYm hYM (hMi t)
  calc ∫ ω, Y ω * M t ω ∂P = ∫ ω, (P[Y * M t | ℱ s]) ω ∂P := (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, Y ω * M s ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hcond] with ω h1 h2
        rw [h1, h2, Pi.mul_apply]

/-- The weight `Z_s = exp(-∫_0^s q(X_r) dr)` is jointly measurable. -/
private lemma measurable_exp_neg_integral_comp (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : Continuous q) :
    Measurable fun p : Ω × ℝ≥0 ↦ Real.exp (-∫ r, q (X r p.1) ∂(timeVolume 0 p.2)) :=
  ((measurable_uncurry_integral_comp hX.measurable hq).comp measurable_swap).neg.exp

/-- **The weight times `q(X)` is integrable on `[0, t] × Ω`**, if `q` is bounded below. -/
private lemma integrable_exp_neg_integral_mul_comp (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : Continuous q) {C : ℝ} (hC : ∀ y, C ≤ q y) (t : ℝ≥0) :
    Integrable (fun p : Ω × ℝ≥0 ↦
      Real.exp (-∫ r, q (X r p.1) ∂(timeVolume 0 p.2)) * q (X p.2 p.1))
      (P.prod (timeVolume 0 t)) := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hqm : Measurable fun p : Ω × ℝ≥0 ↦ q (X p.2 p.1) :=
    hq.measurable.comp (hX.measurable.comp measurable_swap)
  have hm : AEStronglyMeasurable (fun p : Ω × ℝ≥0 ↦
      Real.exp (-∫ r, q (X r p.1) ∂(timeVolume 0 p.2)) * q (X p.2 p.1))
      (P.prod (timeVolume 0 t)) :=
    ((measurable_exp_neg_integral_comp hX hq).mul hqm).aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [hX.ae_continuous] with ω hω
    have ha : Continuous fun s ↦ q (X s ω) := hq.comp hω
    exact integrable_timeVolume_of_continuous
      ((Real.continuous_exp.comp (continuous_integral_timeVolume ha).neg).mul ha) t
  · refine Integrable.of_bound hm.norm.integral_prod_right'
      (1 + 2 * |C| * Real.exp (|C| * t) * t) ?_
    filter_upwards [hX.ae_continuous] with ω hω
    have ha : Continuous fun s ↦ q (X s ω) := hq.comp hω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_norm_exp_neg_mul_le ha (fun s ↦ hC _) t

end

/-! ### The integral equation and the time derivative -/

/-- **The product rule in the Feynman–Kac formula, in expectation** (Øksendal, proof of Theorem
8.2.1 a)): let `X` be the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, let `f` be
a `C²` function with compact support, let `q` be continuous and bounded below, and let
`Z_t = exp(-∫_0^t q(X_s) ds)`. Then `E[Z_t f(X_t)] = f(x) + ∫_0^t E[Z_s (L f - q f)(X_s)] ds`. -/
theorem integral_exp_neg_mul_comp_eq_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : Continuous q) (hqb : ∃ C, ∀ y, C ≤ q y) (t : ℝ≥0) :
    ∫ ω, Real.exp (-∫ s, q (X s ω) ∂(timeVolume 0 t)) * f (X t ω) ∂P = f x +
      ∫ s, (∫ ω, Real.exp (-∫ r, q (X r ω) ∂(timeVolume 0 s)) *
        (diffusionOperator b σ f (X s ω) - q (X s ω) * f (X s ω)) ∂P) ∂(timeVolume 0 t) := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hqb
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  have hg : Continuous (diffusionOperator b σ f) :=
    continuous_diffusionOperator (continuous_of_lipschitz hD).1 (continuous_of_lipschitz hD).2 hf
  obtain ⟨F, hF⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨G, hG⟩ := hg.bounded_above_of_compact_support (hasCompactSupport_diffusionOperator hfc)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  -- the weight `Z`, the time integral `I` of `L f(X)`, and the martingale `M = f(X) - I`
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ≥0 → Ω → ℝ, ∀ s ω, Z s ω =
      Real.exp (-∫ r, q (X r ω) ∂(timeVolume 0 s)) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ≥0 → Ω → ℝ, ∀ s ω, I s ω =
      ∫ r, diffusionOperator b σ f (X r ω) ∂(timeVolume 0 s) := ⟨_, fun _ _ ↦ rfl⟩
  simp only [← hZ]
  have hmem : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t := ae_restrict_mem measurableSet_Icc
  -- measurability and bounds
  have hZm : Measurable fun p : Ω × ℝ≥0 ↦ Z p.2 p.1 := by
    simp only [hZ]
    exact measurable_exp_neg_integral_comp hX hq
  have hIm : Measurable fun p : Ω × ℝ≥0 ↦ I p.2 p.1 := by
    simp only [hI]
    exact (measurable_uncurry_integral_comp hX.measurable hg).comp measurable_swap
  have hXm : Measurable fun p : Ω × ℝ≥0 ↦ X p.2 p.1 := hX.measurable.comp measurable_swap
  have hIb : ∀ s ω, ‖I s ω‖ ≤ G * s := fun s ω ↦ by
    rw [hI, ← real_timeVolume_univ s]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦ hG _)
  have hZb : ∀ᵐ ω ∂P, ∀ s ≤ t, ‖Z s ω‖ ≤ Real.exp (|C| * t) := by
    filter_upwards [hX.ae_continuous] with ω hω s hs
    rw [hZ, Real.norm_eq_abs, Real.abs_exp]
    exact (exp_neg_integral_le (hq.comp hω) (fun r ↦ hC _) s).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) (abs_nonneg C)))
  have hZq : Integrable (fun p : Ω × ℝ≥0 ↦ Z p.2 p.1 * q (X p.2 p.1))
      (P.prod (timeVolume 0 t)) := by
    simp only [hZ]
    exact integrable_exp_neg_integral_mul_comp hX hq hC t
  -- the integrand of the pathwise formula with the constant `c = M_t`
  obtain ⟨H, hH⟩ : ∃ H : Ω → ℝ≥0 → ℝ, ∀ ω s, H ω s = Z s ω * (diffusionOperator b σ f (X s ω) -
      q (X s ω) * (f (X t ω) - I t ω + I s ω)) := ⟨_, fun _ _ ↦ rfl⟩
  have hpath : ∀ᵐ ω ∂P, Z t ω * f (X t ω) = (f (X t ω) - I t ω) + ∫ s, H ω s ∂(timeVolume 0 t) := by
    filter_upwards [hX.ae_continuous] with ω hω
    have ha : Continuous fun s ↦ q (X s ω) := hq.comp hω
    have hb : Continuous fun s ↦ diffusionOperator b σ f (X s ω) := hg.comp hω
    have h := exp_neg_integral_mul_eq_add_integral ha hb (f (X t ω) - I t ω) t
    simp only [← hZ, ← hI, ← hH, sub_add_cancel] at h
    exact h
  have hMm : Measurable fun ω ↦ f (X t ω) - I t ω :=
    (hf.continuous.measurable.comp (hX.measurable.comp measurable_prodMk_left)).sub
      (hIm.comp measurable_prodMk_right)
  have hMb : ∀ ω, ‖f (X t ω) - I t ω‖ ≤ F + G * t := fun ω ↦
    (norm_sub_le _ _).trans (add_le_add (hF _) (hIb t ω))
  -- it is integrable on `[0, t] × Ω`
  have hHi : Integrable (Function.uncurry H) (P.prod (timeVolume 0 t)) := by
    have h1 : Integrable (fun p : Ω × ℝ≥0 ↦ Z p.2 p.1 * diffusionOperator b σ f (X p.2 p.1))
        (P.prod (timeVolume 0 t)) := by
      refine Integrable.of_bound (hZm.mul (hg.measurable.comp hXm)).aestronglyMeasurable
        (Real.exp (|C| * t) * G) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hZb,
        Measure.quasiMeasurePreserving_snd.ae hmem] with p hp1 hp2
      rw [norm_mul]
      exact mul_le_mul (hp1 _ hp2.2) (hG _) (norm_nonneg _) (Real.exp_pos _).le
    have h2 : Integrable (fun p : Ω × ℝ≥0 ↦ Z p.2 p.1 * q (X p.2 p.1) *
        (f (X t p.1) - I t p.1 + I p.2 p.1)) (P.prod (timeVolume 0 t)) := by
      refine hZq.mul_bdd (c := F + G * t + G * t)
        ((hMm.comp measurable_fst).add hIm).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hmem] with p hp
      exact (norm_add_le _ _).trans (add_le_add (hMb _) ((hIb _ _).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hp.2) hG0)))
    refine (h1.sub h2).congr (ae_of_all _ fun p ↦ ?_)
    change Z p.2 p.1 * diffusionOperator b σ f (X p.2 p.1) - Z p.2 p.1 * q (X p.2 p.1) *
        (f (X t p.1) - I t p.1 + I p.2 p.1) = H p.1 p.2
    rw [hH]
    ring
  -- the martingale property replaces `M_t` by `M_s`
  have hinner : ∀ᵐ s ∂(timeVolume 0 t), ∫ ω, H ω s ∂P =
      ∫ ω, Z s ω * (diffusionOperator b σ f (X s ω) - q (X s ω) * f (X s ω)) ∂P := by
    filter_upwards [hmem, hZq.prod_left_ae] with s hs hsi
    have hYm : AEStronglyMeasurable[ℱ s] (fun ω ↦ Z s ω * q (X s ω)) P := by
      have h1 : AEStronglyMeasurable[ℱ s] (fun ω ↦ Z s ω) P := by
        simp only [hZ]
        exact Real.continuous_exp.comp_aestronglyMeasurable
          (aestronglyMeasurable_integral_comp hX hq s).neg
      have h2 : Measurable[ℱ s] fun ω ↦ q (X s ω) := hq.measurable.comp (hX.adapted s)
      exact h1.mul h2.stronglyMeasurable.aestronglyMeasurable
    obtain ⟨hit, het⟩ := integral_mul_comp_sub_integral_eq hX hf hfc hs.2 hYm hsi
    obtain ⟨his, -⟩ := integral_mul_comp_sub_integral_eq hX hf hfc le_rfl hYm hsi
    simp only [← hI] at hit het his
    have hU : Integrable (fun ω ↦ Z s ω * diffusionOperator b σ f (X s ω) -
        Z s ω * q (X s ω) * I s ω) P := by
      refine Integrable.sub ?_ (hsi.mul_bdd (c := G * s)
        (hIm.comp measurable_prodMk_right).aestronglyMeasurable (ae_of_all _ (hIb s)))
      refine Integrable.of_bound ((hZm.comp measurable_prodMk_right).mul
        (hg.measurable.comp (hXm.comp measurable_prodMk_right))).aestronglyMeasurable
        (Real.exp (|C| * t) * G) ?_
      filter_upwards [hZb] with ω hω
      rw [norm_mul]
      exact mul_le_mul (hω _ hs.2) (hG _) (norm_nonneg _) (Real.exp_pos _).le
    calc ∫ ω, H ω s ∂P = ∫ ω, ((Z s ω * diffusionOperator b σ f (X s ω) -
          Z s ω * q (X s ω) * I s ω) - Z s ω * q (X s ω) * (f (X t ω) - I t ω)) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp only [hH]
          ring
      _ = ∫ ω, ((Z s ω * diffusionOperator b σ f (X s ω) -
          Z s ω * q (X s ω) * I s ω) - Z s ω * q (X s ω) * (f (X s ω) - I s ω)) ∂P := by
          rw [integral_sub hU hit, integral_sub hU his, het]
      _ = ∫ ω, Z s ω * (diffusionOperator b σ f (X s ω) - q (X s ω) * f (X s ω)) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          ring
  -- the martingale has expectation `f(x)`
  have hM0 : ∫ ω, (f (X t ω) - I t ω) ∂P = f x := by
    have h := (integral_mul_comp_sub_integral_eq hX hf hfc (zero_le : 0 ≤ t) (Y := fun _ ↦ 1)
      aestronglyMeasurable_const (integrable_const _)).2
    simp only [one_mul, integral_timeVolume_zero_zero, sub_zero] at h
    simp only [← hI] at h
    have h0 : (fun ω ↦ f (X 0 ω)) =ᵐ[P] fun _ ↦ f x :=
      hX.ae_eq_initial.mono fun ω hω ↦ by simp only [hω]
    rw [h, integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  have hMi : Integrable (fun ω ↦ f (X t ω) - I t ω) P :=
    Integrable.of_bound hMm.aestronglyMeasurable _ (ae_of_all _ hMb)
  have hHs : Integrable (fun ω ↦ ∫ s, H ω s ∂(timeVolume 0 t)) P := hHi.integral_prod_left
  rw [integral_congr_ae hpath, integral_add hMi hHs, hM0, integral_integral_swap hHi,
    integral_congr_ae hinner]

/-- **The time derivative in the Feynman–Kac formula** (Øksendal, proof of Theorem 8.2.1 a)): in the
setting of `integral_exp_neg_mul_comp_eq_of_isItoDiffusion`, `t ↦ E[Z_t f(X_t)]` is differentiable
on `[0, ∞)`, and its derivative at `t` is `E[Z_t (L f - q f)(X_t)]`. -/
theorem hasDerivWithinAt_integral_exp_neg_mul_comp_of_isItoDiffusion {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : Continuous q) (hqb : ∃ C, ∀ y, C ≤ q y) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦
        ∫ ω, Real.exp (-∫ r, q (X r ω) ∂(timeVolume 0 s.toNNReal)) * f (X s.toNNReal ω) ∂P)
      (∫ ω, Real.exp (-∫ r, q (X r ω) ∂(timeVolume 0 t)) *
        (diffusionOperator b σ f (X t ω) - q (X t ω) * f (X t ω)) ∂P) (Set.Ici 0) t := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hqb
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  have hg : Continuous (diffusionOperator b σ f) :=
    continuous_diffusionOperator (continuous_of_lipschitz hD).1 (continuous_of_lipschitz hD).2 hf
  have hk : Continuous fun y ↦ diffusionOperator b σ f y - q y * f y :=
    hg.sub (hq.mul hf.continuous)
  -- `L f - q f` is bounded, since both terms are continuous with compact support
  obtain ⟨G, hG⟩ := hg.bounded_above_of_compact_support (hasCompactSupport_diffusionOperator hfc)
  obtain ⟨K, hK⟩ : ∃ K, ∀ y, ‖q y * f y‖ ≤ K :=
    (hq.mul hf.continuous).bounded_above_of_compact_support hfc.mul_left
  have hb : ∀ y, ‖diffusionOperator b σ f y - q y * f y‖ ≤ G + K := fun y ↦
    (norm_sub_le _ _).trans (add_le_add (hG y) (hK y))
  -- so `s ↦ E[Z_s (L f - q f)(X_s)]` is continuous
  have hc : Continuous fun s : ℝ≥0 ↦ ∫ ω, Real.exp (-∫ r, q (X r ω) ∂(timeVolume 0 s)) *
      (diffusionOperator b σ f (X s ω) - q (X s ω) * f (X s ω)) ∂P := by
    refine continuous_iff_continuousAt.2 fun s₀ ↦ ?_
    refine continuousAt_of_dominated
      (bound := fun _ ↦ Real.exp (|C| * ((s₀ + 1 : ℝ≥0) : ℝ)) * (G + K))
      (Eventually.of_forall fun s ↦ ?_) ?_ (integrable_const _) ?_
    · have h1 : Measurable fun ω ↦ Real.exp (-∫ r, q (X r ω) ∂(timeVolume 0 s)) :=
        (measurable_exp_neg_integral_comp hX hq).comp measurable_prodMk_right
      have h2 : Measurable fun ω ↦ diffusionOperator b σ f (X s ω) - q (X s ω) * f (X s ω) :=
        hk.measurable.comp (hX.measurable.comp measurable_prodMk_left)
      exact (h1.mul h2).aestronglyMeasurable
    · filter_upwards [Iio_mem_nhds (lt_add_one s₀)] with s hs
      filter_upwards [hX.ae_continuous] with ω hω
      rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
      refine mul_le_mul ((exp_neg_integral_le (hq.comp hω) (fun r ↦ hC _) s).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (le_of_lt hs))
          (abs_nonneg C)))) (hb _) (norm_nonneg _) (Real.exp_pos _).le
    · filter_upwards [hX.ae_continuous] with ω hω
      have ha : Continuous fun s ↦ q (X s ω) := hq.comp hω
      exact ((Real.continuous_exp.comp (continuous_integral_timeVolume ha).neg).mul
        (hk.comp hω)).continuousAt
  exact hasDerivWithinAt_of_eq_add_integral_timeVolume hc
    (fun s ↦ integral_exp_neg_mul_comp_eq_of_isItoDiffusion hX hf hfc hq ⟨C, hC⟩ s) t

end AnalysisBase.Stochastic

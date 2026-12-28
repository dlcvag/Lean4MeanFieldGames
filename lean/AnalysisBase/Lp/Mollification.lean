/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MinkowskiIntegral
import AnalysisBase.Lp.MollifierSequence
import AnalysisBase.Lp.Translation

/-!
# Convolution Support, Mollification, and Density of Smooth Compactly Supported Functions in $L^p$

This file establishes the fundamental properties of convolution support and Friedrichs mollifiers
in $L^p(\mathbb{R}^d)$ following Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations* (2011), Chapter 4, Section 4.4 (printed pp. 106–110):

* `AnalysisBase.Lp.convolution_support_subset` (Proposition 4.18, p. 106): for
  $f \in L^1(\mathbb{R}^d)$ and $g \in L^p(\mathbb{R}^d)$ ($1 \le p \le \infty$),
  $\operatorname{support}(f \star g) \subseteq \operatorname{support} f + \operatorname{support} g$
  and $\operatorname{tsupport}(f \star g) \subseteq
  \overline{\operatorname{tsupport} f + \operatorname{tsupport} g}$ (with closure omitted when $f$
  has compact support, and compact support preserved when both $f$ and $g$ have compact support).
* `AnalysisBase.Lp.convolution_uniform_convergence_on_compacts` (Proposition 4.21, p. 108): if
  $(\rho_n)$ is a sequence of smooth nonnegative normalized mollifiers on $\mathbb{R}^d$ with
  $\operatorname{tsupport}(\rho_n) \subseteq \overline{B(0, 1/(n+1))}$ and $f \in C(\mathbb{R}^d)$,
  then $\rho_n \star f \in C^\infty(\mathbb{R}^d)$ and $\rho_n \star f \to f$ uniformly on every
  compact set $K \subseteq \mathbb{R}^d$.
* `AnalysisBase.Lp.mollifier_tendsto_lp` (Theorem 4.22, p. 109): if $1 \le p < \infty$ and
  $f \in L^p(\mathbb{R}^d)$, then
  $\rho_n \star f \in C^\infty(\mathbb{R}^d) \cap L^p(\mathbb{R}^d)$,
  $\|\rho_n \star f\|_{L^p} \le \|f\|_{L^p}$, and
  $\|\rho_n \star f - f\|_{L^p(\mathbb{R}^d)} \to 0$ as $n \to \infty$.
* `AnalysisBase.Lp.mollifier_tendsto_lp_of_haar`: the same four conclusions on a
  finite-dimensional real normed space with an additive Haar measure. It has the proof, and
  `mollifier_tendsto_lp` is its Euclidean case. Continuity of translation comes from
  `AnalysisBase.Lp.Translation`.
* `AnalysisBase.Lp.smooth_compact_support_dense_lp` (Corollary 4.23, p. 109): for any open set
  $\Omega \subseteq \mathbb{R}^d$ and $1 \le p < \infty$, $C_c^\infty(\Omega)$ is dense in
  $L^p(\Omega)$.
-/

open Set Function Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap Metric
open scoped ENNReal NNReal Topology Pointwise Convolution

namespace AnalysisBase.Lp

/-! ### Proposition 4.18: Support of a convolution -/

/-- **Support of a convolution** (Brezis, Proposition 4.18, p. 106).
For $f \in L^1(\mathbb{R}^d)$ and $g \in L^p(\mathbb{R}^d)$ with $1 \le p \le \infty$, the
pointwise support of $f \star g$ is contained in
$\operatorname{support} f + \operatorname{support} g$, and the topological support
$\operatorname{tsupport}(f \star g)$ is contained in
$\overline{\operatorname{tsupport} f + \operatorname{tsupport} g}$. When $f$ has compact support,
$\operatorname{tsupport}(f \star g) \subseteq
\operatorname{tsupport} f + \operatorname{tsupport} g$, and when both $f$ and $g$ have compact
support, $f \star g$ has compact support. -/
theorem convolution_support_subset {d : ℕ} {p : ℝ≥0∞} (_hp : 1 ≤ p)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (_hf : Integrable f volume)
    (_hg : MemLp g p volume) :
    Function.support (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆
      Function.support f + Function.support g ∧
    tsupport (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆
      closure (tsupport f + tsupport g) ∧
    (HasCompactSupport f →
      tsupport (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆
        tsupport f + tsupport g) ∧
    (HasCompactSupport f → HasCompactSupport g →
      HasCompactSupport (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)) := by
  have h_supp : Function.support (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆
      Function.support f + Function.support g :=
    support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
  have h_tsupp : tsupport (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆
      closure (tsupport f + tsupport g) := by
    refine closure_mono (h_supp.trans ?_)
    exact add_subset_add subset_closure subset_closure
  refine ⟨h_supp, h_tsupp, fun hcf => ?_, fun hcf hcg =>
    hcf.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcg⟩
  have h_closed : IsClosed (tsupport f + tsupport g) :=
    (isClosed_tsupport g).add_left_of_isCompact hcf
  exact h_tsupp.trans h_closed.closure_eq.subset

/-! ### Helper lemmas for mollifier sequences -/

private lemma hasCompactSupport_of_tsupport_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} {r : ℝ}
    (hφ : tsupport φ ⊆ Metric.closedBall (0 : E) r) :
    HasCompactSupport φ :=
  (isCompact_closedBall (0 : E) r).of_isClosed_subset
    (isClosed_tsupport φ) hφ

private lemma support_subset_ball_two_div {E : Type*} [NormedAddCommGroup E] {ρ : ℕ → E → ℝ}
    (hρ_supp : ∀ n, tsupport (ρ n) ⊆
      Metric.closedBall (0 : E) (1 / ((n : ℝ) + 1)))
    (n : ℕ) :
    Function.support (ρ n) ⊆
      Metric.ball (0 : E) (2 / ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h_lt : 1 / ((n : ℝ) + 1) < 2 / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_right one_lt_two hn_pos
  exact subset_closure.trans ((hρ_supp n).trans (closedBall_subset_ball h_lt))

/-! ### Proposition 4.21: Uniform convergence of mollifications on compact sets -/

/-- **Uniform convergence of mollifiers on compact sets** (Brezis, Proposition 4.21, p. 108).
Let $(\rho_n)$ be a sequence of smooth nonnegative normalized mollifiers on $\mathbb{R}^d$ with
$\operatorname{tsupport}(\rho_n) \subseteq \overline{B(0, 1/(n+1))}$. If
$f : \mathbb{R}^d \to \mathbb{R}$ is continuous, then $\rho_n \star f \in C^\infty(\mathbb{R}^d)$
for every $n$ and $\rho_n \star f \to f$ uniformly on every compact subset
$K \subseteq \mathbb{R}^d$. -/
theorem convolution_uniform_convergence_on_compacts {d : ℕ}
    {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n))
    (hρ_supp : ∀ n, tsupport (ρ n) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / ((n : ℝ) + 1)))
    (hρ_int : ∀ n, ∫ x, ρ n x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) = 1)
    (hρ_nonneg : ∀ n x, 0 ≤ ρ n x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)) ∧
    TendstoUniformlyOn
      (fun n x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) f atTop K ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x‖ < ε := by
  let E := EuclideanSpace ℝ (Fin d)
  have h_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞)
      ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := fun n =>
    (hasCompactSupport_of_tsupport_subset_closedBall (hρ_supp n)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (hρ_smooth n) hf.locallyIntegrable
  have h_eps : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x‖ < ε := by
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    let K' : Set E := K + Metric.closedBall (0 : E) 2
    have hK'_cpt : IsCompact K' := hK.add (isCompact_closedBall (0 : E) 2)
    have h_uc : UniformContinuousOn f K' :=
      hK'_cpt.uniformContinuousOn_of_continuous hf.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp h_uc (ε / 2) hε2
    have h_tendsto : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [h_tendsto.eventually (gt_mem_nhds hδ_pos)] with n hn x hxK
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hR_le_two : 2 / ((n : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ hn_pos]
      linarith
    have h_supp_ball : Function.support (ρ n) ⊆ Metric.ball (0 : E) (2 / ((n : ℝ) + 1)) :=
      support_subset_ball_two_div hρ_supp n
    have h_near : ∀ y ∈ Metric.ball x (2 / ((n : ℝ) + 1)), dist (f y) (f x) ≤ ε / 2 := by
      intro y hy
      have hxK' : x ∈ K' := by
        refine ⟨x, hxK, 0, mem_closedBall_self (by norm_num), add_zero x⟩
      have hyK' : y ∈ K' := by
        refine ⟨x, hxK, y - x, ?_, add_sub_cancel x y⟩
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        exact (mem_ball.mp hy).le.trans hR_le_two
      have hdist_lt : dist y x < δ := (mem_ball.mp hy).trans hn
      exact (hδ y hyK' x hxK' hdist_lt).le
    have h_conv_le :
        dist (((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) (f x) ≤ ε / 2 :=
      dist_convolution_le hε2.le h_supp_ball (hρ_nonneg n) (hρ_int n)
        hf.aestronglyMeasurable h_near
    rw [← dist_eq_norm]
    exact h_conv_le.trans_lt (half_lt_self hε)
  have h_unif : TendstoUniformlyOn
      (fun n x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) f atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h_eps ε hε] with n hn x hxK
    rw [dist_comm, dist_eq_norm]
    exact hn x hxK
  exact ⟨h_smooth, h_unif, h_eps⟩

/-! ### Theorem 4.22: Convergence of mollifications in $L^p(\mathbb{R}^d)$ -/

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convolution of real functions is commutative (with the scalar product as pairing). -/
theorem convolution_lsmul_comm (μ : Measure E) [μ.IsAddHaarMeasure] (f g : E → ℝ) (z : E) :
    (f ⋆[lsmul ℝ ℝ, μ] g) z = (g ⋆[lsmul ℝ ℝ, μ] f) z := by
  rw [convolution_eq_swap]
  change _ = ∫ t, lsmul ℝ ℝ (g t) (f (z - t)) ∂μ
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [mul_comm]

variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Convergence of mollifiers in $L^p$ for a Haar measure** (Brezis, Theorem 4.22, p. 109, with
the finite-dimensional space `E` and the additive Haar measure `μ` as parameters).
Let $1 \le p < \infty$ and let $(\rho_n)$ be a sequence of smooth nonnegative normalized mollifiers
on $E$ with $\operatorname{tsupport}(\rho_n) \subseteq \overline{B(0, 1/(n+1))}$. For
every $f \in L^p(\mu)$, $\rho_n \star f \in C^\infty(E) \cap L^p(\mu)$
with $\|\rho_n \star f\|_{L^p(\mu)} \le \|f\|_{L^p(\mu)}$ for all $n$, and
$\|\rho_n \star f - f\|_{L^p(\mu)} \to 0$ as $n \to \infty$. -/
theorem mollifier_tendsto_lp_of_haar {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {ρ : ℕ → E → ℝ}
    (hρ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n))
    (hρ_supp : ∀ n, tsupport (ρ n) ⊆
      Metric.closedBall (0 : E) (1 / ((n : ℝ) + 1)))
    (hρ_int : ∀ n, ∫ x, ρ n x ∂μ = 1)
    (hρ_nonneg : ∀ n x, 0 ≤ ρ n x)
    {f : E → ℝ}
    (hf : MemLp f p μ) :
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)) ∧
    (∀ n, MemLp ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) p μ) ∧
    (∀ n, eLpNorm ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) p μ ≤
      eLpNorm f p μ) ∧
    Tendsto
      (fun n => eLpNorm
        (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - f x) p μ)
      atTop (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp_one
  have hp_ne_zero : p ≠ 0 := hp_pos.ne'
  have hp_toReal_one : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp_one
  have hp_toReal_pos : 0 < p.toReal := zero_lt_one.trans_le hp_toReal_one
  have hρ_cs : ∀ n, HasCompactSupport (ρ n) := fun n =>
    hasCompactSupport_of_tsupport_subset_closedBall (hρ_supp n)
  have hρ_cont : ∀ n, Continuous (ρ n) := fun n => (hρ_smooth n).continuous
  have hρ_integrable : ∀ n, Integrable (ρ n) μ := fun n =>
    integrable_of_integral_eq_one (hρ_int n)
  have h_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞)
      ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) := fun n =>
    (hρ_cs n).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hρ_smooth n) (hf.locallyIntegrable hp_one)
  set f' : E → ℝ := hf.aestronglyMeasurable.mk f
  have hf'_meas : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf'_ae : f' =ᵐ[μ] f := hf.aestronglyMeasurable.ae_eq_mk.symm
  have hf'_memLp : MemLp f' p μ := hf.ae_eq hf'_ae.symm
  have h_norm_le : ∀ n,
      eLpNorm ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) p μ ≤
        eLpNorm f p μ := by
    intro n
    have hρ_meas : Measurable (ρ n) := (hρ_cont n).measurable
    have hconv_eq : ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f') =
        ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
      convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (ae_eq_refl (ρ n)) hf'_ae
    rw [← hconv_eq, ← eLpNorm_congr_ae hf'_ae]
    have hptwise : ∀ x : E,
        ‖((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f') x‖ₑ ≤
          ∫⁻ y, ENNReal.ofReal (ρ n y) * ‖f' (x - y)‖ₑ ∂μ := by
      intro x
      rw [convolution_lsmul]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
      rw [smul_eq_mul, enorm_mul, Real.enorm_of_nonneg (hρ_nonneg n y)]
    set g₀ : E → E → ℝ≥0∞ := fun x y => ENNReal.ofReal (ρ n y) * ‖f' (x - y)‖ₑ
    have hg₀_meas : Measurable (Function.uncurry g₀) :=
      ((ENNReal.measurable_ofReal.comp hρ_meas).comp measurable_snd).mul
        (hf'_meas.comp (measurable_fst.sub measurable_snd)).enorm
    have hMink := AnalysisBase.Lp.lintegral_Lp_lintegral_le (μ := μ)
      (ν := μ) hp_toReal_one hg₀_meas
    have h_inner : ∀ y : E,
        (∫⁻ x, (g₀ x y) ^ p.toReal ∂μ) ^ (1 / p.toReal) =
          ENNReal.ofReal (ρ n y) * eLpNorm f' p μ := by
      intro y
      have h_shift_meas : Measurable (fun x : E => f' (x - y)) :=
        hf'_meas.comp (measurable_id.sub_const y)
      have h_int : ∫⁻ x, (g₀ x y) ^ p.toReal ∂μ =
          ENNReal.ofReal (ρ n y) ^ p.toReal * ∫⁻ x, ‖f' (x - y)‖ₑ ^ p.toReal ∂μ := by
        calc ∫⁻ x, (g₀ x y) ^ p.toReal ∂μ
            = ∫⁻ x, ENNReal.ofReal (ρ n y) ^ p.toReal *
                ‖f' (x - y)‖ₑ ^ p.toReal ∂μ :=
              lintegral_congr fun x => ENNReal.mul_rpow_of_nonneg _ _ hp_toReal_pos.le
          _ = ENNReal.ofReal (ρ n y) ^ p.toReal *
                ∫⁻ x, ‖f' (x - y)‖ₑ ^ p.toReal ∂μ :=
              lintegral_const_mul _ (h_shift_meas.enorm.pow_const _)
      have h_shift_eLp : eLpNorm (fun x : E => f' (x - y)) p μ = eLpNorm f' p μ :=
        eLpNorm_comp_measurePreserving hf'_meas.aestronglyMeasurable
          (measurePreserving_sub_right μ y)
      rw [h_int, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_toReal_pos.le),
        ← ENNReal.rpow_mul, mul_one_div, div_self hp_toReal_pos.ne', ENNReal.rpow_one,
        ← eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_top
          h_shift_meas.aestronglyMeasurable,
        h_shift_eLp]
    have hint_one : ∫⁻ y, ENNReal.ofReal (ρ n y) ∂μ = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hρ_integrable n)
        (Eventually.of_forall (hρ_nonneg n)), hρ_int n, ENNReal.ofReal_one]
    have h_meas_conv : AEStronglyMeasurable
        ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f') μ :=
      ((hρ_cs n).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hρ_cont n)
        (hf'_memLp.locallyIntegrable hp_one)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_top h_meas_conv]
    calc (∫⁻ x, ‖((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f') x‖ₑ ^ p.toReal ∂μ) ^
            (1 / p.toReal)
        ≤ (∫⁻ x, (∫⁻ y, g₀ x y ∂μ) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
          refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_)
            (one_div_nonneg.mpr hp_toReal_pos.le)
          exact ENNReal.rpow_le_rpow (hptwise x) hp_toReal_pos.le
      _ ≤ ∫⁻ y, (∫⁻ x, (g₀ x y) ^ p.toReal ∂μ) ^ (1 / p.toReal) ∂μ := hMink
      _ = ∫⁻ y, ENNReal.ofReal (ρ n y) * eLpNorm f' p μ ∂μ :=
          lintegral_congr h_inner
      _ = (∫⁻ y, ENNReal.ofReal (ρ n y) ∂μ) * eLpNorm f' p μ :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hρ_meas)
      _ = eLpNorm f' p μ := by rw [hint_one, one_mul]
  have h_memLp : ∀ n, MemLp ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) p μ :=
    fun n => (h_norm_le n).trans_lt hf
  have h_tendsto : Tendsto
      (fun n => eLpNorm
        (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - f x) p μ)
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    let ε' : ℝ := (min ε 1).toReal / 2
    have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
    have hmin_lt_top : min ε 1 < ⊤ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top
    have hε'_pos : 0 < ε' := half_pos (ENNReal.toReal_pos hmin_pos.ne' hmin_lt_top.ne)
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_translate_eLpNorm_lt hp_one hp_top hf hε'_pos
    have h_two_div : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [h_two_div.eventually (gt_mem_nhds hδ_pos)] with n hn
    have hρ_meas : Measurable (ρ n) := (hρ_cont n).measurable
    have hsupp_sub : Function.support (ρ n) ⊆ Metric.ball (0 : E) δ :=
      (support_subset_ball_two_div hρ_supp n).trans (ball_subset_ball hn.le)
    have hptwise : ∀ x : E,
        ‖((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f') x - f' x‖ₑ ≤
          ∫⁻ y, ENNReal.ofReal (ρ n y) * ‖f' (x - y) - f' x‖ₑ ∂μ := by
      intro x
      have hint1 : Integrable (fun y => ρ n y * f' (x - y)) μ :=
        (hρ_cs n).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) (hρ_cont n)
          (hf'_memLp.locallyIntegrable hp_one) x
      have hint2 : Integrable (fun y => ρ n y * f' x) μ :=
        (hρ_integrable n).mul_const _
      have hsub : ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f') x - f' x =
          ∫ y, ρ n y * (f' (x - y) - f' x) ∂μ := by
        have hRHS : ∫ y, ρ n y * (f' (x - y) - f' x) ∂μ =
            (∫ y, ρ n y * f' (x - y) ∂μ) - ∫ y, ρ n y * f' x ∂μ := by
          rw [← integral_sub hint1 hint2]
          exact integral_congr_ae (Eventually.of_forall fun y => by ring)
        have hconst_int : ∫ y, ρ n y * f' x ∂μ = f' x := by
          rw [integral_mul_const, hρ_int n, one_mul]
        rw [hRHS, convolution_lsmul, hconst_int]
        rfl
      rw [hsub]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
      rw [enorm_mul, Real.enorm_of_nonneg (hρ_nonneg n y)]
    set g : E → E → ℝ≥0∞ := fun x y => ENNReal.ofReal (ρ n y) * ‖f' (x - y) - f' x‖ₑ
    have hg_meas : Measurable (Function.uncurry g) :=
      ((ENNReal.measurable_ofReal.comp hρ_meas).comp measurable_snd).mul
        (((hf'_meas.comp (measurable_fst.sub measurable_snd)).sub
          (hf'_meas.comp measurable_fst)).enorm)
    have hMink := AnalysisBase.Lp.lintegral_Lp_lintegral_le (μ := μ)
      (ν := μ) hp_toReal_one hg_meas
    have h_inner_eq : ∀ y : E,
        (∫⁻ x, (g x y) ^ p.toReal ∂μ) ^ (1 / p.toReal) =
          ENNReal.ofReal (ρ n y) * eLpNorm (fun x => f' (x - y) - f' x) p μ := by
      intro y
      have hΔ_meas : Measurable (fun x : E => f' (x - y) - f' x) :=
        (hf'_meas.comp (measurable_id.sub_const y)).sub hf'_meas
      have h_int : ∫⁻ x, (g x y) ^ p.toReal ∂μ =
          ENNReal.ofReal (ρ n y) ^ p.toReal *
            ∫⁻ x, ‖f' (x - y) - f' x‖ₑ ^ p.toReal ∂μ := by
        calc ∫⁻ x, (g x y) ^ p.toReal ∂μ
            = ∫⁻ x, ENNReal.ofReal (ρ n y) ^ p.toReal *
                ‖f' (x - y) - f' x‖ₑ ^ p.toReal ∂μ :=
              lintegral_congr fun x => ENNReal.mul_rpow_of_nonneg _ _ hp_toReal_pos.le
          _ = ENNReal.ofReal (ρ n y) ^ p.toReal *
                ∫⁻ x, ‖f' (x - y) - f' x‖ₑ ^ p.toReal ∂μ :=
              lintegral_const_mul _ (hΔ_meas.enorm.pow_const _)
      rw [h_int, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_toReal_pos.le),
        ← ENNReal.rpow_mul, mul_one_div, div_self hp_toReal_pos.ne', ENNReal.rpow_one,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_top hΔ_meas.aestronglyMeasurable]
    have h_pointwise_bd : ∀ y : E,
        ENNReal.ofReal (ρ n y) * eLpNorm (fun x => f' (x - y) - f' x) p μ ≤
          ENNReal.ofReal (ρ n y) * ENNReal.ofReal ε' := by
      intro y
      by_cases hy : y ∈ Metric.ball (0 : E) δ
      · have hy_norm : ‖-y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have h_shift_ae : (fun x => f' (x - y)) =ᵐ[μ] (fun x => f (x - y)) :=
          (measurePreserving_sub_right μ y).quasiMeasurePreserving.ae_eq_comp hf'_ae
        have h_diff_ae : (fun x => f' (x - y) - f' x) =ᵐ[μ]
            (fun x => f (x + (-y)) - f x) := by
          filter_upwards [h_shift_ae, hf'_ae] with x hx1 hx2
          rw [hx1, hx2, ← sub_eq_add_neg]
        rw [eLpNorm_congr_ae h_diff_ae]
        have h_le := (hδ (-y) hy_norm).le
        gcongr
      · have hρ_zero : ρ n y = 0 := by
          by_contra hne
          exact hy (hsupp_sub hne)
        simp [hρ_zero]
    have hint_one : ∫⁻ y, ENNReal.ofReal (ρ n y) ∂μ = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hρ_integrable n)
        (Eventually.of_forall (hρ_nonneg n)), hρ_int n, ENNReal.ofReal_one]
    have h_outer_bd :
        ∫⁻ y, (∫⁻ x, (g x y) ^ p.toReal ∂μ) ^ (1 / p.toReal) ∂μ ≤
          ENNReal.ofReal ε' := by
      calc ∫⁻ y, (∫⁻ x, (g x y) ^ p.toReal ∂μ) ^ (1 / p.toReal) ∂μ
          = ∫⁻ y, ENNReal.ofReal (ρ n y) *
              eLpNorm (fun x => f' (x - y) - f' x) p μ ∂μ :=
            lintegral_congr h_inner_eq
        _ ≤ ∫⁻ y, ENNReal.ofReal (ρ n y) * ENNReal.ofReal ε' ∂μ :=
            lintegral_mono h_pointwise_bd
        _ = (∫⁻ y, ENNReal.ofReal (ρ n y) ∂μ) * ENNReal.ofReal ε' :=
            lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hρ_meas)
        _ = ENNReal.ofReal ε' := by rw [hint_one, one_mul]
    have h_meas_conv_sub : AEStronglyMeasurable
        (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f') x - f' x) μ :=
      ((hρ_cs n).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hρ_cont n)
        (hf'_memLp.locallyIntegrable hp_one)).aestronglyMeasurable.sub
        hf'_meas.aestronglyMeasurable
    have hmain_eLp :
        eLpNorm (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f') x - f' x)
          p μ ≤ ENNReal.ofReal ε' := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_top h_meas_conv_sub]
      have hstep :
          (∫⁻ x, ‖((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f') x - f' x‖ₑ ^
              p.toReal ∂μ) ^ (1 / p.toReal) ≤
            (∫⁻ x, (∫⁻ y, g x y ∂μ) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_)
          (one_div_nonneg.mpr hp_toReal_pos.le)
        exact ENNReal.rpow_le_rpow (hptwise x) hp_toReal_pos.le
      exact hstep.trans (hMink.trans h_outer_bd)
    have hconv_eq : ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f') =
        ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
      convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (ae_eq_refl (ρ n)) hf'_ae
    have htransfer :
        eLpNorm (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - f x)
          p μ =
        eLpNorm (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f') x - f' x)
          p μ := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hf'_ae] with x hx
      rw [← hconv_eq, hx]
    have hε'_le_ε : ENNReal.ofReal ε' ≤ ε := by
      have h1 : ε' ≤ (min ε 1).toReal := half_le_self ENNReal.toReal_nonneg
      calc ENNReal.ofReal ε'
          ≤ ENNReal.ofReal (min ε 1).toReal := ENNReal.ofReal_le_ofReal h1
        _ = min ε 1 := ENNReal.ofReal_toReal hmin_lt_top.ne
        _ ≤ ε := min_le_left ε 1
    exact (htransfer.le.trans hmain_eLp).trans hε'_le_ε
  exact ⟨h_smooth, h_memLp, h_norm_le, h_tendsto⟩

end Haar

/-- **Convergence of mollifiers in $L^p(\mathbb{R}^d)$** (Brezis, Theorem 4.22, p. 109).
Let $1 \le p < \infty$ and let $(\rho_n)$ be a sequence of smooth nonnegative normalized mollifiers
on $\mathbb{R}^d$ with $\operatorname{tsupport}(\rho_n) \subseteq \overline{B(0, 1/(n+1))}$. For
every $f \in L^p(\mathbb{R}^d)$, $\rho_n \star f \in C^\infty(\mathbb{R}^d) \cap L^p(\mathbb{R}^d)$
with $\|\rho_n \star f\|_{L^p(\mathbb{R}^d)} \le \|f\|_{L^p(\mathbb{R}^d)}$ for all $n$, and
$\|\rho_n \star f - f\|_{L^p(\mathbb{R}^d)} \to 0$ as $n \to \infty$. -/
theorem mollifier_tendsto_lp {d : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n))
    (hρ_supp : ∀ n, tsupport (ρ n) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / ((n : ℝ) + 1)))
    (hρ_int : ∀ n, ∫ x, ρ n x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) = 1)
    (hρ_nonneg : ∀ n x, 0 ≤ ρ n x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)) ∧
    (∀ n, MemLp ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p volume) ∧
    (∀ n, eLpNorm ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p volume ≤
      eLpNorm f p volume) ∧
    Tendsto
      (fun n => eLpNorm
        (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x) p volume)
      atTop (𝓝 0) :=
  mollifier_tendsto_lp_of_haar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    hp_one hp_top hρ_smooth hρ_supp hρ_int hρ_nonneg hf

/-! ### Corollary 4.23: Density of $C_c^\infty(\Omega)$ in $L^p(\Omega)$ -/

/-- Canonical smooth bump mollifier sequence on $\mathbb{R}^d$ with outer radius $1/(n+1)$. -/
private noncomputable abbrev stdBump (d : ℕ) (n : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  mollifierBump (EuclideanSpace ℝ (Fin d)) n

private lemma stdMollifier_props (d : ℕ) :
    let ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n => (stdBump d n).normed volume
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n)) ∧
    (∀ n, tsupport (ρ n) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / ((n : ℝ) + 1))) ∧
    (∀ n, ∫ x, ρ n x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) = 1) ∧
    (∀ n x, 0 ≤ ρ n x) :=
  mollifier_props (EuclideanSpace ℝ (Fin d)) volume

/-- **Density of $C_c^\infty(\Omega)$ in $L^p(\Omega)$** (Brezis, Corollary 4.23, p. 109).
Let $\Omega \subseteq \mathbb{R}^d$ be an open set and let $1 \le p < \infty$. For every
$f \in L^p(\Omega)$ and every $\varepsilon > 0$, there exists $g : \mathbb{R}^d \to \mathbb{R}$
such that $g \in C^\infty(\mathbb{R}^d)$, $g$ has compact support with
$\operatorname{tsupport} g \subseteq \Omega$, $g \in L^p(\Omega)$, and
$\|f - g\|_{L^p(\Omega)} < \varepsilon$. -/
theorem smooth_compact_support_dense_lp {d : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f p (volume.restrict Ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      HasCompactSupport g ∧
      tsupport g ⊆ Ω ∧
      MemLp g p (volume.restrict Ω) ∧
      eLpNorm (fun x => f x - g x) p (volume.restrict Ω) < ENNReal.ofReal ε := by
  let E := EuclideanSpace ℝ (Fin d)
  let μΩ : Measure E := volume.restrict Ω
  let P : (E → ℝ) → Prop := fun g =>
    ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧ MemLp g p μΩ
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have hε2_ne : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hε2_pos).ne'
  have h_ind : ∃ g : E → ℝ, eLpNorm (f - g) p μΩ ≤ ENNReal.ofReal (ε / 2) ∧ P g := by
    refine hf.induction_dense hp_top P ?_ ?_ hε2_ne
    · intro c s hs hμs δ hδ
      let t : Set E := s ∩ Ω
      have ht_meas : MeasurableSet t := hs.inter hΩ.measurableSet
      have ht_sub : t ⊆ Ω := inter_subset_right
      have ht_vol : volume t < ∞ := by
        simpa [t, μΩ, Measure.restrict_apply hs] using hμs
      have hδ2_ne : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
      obtain ⟨η, hη_pos, hη⟩ :=
        exists_eLpNorm_indicator_le (μ := (volume : Measure E)) hp_top c hδ2_ne
      have hη_ne : (η : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hη_pos).ne'
      obtain ⟨K, hKt, hK_cpt, hK_cl, hμ_diff⟩ :=
        ht_meas.exists_isCompact_isClosed_sdiff_lt ht_vol.ne hη_ne
      let h : E → ℝ := K.indicator (fun _ => c)
      have hh_memLp : MemLp h p volume :=
        memLp_indicator_const p hK_cl.measurableSet.nullMeasurableSet c
          (Or.inr hK_cpt.measure_lt_top.ne)
      have hh_cs : HasCompactSupport h :=
        HasCompactSupport.intro hK_cpt fun x hx => indicator_of_notMem hx _
      have h_diff1 : eLpNorm (h - t.indicator (fun _ => c)) p volume ≤ δ / 2 := by
        rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff hKt]
        exact hη (t \ K) hμ_diff.le (ht_meas.diff hK_cl.measurableSet).nullMeasurableSet
      have hKΩ : K ⊆ Ω := hKt.trans ht_sub
      obtain ⟨V, hV_nhds, hKV⟩ := compact_open_separated_add_right hK_cpt hΩ hKΩ
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
      let ρ : ℕ → E → ℝ := fun n => (stdBump d n).normed volume
      obtain ⟨hρ_smooth, hρ_supp, hρ_int, hρ_nonneg⟩ := stdMollifier_props d
      obtain ⟨h_conv_smooth, h_conv_memLp, _, h_conv_tendsto⟩ :=
        mollifier_tendsto_lp hp_one hp_top hρ_smooth hρ_supp hρ_int hρ_nonneg hh_memLp
      have h_one_div : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h_ev1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < r :=
        h_one_div.eventually (gt_mem_nhds hr_pos)
      have h_ev2 : ∀ᶠ n : ℕ in atTop,
          eLpNorm (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - h x)
            p volume ≤ δ / 2 :=
        ENNReal.tendsto_nhds_zero.mp h_conv_tendsto (δ / 2) (ENNReal.half_pos hδ)
      obtain ⟨n, hn_r, hn_eLp⟩ := (h_ev1.and h_ev2).exists
      let g : E → ℝ := (ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
      have hρn_cs : HasCompactSupport (ρ n) :=
        hasCompactSupport_of_tsupport_subset_closedBall (hρ_supp n)
      have hρn_int : Integrable (ρ n) volume := integrable_of_integral_eq_one (hρ_int n)
      have h_supp_props := convolution_support_subset hp_one hρn_int hh_memLp
      have hg_cs : HasCompactSupport g := h_supp_props.2.2.2 hρn_cs hh_cs
      have hg_tsupp_sub : tsupport g ⊆ Ω := by
        have hts_h : tsupport h ⊆ K :=
          closure_minimal support_indicator_subset hK_cl
        calc tsupport g
            ⊆ tsupport (ρ n) + tsupport h := h_supp_props.2.2.1 hρn_cs
          _ ⊆ Metric.closedBall (0 : E) (1 / ((n : ℝ) + 1)) + K :=
              add_subset_add (hρ_supp n) hts_h
          _ = K + Metric.closedBall (0 : E) (1 / ((n : ℝ) + 1)) := add_comm _ _
          _ ⊆ K + Metric.ball (0 : E) r :=
              add_subset_add_left (closedBall_subset_ball hn_r)
          _ ⊆ K + V := add_subset_add_left hr_sub
          _ ⊆ Ω := hKV
      have hg_memLp_Ω : MemLp g p μΩ := (h_conv_memLp n).restrict Ω
      have h_vol_diff : eLpNorm (g - t.indicator (fun _ => c)) p volume ≤ δ := by
        have h_eq : g - t.indicator (fun _ => c) =
            (g - h) + (h - t.indicator (fun _ => c)) := by
          ext x; simp [Pi.sub_apply, Pi.add_apply]
        calc eLpNorm (g - t.indicator (fun _ => c)) p volume
            = eLpNorm ((g - h) + (h - t.indicator (fun _ => c))) p volume := by rw [h_eq]
          _ ≤ eLpNorm (g - h) p volume +
                eLpNorm (h - t.indicator (fun _ => c)) p volume :=
              eLpNorm_add_le hp_one
          _ ≤ δ / 2 + δ / 2 := add_le_add hn_eLp h_diff1
          _ = δ := ENNReal.add_halves δ
      have h_ae_Ω : (g - s.indicator (fun _ => c)) =ᵐ[μΩ] (g - t.indicator (fun _ => c)) := by
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
        by_cases hxs : x ∈ s <;> simp [t, Pi.sub_apply, hxs, hxΩ]
      have h_Ω_diff : eLpNorm (g - s.indicator (fun _ => c)) p μΩ ≤ δ := by
        rw [eLpNorm_congr_ae h_ae_Ω]
        exact (eLpNorm_restrict_le _ p volume Ω).trans h_vol_diff
      exact ⟨g, h_Ω_diff, h_conv_smooth n, hg_cs, hg_tsupp_sub, hg_memLp_Ω⟩
    · rintro g₁ g₂ ⟨h1_sm, h1_cs, h1_sub, h1_lp⟩ ⟨h2_sm, h2_cs, h2_sub, h2_lp⟩
      exact ⟨h1_sm.add h2_sm, h1_cs.add h2_cs,
        (tsupport_add _ _).trans (union_subset h1_sub h2_sub), h1_lp.add h2_lp⟩
  obtain ⟨g, hg_dist, hg_sm, hg_cs, hg_sub, hg_lp⟩ := h_ind
  refine ⟨g, hg_sm, hg_cs, hg_sub, hg_lp, ?_⟩
  exact hg_dist.trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))

end AnalysisBase.Lp

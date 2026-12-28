/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Convolution Support, Mollification, and Density in $L^p$

Target statements for `AnalysisBase.Lp.Mollification`:

* `AnalysisBase.Lp.convolution_support_subset`
* `AnalysisBase.Lp.convolution_uniform_convergence_on_compacts`
* `AnalysisBase.Lp.mollifier_tendsto_lp`
* `AnalysisBase.Lp.smooth_compact_support_dense_lp`
-/

open Set Function Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap Metric
open scoped ENNReal NNReal Topology Pointwise Convolution

namespace AnalysisBase.Lp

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
  sorry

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
  sorry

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
      atTop (𝓝 0) := by
  sorry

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
  sorry

end AnalysisBase.Lp

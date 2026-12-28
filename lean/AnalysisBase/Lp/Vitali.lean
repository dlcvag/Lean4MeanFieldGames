/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Egorov's Theorem, Convergence in Measure, and Vitali's Convergence Theorem

This module provides textbook-form statements and proofs for three classical convergence theorems
on finite measure spaces in the `AnalysisBase.Lp` namespace:

1. `AnalysisBase.Lp.egorov_theorem`: Egorov's theorem (`Egorov-Theorem`), stating that almost
   everywhere convergence of strongly measurable real-valued functions on a finite measure space is
   uniform outside a measurable set of arbitrarily small measure.
2. `AnalysisBase.Lp.tendstoInMeasure_subsequence_ae`: the Riesz subsequence theorem and Lebesgue's
   theorem (`Tendsto-In-Measure-Subsequence-AE`), stating that convergence in measure yields an
   almost-everywhere convergent subsequence, and almost-everywhere convergence on a finite measure
   space implies convergence in measure.
3. `AnalysisBase.Lp.vitali_convergence_theorem`: Vitali's convergence theorem
   (`Vitali-Convergence-Theorem`), characterizing strong $L^p$ convergence ($1 \le p < \infty$) on
   a finite measure space by convergence in measure together with $p$-uniform integrability.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

/-- **Egorov's theorem** (Brezis, §4.5, Theorem 4.29, p. 115; Evans–Gariepy, §1.2, Theorem 1.13,
p. 20; Bogachev, Vol. I, §2.2, Theorem 2.2.1, p. 112): on a finite measure space $(\alpha, \mu)$,
if strongly measurable functions $f_n : \alpha \to \mathbb{R}$ converge $\mu$-almost everywhere to
a strongly measurable function $g : \alpha \to \mathbb{R}$, then for every $\varepsilon > 0$ there
is a measurable set $t \subseteq \alpha$ with $\mu(t) \le \varepsilon$ outside which $f_n \to g$
uniformly. -/
theorem egorov_theorem {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, StronglyMeasurable (f n))
    (hg : StronglyMeasurable g)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set α, MeasurableSet t ∧ μ t ≤ ENNReal.ofReal ε ∧
      TendstoUniformlyOn f g atTop tᶜ :=
  tendstoUniformlyOn_of_ae_tendsto' (fun n => (hf n).aestronglyMeasurable) hfg
    (ENNReal.ofReal_pos.mpr hε)

/-- **Convergence in measure and almost-everywhere convergence** (Bogachev, Vol. I, §2.2,
Theorems 2.2.3 and 2.2.5, pp. 113–114; Brezis, Exercise 4.14, question 1, p. 122): on a finite
measure space $(\alpha, \mu)$, for $\mu$-almost everywhere strongly measurable functions
$f_n : \alpha \to \mathbb{R}$, convergence in measure to $g$ implies the existence of a strictly
increasing subsequence converging $\mu$-almost everywhere to $g$, and $\mu$-almost everywhere
convergence to $g$ implies convergence in measure. -/
theorem tendstoInMeasure_subsequence_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) :
    (TendstoInMeasure μ f atTop g →
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ᵐ x ∂μ, Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x))) ∧
    ((∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      TendstoInMeasure μ f atTop g) :=
  ⟨fun h => h.exists_seq_tendsto_ae, tendstoInMeasure_of_tendsto_ae hf⟩

/-- **Vitali's convergence theorem** (Bogachev, Vol. I, §4.5, Theorem 4.5.4, p. 268; Brezis,
Exercise 4.14, question 4, p. 122): on a finite measure space $(\alpha, \mu)$, for
$1 \le p < \infty$ and $f_n, g \in L^p(\mu)$, the sequence $f_n$ converges to $g$ in $L^p(\mu)$ if
and only if $f_n$ converges to $g$ in measure and $(f_n)$ is $p$-uniformly integrable. -/
theorem vitali_convergence_theorem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, MemLp (f n) p μ) (hg : MemLp g p μ) :
    Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) ↔
      TendstoInMeasure μ f atTop g ∧ UnifIntegrable f p μ :=
  (tendstoInMeasure_iff_tendsto_Lp_finite hp hp_top hf hg).symm

end AnalysisBase.Lp

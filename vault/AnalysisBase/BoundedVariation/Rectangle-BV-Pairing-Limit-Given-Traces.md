---
type: "theorem"
title: "Limit of pairings with derivatives of zero-trace approximations, given a Gauss–Green formula"
summary: "On a rectangle, if f satisfies a Gauss–Green formula in one coordinate with an interior derivative measure and integrable boundary traces, f_k → f in L¹ with zero trace on the two sides normal to that coordinate and weak derivatives in that coordinate bounded in L¹, and φ_k → φ uniformly on the closed rectangle, then ∫ φ_k ∂f_k converges to ∫ φ d(∂f) minus the boundary term."
tags: ["analysis", "bounded-variation", "traces", "rectangle", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.tendsto_integral_mul_deriv_t_of_zero_trace", "AnalysisBase.BoundedVariation.tendsto_integral_mul_deriv_x_of_zero_trace"]
challenge: "Challenges.AnalysisBase.BoundedVariation.RectangleLimit"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $\Omega = (a, b) \times (c, d)$ and $K = [a, b] \times [c, d]$. Integrals over $\Omega$ are with respect to Lebesgue measure; a signed measure $\mu$ is integrated against $\zeta$ as $\int \zeta\,d\mu^+ - \int \zeta\,d\mu^-$.

(First variable.) Suppose

* $f$ is integrable on $\Omega$, $\mu_t$ is a finite signed Borel measure on $\mathbb{R}^2$ vanishing on every measurable set disjoint from $\Omega$, and $f_a, f_b$ are integrable on $(c, d)$, with the Gauss–Green formula
$$\int_\Omega f\,\partial_t\zeta = -\int \zeta\,d\mu_t + \int_c^d \bigl(f_b(x)\zeta(b, x) - f_a(x)\zeta(a, x)\bigr)\,dx \quad\text{for every } \zeta \in C^1(\mathbb{R}^2);$$
* $f_k, g_k$ are integrable on $\Omega$ with $\int_\Omega \zeta g_k = -\int_\Omega f_k\,\partial_t\zeta$ for every $\zeta \in C^1(\mathbb{R}^2)$ (so $g_k$ is the weak $t$-derivative of $f_k$ on $\Omega$, and $f_k$ has zero trace on the two sides $\{a\} \times (c, d)$ and $\{b\} \times (c, d)$; nothing is assumed about $f_k$ in the variable $x$, so $f_k$ need not vanish on the other two sides, nor be of bounded variation), $\int_\Omega |f_k - f| \to 0$, and $\int_\Omega |g_k| \le M$ for all $k$;
* $\varphi_k, \varphi$ are continuous on $K$ and $\varphi_k \to \varphi$ uniformly on $K$.

Then each $\varphi_k g_k$ is integrable on $\Omega$, $\varphi$ is integrable for $\mu_t^\pm$, the boundary integrand is integrable on $(c, d)$, and
$$\lim_{k \to \infty} \int_\Omega \varphi_k g_k = \int \varphi\,d\mu_t - \int_c^d \bigl(f_b(x)\varphi(b, x) - f_a(x)\varphi(a, x)\bigr)\,dx.$$

(Second variable.) The same with $\partial_x$, a measure $\mu_x$, traces $f_c, f_d$ integrable on $(a, b)$, derivatives $h_k$, and boundary term $\int_a^b \bigl(f_d(t)\varphi(t, d) - f_c(t)\varphi(t, c)\bigr)\,dt$.

## Why it matters

This is the abstract core of Lemma 3.8 of the paper, used to pass to the limit in the regularized problems when the approximations are in $W^{1,1}_0$ but the limit is only $BV$, so that a boundary term appears. The form with a BV hypothesis, where the traces are produced, is [[Rectangle-BV-Pairing-Limit]].

## Proof idea

As in the paper's Appendix A. For $\zeta \in C^1$, $\int \zeta g_k = -\int f_k \partial_t\zeta \to -\int f\,\partial_t\zeta$, which by the Gauss–Green formula is $\Lambda(\zeta) = \int \zeta\,d\mu_t - \int_c^d(f_b\zeta(b, \cdot) - f_a\zeta(a, \cdot))$. $\Lambda$ is a bounded functional on $C(K)$. Approximate $\varphi$ uniformly on $K$ by $C^1$ functions within $\varepsilon$, and use $\int|g_k| \le M$ to control $\int(\varphi_k - \zeta)g_k$.

## Fidelity

1. This is a project lemma: no source prints it. It isolates, on a rectangle and one coordinate at a time, the approximation argument of Almadeh, Bakaryan, Gomes and Üçer (2026), Lemma 3.8 (`lem:limit_bv`), `main.tex` lines 943–957, proof in Appendix A, lines 1502–1538. The paper's lemma, restricted to a rectangle, with a BV hypothesis and both coordinates, is [[Rectangle-BV-Pairing-Limit]], whose proof uses this note's two theorems.
2. Differences from the paper:
   - The paper's domain is a bounded Lipschitz open set $U \subset \mathbb{R}^n$; here a planar rectangle, written out coordinate by coordinate. The term $\int_{\partial U} \varphi\,\nu_i\,\mathrm{tr} f\,d\mathcal{H}^{n-1}$ becomes the integrals over the two sides normal to coordinate $i$, with $\nu = \pm e_i$ there.
   - The paper assumes $f \in BV(U)$ and quotes the trace theorem and the Gauss–Green formula. This version takes the Gauss–Green formula, with the derivative measure and the traces, as hypotheses, and needs no BV hypothesis: it is a statement about any $f$ for which such a formula holds.
   - "$f_k \rightharpoonup^* f$ in $BV(U)$ with $f_k \in W^{1,1}_0(U)$" is replaced, for coordinate $i$ alone, by: $f_k \to f$ in $L^1(\Omega)$, weak $i$-th derivatives $g_k$ with $\int |g_k| \le M$, and the integration by parts formula in coordinate $i$ against all $C^1(\mathbb{R}^2)$ test functions, without boundary term, which says that $f_k$ has zero trace on the two sides normal to $e_i$. These hypotheses are weaker than the paper's: they control neither the other derivative nor the other two sides, and $f_k$, $f$ need not be in $BV(\Omega)$ (for example $f_k = f = t(1 - t)h(x)$ on $(0, 1)^2$, with $h$ bounded and of infinite variation, satisfies the $t$-hypotheses). Weak-star convergence in $BV$ with $f_k \in W^{1,1}_0$ implies the hypotheses for both coordinates, by the uniform bound on the total variations; the third hypothesis is what $W^{1,1}_0$ is used for in the proof.
   - Uniform convergence in $C(\overline U)$ is uniform convergence on $K$ of functions continuous on $K$.
3. Vacuity check: the hypotheses hold for $f = f_k = g_k = 0$, $\mu_t = 0$, $f_a = f_b = 0$, and then the conclusion is $0 \to 0$; a nontrivial instance is $f(t, x) = t$ on $(0, 1)^2$ with $\mu_t$ Lebesgue measure on $\Omega$, $f_a = 0$, $f_b = 1$, and $f_k$ zero-trace cut-offs of $f$. Integrability of every integral in the conclusion is proved, not assumed, and the measure integrals are honest because $\mu_t^\pm$ are finite and concentrated on the bounded $\Omega$, where the continuous test functions are bounded.
4. Misprints: none found in Lemma 3.8 or Appendix A.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.RectangleLimit`

**Lean:** `AnalysisBase.BoundedVariation.tendsto_integral_mul_deriv_t_of_zero_trace`, in `AnalysisBase.BoundedVariation.RectangleLimit`

```lean
AnalysisBase.BoundedVariation.tendsto_integral_mul_deriv_t_of_zero_trace {a b c d : ℝ} (hab : a < b)
  (hcd : c < d) {f : ℝ × ℝ → ℝ}
  (hf : MeasureTheory.IntegrableOn f (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume)
  {μ_t : MeasureTheory.SignedMeasure (ℝ × ℝ)}
  (hμ_t_disj :
    ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → μ_t A = 0)
  {f_a f_b : ℝ → ℝ} (hfa : MeasureTheory.IntegrableOn f_a (Set.Ioo c d) MeasureTheory.volume)
  (hfb : MeasureTheory.IntegrableOn f_b (Set.Ioo c d) MeasureTheory.volume)
  (hgreen :
    ∀ (ζ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f z * (fderiv ℝ ζ z) (1, 0) =
          -(∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.posPart -
                ∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.negPart) +
            ∫ (x : ℝ) in c..d, f_b x * ζ (b, x) - f_a x * ζ (a, x))
  {f_k g_k : ℕ → ℝ × ℝ → ℝ}
  (hf_k :
    ∀ (k : ℕ), MeasureTheory.IntegrableOn (f_k k) (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume)
  (hg_k :
    ∀ (k : ℕ), MeasureTheory.IntegrableOn (g_k k) (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume)
  (hzero_k :
    ∀ (k : ℕ) (ζ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, ζ z * g_k k z =
          -∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f_k k z * (fderiv ℝ ζ z) (1, 0))
  (hf_tendsto :
    Filter.Tendsto (fun k => ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, |f_k k z - f z|)
      Filter.atTop (nhds 0))
  {M : ℝ} (hM : ∀ (k : ℕ), ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, |g_k k z| ≤ M)
  {φ_k : ℕ → ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
  (hφ_k_cont : ∀ (k : ℕ), ContinuousOn (φ_k k) (Set.Icc a b ×ˢ Set.Icc c d))
  (hφ_cont : ContinuousOn φ (Set.Icc a b ×ˢ Set.Icc c d))
  (hφ_unif :
    ∀ ε > 0, ∀ᶠ (k : ℕ) in Filter.atTop, ∀ z ∈ Set.Icc a b ×ˢ Set.Icc c d, |φ_k k z - φ z| ≤ ε) :
  (∀ (k : ℕ),
      MeasureTheory.IntegrableOn (fun z => φ_k k z * g_k k z) (Set.Ioo a b ×ˢ Set.Ioo c d)
        MeasureTheory.volume) ∧
    MeasureTheory.Integrable φ μ_t.toJordanDecomposition.posPart ∧
      MeasureTheory.Integrable φ μ_t.toJordanDecomposition.negPart ∧
        IntervalIntegrable (fun x => f_b x * φ (b, x) - f_a x * φ (a, x)) MeasureTheory.volume c d ∧
          Filter.Tendsto (fun k => ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, φ_k k z * g_k k z)
            Filter.atTop
            (nhds
              (∫ (z : ℝ × ℝ), φ z ∂μ_t.toJordanDecomposition.posPart -
                  ∫ (z : ℝ × ℝ), φ z ∂μ_t.toJordanDecomposition.negPart -
                ∫ (x : ℝ) in c..d, f_b x * φ (b, x) - f_a x * φ (a, x)))
```

**Proof record:** [[Rectangle-BV-Pairing-Limit-Given-Traces.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

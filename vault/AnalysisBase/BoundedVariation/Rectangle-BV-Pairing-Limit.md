---
type: "theorem"
title: "Lemma 3.8: limits of pairings with derivatives of zero-trace approximations of a BV function on a rectangle"
summary: "For f in BV of an open rectangle with interior derivative measures μ_t, μ_x, there are integrable traces on the four sides such that, for every L¹-convergent zero-trace approximation with L¹-bounded derivatives and every uniformly convergent sequence of continuous weights, the pairings converge to the derivative pairings minus the boundary terms."
tags: ["analysis", "bounded-variation", "traces", "rectangle"]
aliases: ["Lemma 3.8 (Almadeh-Bakaryan-Gomes-Ucer)"]
lean: ["AnalysisBase.BoundedVariation.exists_traces_and_tendsto_integral_mul_deriv_of_memBV"]
challenge: "Challenges.AnalysisBase.BoundedVariation.RectangleLimit"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $\Omega = (a, b) \times (c, d)$ and $K = [a, b] \times [c, d]$. Let $f$ be of [[Bounded-Variation]] on $\Omega$, and let $\mu_t, \mu_x$ be finite signed Borel measures on $\mathbb{R}^2$ that vanish on every measurable set disjoint from $\Omega$ and represent the distributional derivatives of $f$:
$$\int_\Omega f\,\partial_t\zeta = -\int \zeta\,d\mu_t, \qquad \int_\Omega f\,\partial_x\zeta = -\int \zeta\,d\mu_x$$
for every $C^1$ function $\zeta$ with compact support in $\Omega$. Then there are $f_a, f_b$ integrable on $(c, d)$ and $f_c, f_d$ integrable on $(a, b)$ such that the following holds. Whenever

* $f_k, g_k, h_k$ are integrable on $\Omega$, with $\int_\Omega \zeta g_k = -\int_\Omega f_k\,\partial_t\zeta$ and $\int_\Omega \zeta h_k = -\int_\Omega f_k\,\partial_x\zeta$ for every $\zeta \in C^1(\mathbb{R}^2)$ (zero-trace weak derivatives);
* $\int_\Omega |f_k - f| \to 0$, and $\int_\Omega |g_k| \le M$, $\int_\Omega |h_k| \le M$ for all $k$;
* $\varphi_k, \varphi$ are continuous on $K$ and $\varphi_k \to \varphi$ uniformly on $K$;

then
$$\int_\Omega \varphi_k g_k \to \int \varphi\,d\mu_t - \int_c^d \bigl(f_b(x)\varphi(b, x) - f_a(x)\varphi(a, x)\bigr)\,dx,$$
$$\int_\Omega \varphi_k h_k \to \int \varphi\,d\mu_x - \int_a^b \bigl(f_d(t)\varphi(t, d) - f_c(t)\varphi(t, c)\bigr)\,dt.$$

## Why it matters

Lemma 3.8 of the paper is the tool for passing to the limit in the weak formulation when regularized solutions in $W^{1,q}_0$ converge only in $BV$: the limit acquires a boundary term carried by the trace of the limit. The traces $f_a, \ldots, f_d$ are the BV traces on the four sides.

## Proof idea

The rectangle trace theorem gives integrable traces on the four sides and the Gauss–Green formula for all $C^1(\mathbb{R}^2)$ test functions, with $\mu_t$, $\mu_x$ as interior derivatives. Then apply [[Rectangle-BV-Pairing-Limit-Given-Traces]] in each coordinate.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Lemma 3.8 (`lem:limit_bv`), `main.tex` lines 943–957, proof in Appendix A, lines 1502–1538.
2. Differences from the paper:
   - The paper's domain is a bounded Lipschitz open set $U \subset \mathbb{R}^n$; here a planar rectangle. With $\nu = \pm e_i$ on the sides normal to $e_i$, the paper's $-\int_{\partial U}\varphi\,\nu_i\,\mathrm{tr} f\,d\mathcal{H}^{1}$ is the displayed boundary term.
   - BV is stated for $f \circ \iota$ on the preimage of $\Omega$ in Euclidean space $\mathbb{R}^2$ (the library's [[Bounded-Variation]] lives on `EuclideanSpace ℝ (Fin 2)`), while the rest of the statement uses the product $\mathbb{R} \times \mathbb{R}$.
   - The derivative measures $\mu_t, \mu_x$ are given as hypotheses (with the defining integration by parts formula against compactly supported $C^1$ test functions), not constructed; [[BV-Rectangle-Derivatives]] constructs them.
   - The traces are produced by the statement but not otherwise identified; they are the traces of [[BV-Rectangle-Traces-Gauss-Green]].
   - "$f_k \rightharpoonup^* f$ in $BV(U)$ with $f_k \in W^{1,1}_0(U)$" is replaced by $L^1$ convergence, an $L^1$ bound $M$ on the weak derivatives, and zero trace as integration by parts against all $C^1(\mathbb{R}^2)$ test functions with no boundary term.
3. Vacuity check: the BV hypothesis and the derivative representation hold for $f(t, x) = t$ on $(0, 1)^2$ with $\mu_t$ Lebesgue measure on $\Omega$ and $\mu_x = 0$, and the conclusion is then not trivial (the trace $f_b = 1$ produces a boundary term). The measure integrals are honest: $\mu^\pm$ are finite and concentrated on the bounded $\Omega$, where continuous functions are bounded.
4. Misprints: none found in Lemma 3.8 or Appendix A.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.RectangleLimit`

**Lean:** `AnalysisBase.BoundedVariation.exists_traces_and_tendsto_integral_mul_deriv_of_memBV`, in `AnalysisBase.BoundedVariation.RectangleLimit`

```lean
AnalysisBase.BoundedVariation.exists_traces_and_tendsto_integral_mul_deriv_of_memBV {a b c d : ℝ}
  (hab : a < b) (hcd : c < d) {f : ℝ × ℝ → ℝ}
  (hf :
    AnalysisBase.BoundedVariation.MemBV
      ((fun x => (x.ofLp 0, x.ofLp 1)) ⁻¹' Set.Ioo a b ×ˢ Set.Ioo c d) fun x =>
      f (x.ofLp 0, x.ofLp 1))
  {μ_t μ_x : MeasureTheory.SignedMeasure (ℝ × ℝ)}
  (hμ_t_disj :
    ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → μ_t A = 0)
  (hμ_x_disj :
    ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → μ_x A = 0)
  (hμ_ibp :
    ∀ (ζ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        HasCompactSupport ζ →
          tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
            ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f z * (fderiv ℝ ζ z) (1, 0) =
                -(∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.posPart -
                    ∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
              ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f z * (fderiv ℝ ζ z) (0, 1) =
                -(∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.posPart -
                    ∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.negPart)) :
  ∃ f_a f_b f_c f_d,
    MeasureTheory.IntegrableOn f_a (Set.Ioo c d) MeasureTheory.volume ∧
      MeasureTheory.IntegrableOn f_b (Set.Ioo c d) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn f_c (Set.Ioo a b) MeasureTheory.volume ∧
          MeasureTheory.IntegrableOn f_d (Set.Ioo a b) MeasureTheory.volume ∧
            ∀ (f_k g_k h_k : ℕ → ℝ × ℝ → ℝ) (M : ℝ) (φ_k : ℕ → ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℝ),
              (∀ (k : ℕ),
                  MeasureTheory.IntegrableOn (f_k k) (Set.Ioo a b ×ˢ Set.Ioo c d)
                    MeasureTheory.volume) →
                (∀ (k : ℕ),
                    MeasureTheory.IntegrableOn (g_k k) (Set.Ioo a b ×ˢ Set.Ioo c d)
                      MeasureTheory.volume) →
                  (∀ (k : ℕ),
                      MeasureTheory.IntegrableOn (h_k k) (Set.Ioo a b ×ˢ Set.Ioo c d)
                        MeasureTheory.volume) →
                    (∀ (k : ℕ) (ζ : ℝ × ℝ → ℝ),
                        ContDiff ℝ 1 ζ →
                          ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, ζ z * g_k k z =
                            -∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d,
                                f_k k z * (fderiv ℝ ζ z) (1, 0)) →
                      (∀ (k : ℕ) (ζ : ℝ × ℝ → ℝ),
                          ContDiff ℝ 1 ζ →
                            ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, ζ z * h_k k z =
                              -∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d,
                                  f_k k z * (fderiv ℝ ζ z) (0, 1)) →
                        Filter.Tendsto
                            (fun k => ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, |f_k k z - f z|)
                            Filter.atTop (nhds 0) →
                          (∀ (k : ℕ), ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, |g_k k z| ≤ M) →
                            (∀ (k : ℕ),
                                ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, |h_k k z| ≤ M) →
                              (∀ (k : ℕ), ContinuousOn (φ_k k) (Set.Icc a b ×ˢ Set.Icc c d)) →
                                ContinuousOn φ (Set.Icc a b ×ˢ Set.Icc c d) →
                                  (∀ ε > 0,
                                      ∀ᶠ (k : ℕ) in Filter.atTop,
                                        ∀ z ∈ Set.Icc a b ×ˢ Set.Icc c d, |φ_k k z - φ z| ≤ ε) →
                                    Filter.Tendsto
                                        (fun k =>
                                          ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d,
                                            φ_k k z * g_k k z)
                                        Filter.atTop
                                        (nhds
                                          (∫ (z : ℝ × ℝ), φ z ∂μ_t.toJordanDecomposition.posPart -
                                              ∫ (z : ℝ × ℝ),
                                                φ z ∂μ_t.toJordanDecomposition.negPart -
                                            ∫ (x : ℝ) in c..d,
                                              f_b x * φ (b, x) - f_a x * φ (a, x))) ∧
                                      Filter.Tendsto
                                        (fun k =>
                                          ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d,
                                            φ_k k z * h_k k z)
                                        Filter.atTop
                                        (nhds
                                          (∫ (z : ℝ × ℝ), φ z ∂μ_x.toJordanDecomposition.posPart -
                                              ∫ (z : ℝ × ℝ),
                                                φ z ∂μ_x.toJordanDecomposition.negPart -
                                            ∫ (t : ℝ) in a..b, f_d t * φ (t, d) - f_c t * φ (t, c)))
```

**Proof record:** [[Rectangle-BV-Pairing-Limit.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->

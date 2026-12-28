---
type: "theorem"
title: "The Dunford\u2013Pettis theorem"
summary: "A bounded, uniformly integrable and tight sequence in L1 has a weakly convergent subsequence."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.exists_subseq_weakL1_tendsto"]
challenge: "Challenges.AnalysisBase.Lp.DunfordPettis"
task: "DUNFORD-PETTIS"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega, \mu)$ be a $\sigma$-finite measure space and $(f_n)$ a sequence in $L^1(\mu)$ that is bounded, uniformly integrable (for every $\varepsilon > 0$ there is $\delta > 0$ with $\int_A |f_n| \le \varepsilon$ for all $n$ whenever $\mu(A) \le \delta$), and tight (for every $\varepsilon > 0$ there is a measurable $\omega$ with $\mu(\omega) < \infty$ and $\int_{\Omega \setminus \omega} |f_n| \le \varepsilon$ for all $n$). Then a subsequence converges weakly in $L^1$: there are $g \in L^1(\mu)$ and $n_k \to \infty$ with $\int f_{n_k} h \to \int g h$ for every $h \in L^\infty(\mu)$.

## Why it matters

MFG densities are only bounded in $L^1$, a non-reflexive space, so compactness must come from uniform integrability. The stationary and time-dependent papers get it from bounds on $\int m^\beta$ or $\int m \log m$, and these results turn such bounds into weakly convergent subsequences, and weak plus pointwise convergence into strong convergence.

## Fidelity

Brezis (2011), Theorem 4.30, printed p. 115, is the compactness form on a $\sigma$-finite measure space, the standing setting of his Chapter 4: a bounded set in $L^1$ has weakly compact closure iff it's equi-integrable, meaning conditions (a) and (b) here. The sequential form is Problem 23, question C3, printed p. 468, whose definition of equi-integrable, on p. 466, includes boundedness. Uniform integrability is Mathlib's `UnifIntegrable f 1 μ`, which uses sets of measure at most $\delta$, not necessarily measurable, and the restricted $L^1$ norm; that's equivalent to Brezis's condition with $|A| < \delta$ and $A$ measurable, since the restricted norm only sees a measurable hull. Brezis's strict $< \varepsilon$ is replaced by $\le \varepsilon$, which is equivalent. Weak convergence in $L^1$ is tested against representatives $h$ with `MemLp h ∞ μ`, which is the topology $\sigma(L^1, L^\infty)$ because $L^\infty$ is the dual of $L^1$ on a $\sigma$-finite space, Brezis, Theorem 4.14. Functions are representatives rather than classes, and the integrals of $f_n h$ and $g h$ aren't junk values because $f_n, g \in L^1$ and $h \in L^\infty$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Problem 23, part C, question 3, p. 468] exact: the book states that an equi-integrable sequence in $L^1$ on a sigma-finite space has a subsequence converging weakly in $\sigma(L^1, L^\infty)$, where equi-integrable (p. 466) means bounded, uniformly integrable and tight; ours has uniform integrability as Mathlib's `UnifIntegrable` and non-strict $\le \varepsilon$. Anchor: "equi-integrable sequence in".
- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.30, p. 115] variant: the book characterizes relatively weakly compact bounded sets of $L^1$ as the equi-integrable ones and ours is the sequential form of one direction, whose extraction of a subsequence uses Eberlein-Smulian. Anchor: "Dunford–Pettis".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.DunfordPettis`

**Lean:** `AnalysisBase.Lp.exists_subseq_weakL1_tendsto`, in `AnalysisBase.Lp.DunfordPettis`

```lean
AnalysisBase.Lp.exists_subseq_weakL1_tendsto.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ] {f : ℕ → α → ℝ}
  (hf : ∀ (n : ℕ), MeasureTheory.Integrable (f n) μ)
  (hbdd : ∃ C, ∀ (n : ℕ), ∫ (x : α), |f n x| ∂μ ≤ C) (hui : MeasureTheory.UnifIntegrable f 1 μ)
  (htight :
    ∀ (ε : ℝ),
      0 < ε → ∃ s, MeasurableSet s ∧ μ s < ⊤ ∧ ∀ (n : ℕ), ∫ (x : α) in sᶜ, |f n x| ∂μ ≤ ε) :
  ∃ φ g,
    StrictMono φ ∧
      MeasureTheory.Integrable g μ ∧
        ∀ (h : α → ℝ),
          MeasureTheory.MemLp h ⊤ μ →
            Filter.Tendsto (fun k => ∫ (x : α), f (φ k) x * h x ∂μ) Filter.atTop
              (nhds (∫ (x : α), g x * h x ∂μ))
```

**Proof record:** [[Dunford-Pettis.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

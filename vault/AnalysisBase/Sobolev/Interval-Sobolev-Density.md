---
type: "theorem"
title: "Density of Smooth Functions in W^{1,p}(a, b)"
summary: "For 1 ≤ p < ∞, every function in W^{1,p}(a, b) is the W^{1,p}(a, b)-limit of restrictions of compactly supported C^∞ functions on ℝ."
tags: ["sobolev-spaces", "density", "mollification", "one-dimensional"]
aliases: ["Interval-Sobolev-Density", "Brezis Theorem 8.7"]
lean: ["AnalysisBase.Sobolev.interval_sobolev_density"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalExtension"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $(a, b) \subset \mathbb{R}$ be a bounded open interval with $a < b$, let $p \in [1, \infty)$ ($1 \le p$ and $p \ne \infty$), and let $u, g \in L^p(a, b)$ satisfy

$$\int_a^b u(x) \varphi'(x)\,dx = -\int_a^b g(x) \varphi(x)\,dx$$

for every $\varphi \in C_c^1(\mathbb{R})$ with $\operatorname{supp}\varphi \subseteq (a, b)$. Then there exists a sequence $(\varphi_n)_{n \in \mathbb{N}}$ of functions $\varphi_n \in C_c^\infty(\mathbb{R})$ such that

$$\|\varphi_n - u\|_{L^p(a, b)} \to 0 \qquad \text{and} \qquad \|\varphi_n' - g\|_{L^p(a, b)} \to 0 \qquad \text{as } n \to \infty.$$

## Why it matters

Density of smooth functions up to the boundary of $(a, b)$ allows identities and inequalities in $W^{1,p}(a, b)$—such as integration by parts, chain rules, and Sobolev embeddings—to be proved first for smooth functions and then passed to the limit.

## Proof idea

Extend $(u, g)$ to a compactly supported pair $(U, G) \in W^{1,p}(\mathbb{R})$ using the reflection-and-cutoff extension (`interval_sobolev_extension_reflection`). Convolving $U$ with a sequence of shrinking normalized smooth bumps $\rho_n$ produces compactly supported $C^\infty$ functions $\varphi_n = \rho_n \star U$ whose classical derivative equals $\rho_n \star G$. By Young's convolution inequality and density of continuous compactly supported functions in $L^p(\mathbb{R})$ for $p < \infty$, both $\rho_n \star U \to U$ and $\rho_n \star G \to G$ in $L^p(\mathbb{R})$, and restricting to $(a, b)$ gives convergence to $(u, g)$ in $W^{1,p}(a, b)$.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Section 8.2, Theorem 8.7, printed p. 211.
- **Differences:** Brezis states Theorem 8.7 for $C_c^\infty(\mathbb{R})$ on any open interval $I$; the Lean theorem restricts to a bounded interval $(a, b)$. Its conclusion is `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n)` with `HasCompactSupport (φ n)`, which is $C_c^\infty(\mathbb{R})$ as in Brezis: the order is `⊤` in `ℕ∞`, smoothness of every finite order, not `⊤` in `WithTop ℕ∞`, which would be analyticity. An earlier version concluded only `ContDiff ℝ 1`, and was strengthened on 29 November 2026 (`docs/SPEC_CHANGES.md`). The weak-derivative hypothesis tests against $C_c^1$ functions supported in $(a, b)$, which is Brezis's definition of $W^{1,p}(I)$ (Section 8.2). Convergence is stated using `eLpNorm` in `ℝ≥0∞`.
- **Vacuity check:** The hypotheses `a < b`, `1 ≤ p`, `p ≠ ⊤`, and `MemLp` are standard and non-vacuous; `p ≠ ⊤` is essential since $C_c^\infty(\mathbb{R})$ is not dense in $W^{1,\infty}(a, b)$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalExtension`

**Lean:** `AnalysisBase.Sobolev.interval_sobolev_density`, in `AnalysisBase.Sobolev.IntervalExtension`

```lean
AnalysisBase.Sobolev.interval_sobolev_density {a b : ℝ} (hab : a < b) {p : ENNReal} (hp : 1 ≤ p)
  (hp_top : p ≠ ⊤) {u g : ℝ → ℝ}
  (hu : MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hg : MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hweak :
    ∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
            ∫ (x : ℝ) in a..b, u x * deriv φ x = -∫ (x : ℝ) in a..b, g x * φ x) :
  ∃ φ,
    (∀ (n : ℕ), ContDiff ℝ (↑⊤) (φ n)) ∧
      (∀ (n : ℕ), HasCompactSupport (φ n)) ∧
        Filter.Tendsto
            (fun n =>
              MeasureTheory.eLpNorm (fun x => φ n x - u x) p
                (MeasureTheory.volume.restrict (Set.Ioo a b)))
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto
            (fun n =>
              MeasureTheory.eLpNorm (fun x => deriv (φ n) x - g x) p
                (MeasureTheory.volume.restrict (Set.Ioo a b)))
            Filter.atTop (nhds 0)
```

**Proof record:** [[Interval-Sobolev-Density.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

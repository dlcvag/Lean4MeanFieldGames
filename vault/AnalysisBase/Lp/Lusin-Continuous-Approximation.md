---
type: "theorem"
title: "Continuous Approximation via Lusin's Theorem"
summary: "Every measurable map f : ℝⁿ → ℝᵐ on a finite-measure measurable set A agrees with a globally continuous map g : ℝⁿ → ℝᵐ outside a subset of A of arbitrarily small measure."
tags: ["measure-theory", "lusin-theorem", "continuous-approximation"]
aliases: ["Lusin-Continuous-Approximation", "Evans-Gariepy Theorem 1.15"]
lean: ["AnalysisBase.Lp.lusin_continuous_approximation"]
challenge: "Challenges.AnalysisBase.Lp.Lusin"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n, m \in \mathbb{N}$, let $\mu$ be a locally finite Borel measure on $\mathbb{R}^n$, let $f : \mathbb{R}^n \to \mathbb{R}^m$ be measurable, and let $A \subseteq \mathbb{R}^n$ be a measurable set with $\mu(A) < \infty$. Then for every $\varepsilon \in (0, \infty]$, there exists a continuous function $g : \mathbb{R}^n \to \mathbb{R}^m$ such that

$$\mu\bigl(\{x \in A \mid g(x) \ne f(x)\}\bigr) < \varepsilon.$$

## Why it matters

Global continuous approximation in measure upgrades Lusin's theorem from continuity on a compact subset to a globally continuous function on $\mathbb{R}^n$, which is used in density theorems for $L^p$ and measure-theoretic weak convergence.

## Proof idea

Apply Lusin's theorem (`lusin_theorem`) to obtain a compact set $K \subseteq A$ with $\mu(A \setminus K) < \varepsilon$ on which $f$ is continuous. Since $K$ is closed in $\mathbb{R}^n$ and $\mathbb{R}^m$ satisfies the Tietze extension property, extend $f\vert_K$ to a continuous function $g : \mathbb{R}^n \to \mathbb{R}^m$. Then $\{x \in A \mid g(x) \ne f(x)\} \subseteq A \setminus K$, so its measure is strictly less than $\varepsilon$.

## Fidelity

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (CRC Press, 2015), Chapter 1, Section 1.2, Theorem 1.15, printed p. 22.
- **Differences:** Not an exact match: a restricted case of Theorem 1.15. The book has a Borel regular measure $\mu$ on $\mathbb{R}^n$ and a $\mu$-measurable function $f$ and set $A$, with $\mu(A)<\infty$ and $\varepsilon>0$; the Lean statement, on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`, assumes `[IsLocallyFiniteMeasure μ]` (a hypothesis the book does not make) and Borel measurability of `f` and of `A` (`Measurable f`, `MeasurableSet A`), which is stronger than $\mu$-measurability. The tolerance is `ε : ℝ≥0∞` with `0 < ε`, which also allows `ε = ∞`.
- **Vacuity check:** All hypotheses are standard and non-vacuous; monotonicity of outer measure applies to `{x ∈ A | g x ≠ f x} ⊆ A \ K` without requiring extra measurability.

## References

- [@evansgariepy2015, Theorem 1.15, p. 22] restricted: the book's measure is Borel regular, and $f$ and $A$ are $\mu$-measurable. Here $\mu$ is a locally finite Borel measure, a hypothesis the book doesn't make, and $f$ and $A$ are Borel measurable, which is stronger than $\mu$-measurable. The tolerance may also be $\varepsilon = \infty$, where the conclusion is trivial. Anchor: "Approximation by continuous functions".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Lusin`

**Lean:** `AnalysisBase.Lp.lusin_continuous_approximation`, in `AnalysisBase.Lp.Lusin`

```lean
AnalysisBase.Lp.lusin_continuous_approximation {n m : ℕ}
  {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} [MeasureTheory.IsLocallyFiniteMeasure μ]
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
  {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤) {ε : ENNReal}
  (hε : 0 < ε) : ∃ g, Continuous g ∧ μ {x | x ∈ A ∧ g x ≠ f x} < ε
```

**Written proof:** [[Lusin-Continuous-Approximation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

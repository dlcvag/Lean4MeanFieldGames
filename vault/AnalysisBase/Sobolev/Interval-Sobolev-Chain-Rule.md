---
type: "theorem"
title: "Chain rule in $W^{1,p}(a, b)$"
summary: "On a bounded interval $(a, b)$, composing a $W^{1,p}(a, b)$ function with $G \\in C^1(\\mathbb{R})$ yields a $W^{1,p}(a, b)$ function with weak derivative $(G' \\circ u) u'$."
tags: ["analysis", "sobolev-spaces", "weak-derivative", "one-dimensional"]
aliases: []
lean: ["AnalysisBase.Sobolev.interval_sobolev_chain_rule"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalCalculus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $a, b \in \mathbb{R}$ with $a < b$, and let $1 \le p \le \infty$. Suppose $u, g \in L^p(a, b)$ satisfy
$$
\int_a^b u(x) \varphi'(x)\,dx = -\int_a^b g(x) \varphi(x)\,dx
$$
for every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(a, b)$, and let $G \in C^1(\mathbb{R})$. Then $G \circ u \in L^p(a, b)$, $(G' \circ u) g \in L^p(a, b)$, and for every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(a, b)$,
$$
\int_a^b G(u(x)) \varphi'(x)\,dx = -\int_a^b G'(u(x)) g(x) \varphi(x)\,dx.
$$

## Why it matters

Composing Sobolev functions with $C^1$ nonlinearities is used in truncation arguments, entropy and energy estimates, and nonlinear elliptic and parabolic equations in one dimension.

## Proof idea

Take the absolutely continuous representative $U$ of $u$ on $[a, b]$. Since $U([a, b])$ is compact and $G \in C^1(\mathbb{R})$, both $G \circ U$ and $G' \circ U$ are continuous and bounded on $[a, b]$, giving $G \circ u \in L^p(a, b)$ and $(G' \circ u) g \in L^p(a, b)$. Moreover $G \circ U$ is absolutely continuous on $[a, b]$ with almost-everywhere derivative $(G' \circ U) g$, and integrating by parts against $\varphi \in C_c^1(a, b)$ gives the weak-derivative identity.

## Fidelity

This is Brezis (2011), Corollary 8.11, printed p. 215. Differences from the source:
- Brezis states the theorem on a general open interval $I \subseteq \mathbb{R}$ and therefore assumes $G(0) = 0$ so that $G \circ u \in L^p(I)$ when $I$ is unbounded. As noted in Brezis footnote 9 (p. 215), $G(0) = 0$ is unnecessary when $I$ is bounded; the Lean theorem is stated on a bounded interval $(a, b)$ and omits $G(0) = 0$.
- Weak derivatives are stated directly via `MemLp` and test functions in $C_c^1(a, b)$.

Vacuity check: since $G$ is $C^1(\mathbb{R})$ (`ContDiff ℝ 1 G`), `deriv G` is the genuine derivative of $G$ everywhere; since $1 \le p \le \infty$ and $(a, b)$ is bounded, all functions integrated against $\varphi$ and $\varphi'$ are integrable, and smooth functions $u$ on $(a, b)$ satisfy all hypotheses.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalCalculus`

**Lean:** `AnalysisBase.Sobolev.interval_sobolev_chain_rule`, in `AnalysisBase.Sobolev.IntervalCalculus`

```lean
AnalysisBase.Sobolev.interval_sobolev_chain_rule {a b : ℝ} (hab : a < b) {p : ENNReal} (hp : 1 ≤ p)
  {u g G : ℝ → ℝ} (hu : MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hg : MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hu_weak :
    ∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
            ∫ (x : ℝ) in a..b, u x * deriv φ x = -∫ (x : ℝ) in a..b, g x * φ x)
  (hG : ContDiff ℝ 1 G) :
  MeasureTheory.MemLp (fun x => G (u x)) p (MeasureTheory.volume.restrict (Set.Ioo a b)) ∧
    MeasureTheory.MemLp (fun x => deriv G (u x) * g x) p
        (MeasureTheory.volume.restrict (Set.Ioo a b)) ∧
      ∀ (φ : ℝ → ℝ),
        ContDiff ℝ 1 φ →
          HasCompactSupport φ →
            tsupport φ ⊆ Set.Ioo a b →
              ∫ (x : ℝ) in a..b, G (u x) * deriv φ x = -∫ (x : ℝ) in a..b, deriv G (u x) * g x * φ x
```

**Proof record:** [[Interval-Sobolev-Chain-Rule.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "theorem"
title: "Extension of Lipschitz mappings into Euclidean space"
summary: "A K-Lipschitz map from a subset of a pseudometric space into m-dimensional Euclidean space extends to a sqrt(m) K-Lipschitz map on the whole space."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.exists_lipschitzWith_extension"]
challenge: "Challenges.AnalysisBase.Lp.LipschitzExtension"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $(\alpha, d)$ be a pseudometric space, let $m \in \mathbb{N}$, let $\mathbb{R}^m$ be equipped with the Euclidean norm, let $A \subseteq \alpha$, let $K \ge 0$ be a nonnegative real constant, and let $f : \alpha \to \mathbb{R}^m$ be $K$-Lipschitz on $A$, meaning $\|f(x) - f(y)\| \le K \, d(x, y)$ for all $x, y \in A$. There exists a map $g : \alpha \to \mathbb{R}^m$ such that $g(x) = f(x)$ for all $x \in A$ and $g$ is $(\sqrt{m} \, K)$-Lipschitz on $\alpha$:
$$\|g(x) - g(y)\| \le \sqrt{m} \, K \, d(x, y) \quad \text{for all } x, y \in \alpha.$$

## Why it matters

Extending Lipschitz maps defined only on subsets of $\mathbb{R}^n$ to global Lipschitz maps is a basic tool in geometric measure theory, Rademacher differentiation arguments, and Lusin-type $C^1$ approximations of Sobolev and BV functions.

## Proof idea

Each coordinate $x \mapsto f_i(x)$ ($1 \le i \le m$) is $K$-Lipschitz on $A$, so McShane's scalar extension theorem (`LipschitzOnWith.extend_real`) extends it to a $K$-Lipschitz function $g_i : \alpha \to \mathbb{R}$ agreeing with $f_i$ on $A$. Assembling $g = (g_1, \dots, g_m)$ in $\mathbb{R}^m$ gives $\|g(x) - g(y)\|^2 = \sum_{i=1}^m |g_i(x) - g_i(y)|^2 \le m K^2 d(x, y)^2$.

## Fidelity

Evans and Gariepy (2015), Section 3.1.1, Theorem 3.1, printed p. 102, states that a Lipschitz map $f : A \to \mathbb{R}^m$ on $A \subseteq \mathbb{R}^n$ extends to $\bar{f} : \mathbb{R}^n \to \mathbb{R}^m$ with $\bar{f} = f$ on $A$ and $\operatorname{Lip}(\bar{f}) \le \sqrt{m} \operatorname{Lip}(f)$, where $\operatorname{Lip}(f)$ is the least Lipschitz constant. The Lean declaration generalizes the domain from $\mathbb{R}^n$ to an arbitrary `PseudoMetricSpace α` (with the $\mathbb{R}^n$ specialization also provided as the unnoted corollary `exists_lipschitzWith_extension_euclideanSpace`), takes $f : \alpha \to \mathbb{R}^m$ as a total map restricted to $A$ via `LipschitzOnWith K f A` and `Set.EqOn g f A`, and quantifies over any Lipschitz constant $K : \mathbb{R}_{\ge 0}$ rather than defining $\operatorname{Lip}(f)$ (including $A = \emptyset$ or $m = 0$, where $\sqrt{0} \, K = 0$).

## References

- [@evansgariepy2015, Theorem 3.1, p. 102] generalized: the domain is an arbitrary `PseudoMetricSpace` instead of a subset of $\mathbb{R}^n$, and the hypothesis is `LipschitzOnWith K f A` for any constant $K$ with the extension Lipschitz with constant $\sqrt{m} K$, instead of $\operatorname{Lip}(f)$ and $\operatorname{Lip}(\bar f) \le \sqrt{m}\operatorname{Lip}(f)$. Anchor: "Extension of Lipschitz mappings".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.LipschitzExtension`

**Lean:** `AnalysisBase.Lp.exists_lipschitzWith_extension`, in `AnalysisBase.Lp.LipschitzExtension`

```lean
AnalysisBase.Lp.exists_lipschitzWith_extension.{u_1} {α : Type u_1} [PseudoMetricSpace α] {m : ℕ}
  {f : α → EuclideanSpace ℝ (Fin m)} {A : Set α} {K : NNReal} (hf : LipschitzOnWith K f A) :
  ∃ g, LipschitzWith (NNReal.sqrt ↑m * K) g ∧ Set.EqOn g f A
```

**Proof record:** [[Lipschitz-Extension-Into-Euclidean-Space.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

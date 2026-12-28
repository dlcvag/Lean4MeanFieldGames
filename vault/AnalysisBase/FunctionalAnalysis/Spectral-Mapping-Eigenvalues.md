---
type: "theorem"
title: "Polynomial spectral mapping for eigenvalues over C"
summary: "For a continuous linear operator T on a complex normed space and a complex polynomial Q of degree at least one, the eigenvalues of Q(T) are the images under Q of the eigenvalues of T."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.eigenvalues_aeval_eq"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SpectrumBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a complex normed vector space, let $T : E \to E$ be a continuous $\mathbb{C}$-linear operator, and let $Q \in \mathbb{C}[X]$ be a polynomial with complex coefficients of degree at least $1$. Then
$$\{\mu \in \mathbb{C} : \text{there exists } x \in E \setminus \{0\} \text{ with } Q(T)x = \mu x\} = \{Q(t) : t \in \mathbb{C} \text{ and there exists } x \in E \setminus \{0\} \text{ with } T x = t x\}.$$

## Why it matters

Over $\mathbb{R}$, a polynomial in $T$ can acquire eigenvalues when quadratic factors vanish without $T$ itself having real eigenvalues; algebraic closure of $\mathbb{C}$ makes the point spectrum commute with non-constant polynomials.

## Proof idea

If $T x = t x$ with $x \neq 0$, induction on $Q$ gives $Q(T) x = Q(t) x$. Conversely, suppose $Q(T) x = \mu x$ with $x \neq 0$ and $\mu$ is not of the form $Q(t)$ for any eigenvalue $t$ of $T$. Since $\deg(Q - \mu) = \deg Q \ge 1$ and $\mathbb{C}$ is algebraically closed, $Q(X) - \mu = \alpha \prod_{k=1}^p (X - t_k)$ with $\alpha \neq 0$ and no $t_k$ an eigenvalue of $T$; each factor $T - t_k I$ is injective, so $(Q(T) - \mu I)x = 0$ forces $x = 0$, a contradiction.

## Fidelity

Brezis (2011), Proposition 11.32, equation (21), printed p. 367. Two differences from the printed statement are worth noting. First, the Lean declaration requires `0 < Q.natDegree` ($\deg Q \ge 1$): for a constant polynomial $Q = c$, equation (21) is false whenever $E \neq \{0\}$ and $T$ has no eigenvalue (for instance, the unilateral right shift on $\ell^2(\mathbb{N})$), since $Q(\operatorname{EV}(T)) = \emptyset$ whereas $\operatorname{EV}(c I) = \{c\}$; Brezis's own proof writes $Q(t) - \mu = \alpha (t - t_1)\cdots(t - t_p)$ with $\alpha \neq 0$, implicitly assuming $\deg Q \ge 1$. Second, completeness of $E$ is not needed for eigenvalues and is omitted. Polynomial evaluation on $T$ is Mathlib's `Polynomial.aeval T Q`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SpectrumBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.eigenvalues_aeval_eq`, in `AnalysisBase.FunctionalAnalysis.SpectrumBasics`

```lean
AnalysisBase.FunctionalAnalysis.eigenvalues_aeval_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (T : E →L[ℂ] E) (Q : Polynomial ℂ) (hQ : 0 < Q.natDegree) :
  {μ | ∃ x, x ≠ 0 ∧ ((Polynomial.aeval T) Q) x = μ • x} =
    (fun t => Polynomial.eval t Q) '' {t | ∃ x, x ≠ 0 ∧ T x = t • x}
```

**Proof record:** [[Spectral-Mapping-Eigenvalues.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

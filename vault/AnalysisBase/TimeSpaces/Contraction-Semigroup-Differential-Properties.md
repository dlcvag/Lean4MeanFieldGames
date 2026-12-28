---
type: "theorem"
title: "Differential properties of contraction semigroups"
summary: "A contraction semigroup leaves its generator's domain invariant, commutes with the generator, and yields differentiable orbits for initial data in the domain."
tags: ["semigroups", "functional-analysis", "time-spaces"]
aliases: ["contraction semigroup differential properties"]
lean: ["AnalysisBase.TimeSpaces.contractionSemigroup_differential_properties"]
challenge: "Challenges.AnalysisBase.TimeSpaces.SemigroupGenerator"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space, let $S : \mathbb{R} \to \mathcal{L}(X, X)$ be a [[Contraction-Semigroup|contraction semigroup]] on $X$, and let $A$ be its [[Semigroup-Generator|infinitesimal generator]]. For every $u \in D(A)$:

1. For all $t \ge 0$, $S(t) u \in D(A)$ and $A(S(t) u) = S(t)(A u)$.
2. For all $t > 0$, the orbit map $s \mapsto S(s) u$ is differentiable at $t$ with derivative
$$\frac{d}{ds}\Big|_{s=t} S(s) u = A(S(t) u).$$

## Why it matters

This theorem shows that for initial data $u \in D(A)$, the trajectory $t \mapsto S(t) u$ is a classical solution of the abstract Cauchy problem $\dot{u}(t) = A u(t)$ on $(0, \infty)$ with $u(0) = u$.

## Proof idea

For $t \ge 0$, commutativity $S(h) S(t) u = S(t) S(h) u$ and continuity of $S(t)$ pass the difference-quotient limit $h^{-1}(S(h) u - u) \to A u$ through $S(t)$, giving $S(t) u \in D(A)$ and $A(S(t) u) = S(t)(A u)$. For $t > 0$, the right-hand difference quotient factors through $S(t)$ directly, while the left-hand difference quotient is written as $S(s)\bigl((t - s)^{-1}(S(t - s) u - u)\bigr)$ and converges to $S(t)(A u)$ using $\|S(s)\| \le 1$ and strong continuity of $s \mapsto S(s)(A u)$.

## Fidelity

Matches Evans (`evansPartialDifferentialEquations2010`, Section 7.4, Theorem 1). Assertions (iii) and (iv) are combined into Mathlib's `HasDerivAt`, and completeness of $X$ is omitted since the proof does not use it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.SemigroupGenerator`

**Lean:** `AnalysisBase.TimeSpaces.contractionSemigroup_differential_properties`, in `AnalysisBase.TimeSpaces.ContractionSemigroup`

```lean
AnalysisBase.TimeSpaces.contractionSemigroup_differential_properties.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {S : ℝ → X →L[ℝ] X}
  (hS : AnalysisBase.TimeSpaces.IsContractionSemigroup S)
  (u : ↥(AnalysisBase.TimeSpaces.semigroupGenerator S).domain) :
  (∀ (t : ℝ),
      0 ≤ t →
        ∃ (ht : (S t) ↑u ∈ (AnalysisBase.TimeSpaces.semigroupGenerator S).domain),
          ↑(AnalysisBase.TimeSpaces.semigroupGenerator S) ⟨(S t) ↑u, ht⟩ =
            (S t) (↑(AnalysisBase.TimeSpaces.semigroupGenerator S) u)) ∧
    ∀ (t : ℝ),
      0 < t →
        ∃ (ht : (S t) ↑u ∈ (AnalysisBase.TimeSpaces.semigroupGenerator S).domain),
          HasDerivAt (fun s => (S s) ↑u)
            (↑(AnalysisBase.TimeSpaces.semigroupGenerator S) ⟨(S t) ↑u, ht⟩) t
```

**Proof record:** [[Contraction-Semigroup-Differential-Properties.proof]]

## Lean dependencies

- [[Contraction-Semigroup]]
- [[Semigroup-Generator]]
<!-- generated:end -->

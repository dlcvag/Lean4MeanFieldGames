---
type: "theorem"
title: "The conjugate of a sum"
summary: "Under the qualification condition, the conjugate of a sum is the attained infimal convolution of the conjugates."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.conjugate_sum_attained"]
challenge: "Challenges.AnalysisBase.Convex.Calculus"
task: "CONVEX-CONJUGATE-SUM"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

For $f,g \in \Gamma_0$ on a Banach space satisfying the qualification condition with $A = \mathrm{id}$, and $(f+g)^*(p)<+\infty$, $(f+g)^*(p)=\min_q[f^*(p-q)+g^*(q)]=(f^* \mathbin{\square} g^*)(p)$.

Here $E$ and $F$ are real normed spaces, Banach where stated, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is [[Proper-Function|proper]] if it never takes the value $-\infty$ and is finite somewhere, $\operatorname{dom} f = \{x : f(x) < +\infty\}$, convexity means convexity of $f$ on $\operatorname{dom} f$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], $f \mathbin{\square} g$ the [[Infimal-Convolution|infimal convolution]], and $\Gamma_0$ the proper convex lower semicontinuous functions. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It's part of the convex duality chain that the owner has made the first priority, which the Gomes–Ricciardi paper (Section 4) and the stationary paper's weak-growth case use.

## Fidelity

Brezis (2011), Sections 1.2–1.5, and Ekeland and Témam (1999), Chapters I and III, treat these results; the ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` prove each of them and served as the guide. Convexity is stated as convexity of the real values on the domain, because Mathlib has no scalar multiplication on the extended reals. The exact theorem numbers in the two books aren't checked here: an auditor should locate each result in them, in `literature/books/foundations/`, and report any that neither book states.

This note proves less than Brezis: Exercise 1.23(3), printed pp. 26–27, with Theorem 1.12, gives the same attained identity for proper convex $f$ and $g$ on a normed space, with the continuity condition at a point and no lower semicontinuity. This note follows the lecture notes, which state it for $\Gamma_0$ on a Banach space, so it additionally assumes that $f$ and $g$ are lower semicontinuous and that $E$ is complete, and is a restricted case. The library also proves the general form, without these three assumptions, as `AnalysisBase.Convex.conjugate_sum_attained_of_continuousAt`, from which the theorem here follows.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Calculus`

**Lean:** `AnalysisBase.Convex.conjugate_sum_attained`, in `AnalysisBase.Convex.Calculus`

```lean
AnalysisBase.Convex.conjugate_sum_attained.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] (f g : E → EReal) (hf : AnalysisBase.Convex.IsProper f)
  (hg : AnalysisBase.Convex.IsProper g) (hfc : ConvexOn ℝ {x | f x < ⊤} fun x => (f x).toReal)
  (hgc : ConvexOn ℝ {x | g x < ⊤} fun x => (g x).toReal) (hfl : LowerSemicontinuous f)
  (hgl : LowerSemicontinuous g) (hCQ : ∃ x, f x < ⊤ ∧ g x < ⊤ ∧ ContinuousAt g x)
  (p : StrongDual ℝ E) (hp : AnalysisBase.Convex.conjugate (fun x => f x + g x) p < ⊤) :
  ∃ q,
    AnalysisBase.Convex.conjugate (fun x => f x + g x) p =
        AnalysisBase.Convex.conjugate f (p - q) + AnalysisBase.Convex.conjugate g q ∧
      AnalysisBase.Convex.conjugate (fun x => f x + g x) p =
        AnalysisBase.Convex.infConvolution (AnalysisBase.Convex.conjugate f)
          (AnalysisBase.Convex.conjugate g) p
```

**Proof record:** [[Conjugate-Sum.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Infimal-Convolution]]
- [[Proper-Function]]
<!-- generated:end -->

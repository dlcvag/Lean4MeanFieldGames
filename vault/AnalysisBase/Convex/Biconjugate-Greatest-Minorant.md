---
type: "theorem"
title: "The biconjugate as the greatest minorant"
summary: "The biconjugate is the greatest lower semicontinuous convex minorant."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.biconjugate_greatest_minorant"]
challenge: "Challenges.AnalysisBase.Convex.Biconjugation"
task: "CONVEX-BICONJUGATE-GREATEST-MINORANT"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

If proper $f$ has a continuous affine minorant, its restricted biconjugate is in $\Gamma_0$, lies below $f$, and dominates every $\Gamma_0$ minorant of $f$.

Here $E$ and $F$ are real normed spaces, Banach where stated, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is [[Proper-Function|proper]] if it never takes the value $-\infty$ and is finite somewhere, $\operatorname{dom} f = \{x : f(x) < +\infty\}$, convexity means convexity of $f$ on $\operatorname{dom} f$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], $f \mathbin{\square} g$ the [[Infimal-Convolution|infimal convolution]], and $\Gamma_0$ the proper convex lower semicontinuous functions. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It's part of the convex duality chain that the owner has made the first priority, which the Gomes–Ricciardi paper (Section 4) and the stationary paper's weak-growth case use.

## Fidelity

Brezis (2011), Sections 1.2–1.5, and Ekeland and Témam (1999), Chapters I and III, treat these results; the ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` prove each of them and served as the guide. Convexity is stated as convexity of the real values on the domain, because Mathlib has no scalar multiplication on the extended reals. The exact theorem numbers in the two books aren't checked here: an auditor should locate each result in them, in `literature/books/foundations/`, and report any that neither book states.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Biconjugation`

**Lean:** `AnalysisBase.Convex.biconjugate_greatest_minorant`, in `AnalysisBase.Convex.Biconjugation`

```lean
AnalysisBase.Convex.biconjugate_greatest_minorant.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (f : E → EReal) (hf : AnalysisBase.Convex.IsProper f)
  (ha : ∃ p c, ∀ (x : E), ↑(p x - c) ≤ f x) :
  have b := fun x =>
    AnalysisBase.Convex.conjugate (AnalysisBase.Convex.conjugate f)
      ((NormedSpace.inclusionInDoubleDual ℝ E) x);
  AnalysisBase.Convex.IsProper b ∧
    (ConvexOn ℝ {x | b x < ⊤} fun x => (b x).toReal) ∧
      LowerSemicontinuous b ∧
        (∀ (x : E), b x ≤ f x) ∧
          ∀ (k : E → EReal),
            AnalysisBase.Convex.IsProper k →
              (ConvexOn ℝ {x | k x < ⊤} fun x => (k x).toReal) →
                LowerSemicontinuous k → (∀ (x : E), k x ≤ f x) → ∀ (x : E), k x ≤ b x
```

**Proof record:** [[Biconjugate-Greatest-Minorant.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Proper-Function]]
<!-- generated:end -->

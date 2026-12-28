---
type: "theorem"
title: "The conjugate of the perturbation function"
summary: "The conjugate of the perturbation function is the sum of two conjugates."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.perturbation_conjugate"]
challenge: "Challenges.AnalysisBase.Convex.FenchelRockafellar"
task: "CONVEX-PERTURBATION-CONJUGATE"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

For proper $f$ and $g$ and a continuous linear $A : E \to F$, let $V(z) = \inf_{x \in E} \bigl[f(x) + g(Ax + z)\bigr]$ for $z \in F$. Then $V^*(q) = f^*(-A^*q) + g^*(q)$ for every continuous linear $q$ on $F$. No convexity or attainment of the infimum is assumed, and $V$ may take the value $-\infty$.

Here $E$ and $F$ are real normed spaces, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is **proper** if it never takes the value $-\infty$ and is finite somewhere ([[Proper-Function]]), $\operatorname{dom} f = \{x : f(x) < +\infty\}$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], and $\Gamma_0$ the proper functions that are convex on their domain and lower semicontinuous. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It's a step in, or the statement of, Fenchel–Rockafellar duality, which the Gomes–Ricciardi paper uses in Section 4.

## Fidelity

Brezis (2011), Theorem 1.12, printed p. 15, is the case $A = \mathrm{id}$ with $f$ continuous at a point of $\operatorname{dom} f \cap \operatorname{dom} g$. Ekeland and Témam (1999), Chapter III, Section 4, treat the general continuous linear $A$ and the perturbation function; this citation is from memory and should be checked against the copy in `literature/books/foundations/EkelandTemam1999.pdf`. The general $A$ is the generalization the Gomes–Ricciardi paper uses, Section 4. The ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` prove this form, and served as the guide.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.FenchelRockafellar`

**Lean:** `AnalysisBase.Convex.perturbation_conjugate`, in `AnalysisBase.Convex.FenchelRockafellar`

```lean
AnalysisBase.Convex.perturbation_conjugate.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → EReal)
  (g : F → EReal) (hf : AnalysisBase.Convex.IsProper f) (hg : AnalysisBase.Convex.IsProper g)
  (A : E →L[ℝ] F) (q : StrongDual ℝ F) :
  AnalysisBase.Convex.conjugate (fun z => ⨅ x, f x + g (A x + z)) q =
    AnalysisBase.Convex.conjugate f (-q ∘SL A) + AnalysisBase.Convex.conjugate g q
```

**Proof record:** [[Perturbation-Conjugate.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Proper-Function]]
<!-- generated:end -->

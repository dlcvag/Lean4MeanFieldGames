---
type: "theorem"
title: "Fenchel–Rockafellar duality"
summary: "Under the qualification condition, the primal and dual values agree and the dual value is attained."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.fenchel_rockafellar"]
challenge: "Challenges.AnalysisBase.Convex.FenchelRockafellar"
task: "CONVEX-FENCHEL-ROCKAFELLAR"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

Let $E$ and $F$ be real Banach spaces, $f : E \to [-\infty,+\infty]$ and $g : F \to [-\infty,+\infty]$ proper, convex on their domains and lower semicontinuous (so $f,g \in \Gamma_0$), and $A : E \to F$ continuous linear. If the qualification condition below holds and $P>-\infty$, then $P$ is a real number, there is $q \in F^*$ with $f^*(-A^*q)$ and $g^*(q)$ both finite and $D(q)=P$, and $D(q') \le P$ for every $q' \in F^*$, so $P=\sup_{q'} D(q')$ and the supremum is attained. Nothing is asserted about attainment of $P$.

Here $E$ and $F$ are real normed spaces, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is **proper** if it never takes the value $-\infty$ and is finite somewhere ([[Proper-Function]]), $\operatorname{dom} f = \{x : f(x) < +\infty\}$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], and $\Gamma_0$ the proper functions that are convex on their domain and lower semicontinuous. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It's a step in, or the statement of, Fenchel–Rockafellar duality, which the Gomes–Ricciardi paper uses in Section 4.

## Fidelity

Brezis (2011), Theorem 1.12, printed p. 15, is the case $A = \mathrm{id}$ with $f$ continuous at a point of $\operatorname{dom} f \cap \operatorname{dom} g$. Ekeland and Témam (1999), Chapter III, Section 4, treat the general continuous linear $A$ and the perturbation function; this citation is from memory and should be checked against the copy in `literature/books/foundations/EkelandTemam1999.pdf`. This note proves less than the sources: both books state the theorem for convex functions with the continuity condition at a point and no lower semicontinuity (Ekeland and Témam also treat the finite-infimum case without completeness), whereas this note additionally assumes that $f$ and $g$ are lower semicontinuous and that $E$ and $F$ are complete, so it is a restricted case. The general $A$ is the generalization the Gomes–Ricciardi paper uses, Section 4. The ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` prove this form, and served as the guide.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.FenchelRockafellar`

**Lean:** `AnalysisBase.Convex.fenchel_rockafellar`, in `AnalysisBase.Convex.FenchelRockafellar`

```lean
AnalysisBase.Convex.fenchel_rockafellar.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] (f : E → EReal) (g : F → EReal)
  (hf : AnalysisBase.Convex.IsProper f) (hg : AnalysisBase.Convex.IsProper g)
  (hfc : ConvexOn ℝ {x | f x < ⊤} fun x => (f x).toReal)
  (hgc : ConvexOn ℝ {y | g y < ⊤} fun y => (g y).toReal) (hfl : LowerSemicontinuous f)
  (hgl : LowerSemicontinuous g) (A : E →L[ℝ] F)
  (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x)) (hP : ⊥ < ⨅ x, f x + g (A x)) :
  ∃ r q,
    ⨅ x, f x + g (A x) = ↑r ∧
      AnalysisBase.Convex.conjugate f (-q ∘SL A) < ⊤ ∧
        AnalysisBase.Convex.conjugate g q < ⊤ ∧
          -AnalysisBase.Convex.conjugate f (-q ∘SL A) - AnalysisBase.Convex.conjugate g q = ↑r ∧
            (∀ (q' : StrongDual ℝ F),
                -AnalysisBase.Convex.conjugate f (-q' ∘SL A) - AnalysisBase.Convex.conjugate g q' ≤
                  ↑r) ∧
              ⨆ q',
                  -AnalysisBase.Convex.conjugate f (-q' ∘SL A) -
                    AnalysisBase.Convex.conjugate g q' =
                ↑r
```

**Proof record:** [[Fenchel-Rockafellar.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Proper-Function]]
<!-- generated:end -->

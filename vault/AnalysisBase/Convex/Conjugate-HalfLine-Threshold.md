---
type: "theorem"
title: "The zero plateau of a half-line conjugate"
summary: "A half-line conjugate is nondecreasing and vanishes below any supporting slope at zero."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.conjugate_halfLine_threshold"]
challenge: "Challenges.AnalysisBase.Convex.PowerConjugate"
task: "CONJUGATE-HALFLINE-THRESHOLD"
sources: ["Ekeland"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $F:\mathbb R\to\mathbb R$ and $a\in\mathbb R$. Assume $F(0)=0$ and
$a m\le F(m)$ for every $m\ge0$. Define $\widetilde F(m)=F(m)$ for $m\ge0$ and
$\widetilde F(m)=+\infty$ for $m<0$. Its [[Fenchel-Conjugate|Fenchel conjugate]],
with $s$ representing the functional $m\mapsto sm$, is
$$
\widetilde F^*(s)=\sup_{m\ge0}(sm-F(m)).
$$
The extended-real function $s\mapsto\widetilde F^*(s)$ is nondecreasing, and
$$
s\le a\quad\Longrightarrow\quad\widetilde F^*(s)=0.
$$
No convexity, continuity, differentiability, or power-growth hypothesis is required.
The statement does not assert finiteness for $s>a$ or the converse implication for
vanishing of the conjugate.

## Why it matters

This identifies the plateau created by the nonnegative density constraint and prevents
an incorrect claim of strict convexity of the conjugate on the whole real line.

## Proof idea

For each $m\ge0$, the expression $sm-F(m)$ is nondecreasing in $s$, so its supremum
is nondecreasing. If $s\le a$, the supporting-line inequality gives $sm-F(m)\le0$.
At $m=0$ the expression is zero, which proves equality.

## Fidelity

The signature is exactly G2 of `GR_VARIATIONAL_PLAN.md`, with the namespace changed to
`AnalysisBase.Convex` and every binder retained. The result follows directly from the
conjugate definition and is a boundary consequence of the supporting-hyperplane
characterization in source B3: Ekeland–Temam, Proposition I.5.1, printed p. 21. It is
not attributed to that proposition as a verbatim half-line theorem.

Paper correspondence: Gomes–Ricciardi (2026), `final_version.tex`, lines 649–659.
The plan's owner point 3 flags the global strictness claim at lines 633 and 637 against
the plateau at line 655. For $F(m)=m^2/2$ on $m\ge0$, its extension has conjugate
$(\max(s,0))^2/2$, which is flat on $(-\infty,0]$ and hence not strictly convex on
$\mathbb R$. The present statement follows the plan's recommended threshold form;
strict convexity on an active half-line is a separate result with additional hypotheses.
No new bibliography key or definition is introduced.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.PowerConjugate`

**Lean:** `AnalysisBase.Convex.conjugate_halfLine_threshold`, in `AnalysisBase.Convex.PowerConjugate`

```lean
AnalysisBase.Convex.conjugate_halfLine_threshold (F : ℝ → ℝ) (a : ℝ) (hzero : F 0 = 0)
  (hsupport : ∀ (m : ℝ), 0 ≤ m → a * m ≤ F m) :
  (Monotone fun s =>
      AnalysisBase.Convex.conjugate (fun m => if 0 ≤ m then ↑(F m) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ)) ∧
    ∀ s ≤ a,
      AnalysisBase.Convex.conjugate (fun m => if 0 ≤ m then ↑(F m) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ) =
        0
```

**Proof record:** [[Conjugate-HalfLine-Threshold.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->

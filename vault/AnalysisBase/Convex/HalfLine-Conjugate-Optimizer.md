---
type: "theorem"
title: "Half-line optimizer, threshold and active strict convexity"
summary: "The half-line conjugate has a unique optimizer, vanishing exactly below the boundary slope, and is strictly convex on its active region."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.halfLine_conjugate_optimizer"]
challenge: "Challenges.AnalysisBase.Convex.ConjugateOptimizer"
task: "HALFLINE-CONJUGATE-OPTIMIZER"
sources: ["gomesTimeDependentFirstOrder2024", "Ekeland"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $F,f:\mathbb R\to\mathbb R$, $q>1$ and $C>0$. Assume $F$ is strictly convex on $[0,\infty)$, has derivative within that half-line equal to $f(m)$ at each $m\ge0$, and
$$C^{-1}m^q-C\le F(m)\qquad(m\ge0).$$
Extend $F$ by $+\infty$ on negative inputs and write $F^*$ for its [[Fenchel-Conjugate]]. Its real-valued restriction is strictly convex on $(f(0),\infty)$. For every $s\in\mathbb R$, there is a unique $m$ such that
$$m\ge0,\qquad F^*(s)=sm-F(m),\qquad (F^*)'(s)=m,$$
$$m=0\ \Longleftrightarrow\ s\le f(0),\qquad m>0\ \Longrightarrow\ f(m)=s.$$
The conjugate equality is in the extended reals and proves finiteness. At zero, the assumed derivative of $F$ is its right derivative. No normalization $F(0)=0$ is assumed.

## Why it matters

This identifies the active density and correctly handles vacuum, including the derivative at the threshold.

## Proof idea

Use coercivity for attainment and strict convexity for uniqueness. Supporting slopes yield the boundary threshold and interior first-order condition. The optimizer is a continuous monotone selection, which differentiates the conjugate. Strictness holds where the optimizer is positive.

## Fidelity

This follows the exact G4 statement and the plan’s owner points 2–3. Global strict convexity is false: $F(m)=m^2/2$ on $m\ge0$ gives $F^*(s)=(\max\{s,0\})^2/2$, constant for $s\le0$. With arbitrary $F(0)$, the inactive plateau is $-F(0)$; the contract makes no zero-plateau claim. Source: Ekeland–Temam, Proposition I.5.1, p. 21, for Fenchel equality; the boundary and active-region consequences are derived. Paper: Gomes–Ricciardi, `final_version.tex`, lines 633–659.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ConjugateOptimizer`

**Lean:** `AnalysisBase.Convex.halfLine_conjugate_optimizer`, in `AnalysisBase.Convex.ConjugateOptimizer`

```lean
AnalysisBase.Convex.halfLine_conjugate_optimizer (F f : ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
  (hstrict : StrictConvexOn ℝ (Set.Ici 0) F)
  (hderiv : ∀ (m : ℝ), 0 ≤ m → HasDerivWithinAt F (f m) (Set.Ici 0) m)
  (hlower : ∀ (m : ℝ), 0 ≤ m → C⁻¹ * m ^ q - C ≤ F m) :
  (StrictConvexOn ℝ (Set.Ioi (f 0)) fun s =>
      (AnalysisBase.Convex.conjugate (fun m => if 0 ≤ m then ↑(F m) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ)).toReal) ∧
    ∀ (s : ℝ),
      ∃! m,
        0 ≤ m ∧
          AnalysisBase.Convex.conjugate (fun n => if 0 ≤ n then ↑(F n) else ⊤)
                (s • ContinuousLinearMap.id ℝ ℝ) =
              ↑(s * m - F m) ∧
            HasDerivAt
                (fun t =>
                  (AnalysisBase.Convex.conjugate (fun n => if 0 ≤ n then ↑(F n) else ⊤)
                      (t • ContinuousLinearMap.id ℝ ℝ)).toReal)
                m s ∧
              (m = 0 ↔ s ≤ f 0) ∧ (0 < m → f m = s)
```

**Proof record:** [[HalfLine-Conjugate-Optimizer.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->

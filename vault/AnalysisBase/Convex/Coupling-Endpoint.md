---
type: "theorem"
title: "Right endpoint derivative of a coupling primitive"
summary: "A monotone coupling has a finite right limit at zero, which is the boundary derivative of its primitive."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.coupling_endpoint"]
challenge: "Challenges.AnalysisBase.Convex.CouplingPrimitive"
task: "COUPLING-ENDPOINT"
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $q>1$, $C>0$, and $f:\mathbb R\to\mathbb R$ be continuous and nondecreasing on $(0,\infty)$. Assume that, for every $m>0$,
$$C^{-1}m^{q-1}-C\le f(m)\le C(m^{q-1}+1).$$
There is $a\in\mathbb R$ such that $f(m)\to a$ as $m\downarrow0$. For every $m\ge0$, the primitive $F(n)=\int_0^n f(s)\,ds$ has derivative within $[0,\infty)$ equal to $a$ at $m=0$ and to $f(m)$ at $m>0$.

## Why it matters

This justifies the boundary slope used in [[HalfLine-Conjugate-Optimizer]].

## Proof idea

Monotonicity and the lower growth bound give a finite right limit. The endpoint fundamental theorem of calculus identifies the right derivative; ordinary continuity identifies each positive-density derivative.

## Fidelity

This follows the plan’s owner point 2: the boundary slope is $f(0+)$, independently of the arbitrary assigned value $f(0)$. It asserts no joint continuity of a parameter-dependent endpoint extension. Source: Gomes–Ricciardi, `final_version.tex`, lines 650–655. The plan verified no exact book theorem for this signature; it is an elementary monotone-limit and calculus bridge.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.CouplingPrimitive`

**Lean:** `AnalysisBase.Convex.coupling_endpoint`, in `AnalysisBase.Convex.CouplingPrimitive`

```lean
AnalysisBase.Convex.coupling_endpoint (f : ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
  (hcont : ContinuousOn f (Set.Ioi 0)) (hmono : MonotoneOn f (Set.Ioi 0))
  (hbound : ∀ (m : ℝ), 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f m ∧ f m ≤ C * (m ^ (q - 1) + 1)) :
  ∃ a,
    Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds a) ∧
      ∀ (m : ℝ),
        0 ≤ m →
          HasDerivWithinAt (fun n => ∫ (s : ℝ) in 0..n, f s) (if m = 0 then a else f m) (Set.Ici 0)
            m
```

**Proof record:** [[Coupling-Endpoint.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

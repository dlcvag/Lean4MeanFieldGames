---
type: "theorem"
title: "Joint continuity of a half-line conjugate"
summary: "Uniform superlinear lower growth makes a parameter-dependent half-line conjugate finite and continuous."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.continuous_halfLine_conjugate"]
challenge: "Challenges.AnalysisBase.Convex.CouplingPrimitive"
task: "CONTINUOUS-HALFLINE-CONJUGATE"
sources: ["gomesTimeDependentFirstOrder2024", "Ekeland"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $Z$ be any topological space, $q>1$, $C>0$, and $F:Z\times\mathbb R\to\mathbb R$ be jointly continuous on $Z\times[0,\infty)$. Assume
$$C^{-1}m^q-C\le F(z,m)\qquad(z\in Z,\ m\ge0).$$
Extend $F(z,\cdot)$ by $+\infty$ on $m<0$. Its [[Fenchel-Conjugate]]
$$F_z^*(s)=\sup_{m\ge0}\{sm-F(z,m)\}$$
is finite for every $z,s$, and $(z,s)\mapsto F_z^*(s)$, viewed as a real-valued function, is continuous on $Z\times\mathbb R$. No convexity assumption is needed.

## Why it matters

This gives the finite continuous integrand used in the action’s conjugate formulation.

## Proof idea

The uniform power lower bound confines maximizing points locally in the parameters to a common compact interval. The maximum of a jointly continuous function over that fixed interval is continuous.

## Fidelity

This is exactly the G3 contract. The Lean conclusion explicitly excludes $+\infty$ before taking `EReal.toReal`; the admissible point $m=0$ excludes $-\infty$. Sources: Gomes–Ricciardi, `final_version.tex`, lines 637 and 1184; Ekeland–Temam, I §4, pp. 17–20, and Rockafellar, Theorems 26.5–26.6, pp. 258–260, give surrounding conjugacy theory. The parameter-continuity bridge is a derived compact-maximization result, not a verbatim book theorem. No unregistered Rockafellar bibliography key is used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.CouplingPrimitive`

**Lean:** `AnalysisBase.Convex.continuous_halfLine_conjugate`, in `AnalysisBase.Convex.CouplingPrimitive`

```lean
AnalysisBase.Convex.continuous_halfLine_conjugate.{u_1} {Z : Type u_1} [TopologicalSpace Z]
  (F : Z → ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
  (hcont : ContinuousOn (fun z => F z.1 z.2) (Set.univ ×ˢ Set.Ici 0))
  (hlower : ∀ (z : Z) (m : ℝ), 0 ≤ m → C⁻¹ * m ^ q - C ≤ F z m) :
  (∀ (z : Z) (s : ℝ),
      AnalysisBase.Convex.conjugate (fun m => if 0 ≤ m then ↑(F z m) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ) ≠
        ⊤) ∧
    Continuous fun z =>
      (AnalysisBase.Convex.conjugate (fun m => if 0 ≤ m then ↑(F z.1 m) else ⊤)
          (z.2 • ContinuousLinearMap.id ℝ ℝ)).toReal
```

**Proof record:** [[Continuous-HalfLine-Conjugate.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->

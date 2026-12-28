---
type: "theorem"
title: "Coincidence of Weak and Norm Topologies in Finite Dimensions"
summary: "On a finite-dimensional real normed space, the weak topology coincides with the norm topology, and weak sequential convergence is equivalent to norm convergence."
tags: ["analysis", "functional-analysis", "weak-topology", "finite-dimensional"]
aliases: ["Brezis Proposition 3.6"]
lean: ["AnalysisBase.FunctionalAnalysis.finiteDimensional_weak_eq_norm"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakTopologyBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a finite-dimensional real normed space. Then:
- the weak topology $\sigma(E, E')$ induced on $E$ coincides with the norm topology on $E$;
- for every sequence $(u_n)_{n \in \mathbb{N}}$ in $E$ and every $x \in E$, $f(u_n) \to f(x)$ for all $f \in E'$ if and only if $u_n \to x$ in norm.

## Why it matters

This confirms that the distinction between weak and strong topologies is a purely infinite-dimensional phenomenon, and allows finite-dimensional projections or Galerkin coordinates to pass freely between weak and strong convergence.

## Proof idea

Using a finite basis $(b_i)$ of $E$ and its continuous coordinate functionals $\varphi_i \in E'$, the identity representation $y = \sum_i \varphi_i(y) b_i$ expresses the inverse map `WeakSpace ℝ E → E` as a finite sum of weakly continuous functions, hence continuous. Thus the weak and norm topologies coincide, and weak convergence of coordinates gives norm convergence of the finite sum.

## Fidelity

This is Brezis (2011), Proposition 3.6, printed p. 58. Topology equality is stated as `TopologicalSpace.induced (toWeakSpace ℝ E) inferInstance = (inferInstance : TopologicalSpace E)`. Vacuity check: holds for any finite-dimensional real normed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakTopologyBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.finiteDimensional_weak_eq_norm`, in `AnalysisBase.FunctionalAnalysis.WeakTopologyBasics`

```lean
AnalysisBase.FunctionalAnalysis.finiteDimensional_weak_eq_norm.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
  TopologicalSpace.induced (⇑(toWeakSpace ℝ E)) inferInstance = inferInstance ∧
    ∀ (u : ℕ → E) (x : E),
      (∀ (f : StrongDual ℝ E), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) ↔
        Filter.Tendsto u Filter.atTop (nhds x)
```

**Proof record:** [[Finite-Dimensional-Weak-Eq-Norm.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

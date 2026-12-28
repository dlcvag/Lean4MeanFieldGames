---
type: "theorem"
title: "Joint continuity of the coupling primitive"
summary: "Uniform power bounds allow the primitive to extend continuously to zero density."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.continuous_coupling_primitive"]
challenge: "Challenges.AnalysisBase.Convex.CouplingPrimitive"
task: "CONTINUOUS-COUPLING-PRIMITIVE"
sources: ["gomesTimeDependentFirstOrder2024", "brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $Z$ be any topological space, $q>1$, $C>0$, and $f:Z\times\mathbb R\to\mathbb R$. Assume joint continuity on $Z\times(0,\infty)$ and, for all $z\in Z$ and $m>0$,
$$C^{-1}m^{q-1}-C\le f(z,m)\le C(m^{q-1}+1).$$
Then $(z,m)\mapsto\int_0^m f(z,s)\,ds$ is continuous on $Z\times[0,\infty)$, with its relative product topology. Monotonicity is not assumed.

## Why it matters

Continuity of the primitive is the parameter regularity needed for [[Continuous-HalfLine-Conjugate]].

## Proof idea

On bounded density intervals, uniformly control the contribution near zero by the power bound. Away from zero, use joint continuity and parameter integration; then let the omitted interval shrink. This works for arbitrary topological parameter spaces.

## Fidelity

The exact G3 signature retains an arbitrary topological space $Z$. It does not assume continuity of $f$ at zero or a first-countable parameter topology. Source: Gomes–Ricciardi, `final_version.tex`, line 637. Related background: Brezis, dominated convergence Theorem 4.2, p. 90; Ekeland–Temam, Proposition IV.1.1, pp. 77–78. The plan attributes this as a derived parameter-integration bridge, not an exact book statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.CouplingPrimitive`

**Lean:** `AnalysisBase.Convex.continuous_coupling_primitive`, in `AnalysisBase.Convex.CouplingPrimitive`

```lean
AnalysisBase.Convex.continuous_coupling_primitive.{u_1} {Z : Type u_1} [TopologicalSpace Z]
  (f : Z → ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
  (hcont : ContinuousOn (fun z => f z.1 z.2) (Set.univ ×ˢ Set.Ioi 0))
  (hbound :
    ∀ (z : Z) (m : ℝ), 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f z m ∧ f z m ≤ C * (m ^ (q - 1) + 1)) :
  ContinuousOn (fun z => ∫ (s : ℝ) in 0..z.2, f z.1 s) (Set.univ ×ˢ Set.Ici 0)
```

**Proof record:** [[Continuous-Coupling-Primitive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

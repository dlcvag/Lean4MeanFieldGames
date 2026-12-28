---
type: "theorem"
title: "Joint continuity of a finite-dimensional conjugate"
summary: "A continuous Euclidean family with uniform superlinear lower growth has a finite continuous conjugate."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.continuous_conjugate"]
challenge: "Challenges.AnalysisBase.Convex.ConjugateOptimizer"
task: "CONTINUOUS-CONJUGATE"
sources: ["gomesTimeDependentFirstOrder2024", "Ekeland"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $Z$ be any topological space, $d\in\mathbb N$, $r>1$, $C>0$, and $H:Z\times\mathbb R^d\to\mathbb R$ be jointly continuous. Assume
$$C^{-1}\lVert x\rVert^r-C\le H(z,x)\qquad(z\in Z,\ x\in\mathbb R^d).$$
The [[Fenchel-Conjugate]]
$$H_z^*(p)=\sup_x\{\langle p,x\rangle-H(z,x)\}$$
is finite for every $z,p$, and $(z,p)\mapsto H_z^*(p)$, viewed as a real function, is jointly continuous. Convexity of $H$ is not assumed; the norm and pairing are Euclidean.

## Why it matters

This establishes the parameter continuity needed for continuous integral functionals.

## Proof idea

Uniform superlinear growth dominates bounded dual momenta at large norm. Locally the supremum is a maximum over one compact ball, so Mathlib’s compact maximum continuity theorem applies.

## Fidelity

The exact G4 statement includes all finite dimensions, including $d=0$, and arbitrary topological parameter spaces. Finiteness is established before interpreting the extended-real value as real. Sources: Gomes–Ricciardi, `final_version.tex`, lines 633 and 1175–1184; Ekeland–Temam, I §4, pp. 17–20; Rockafellar, Theorems 26.5–26.6, pp. 258–260. Parameter continuity is a derived compact-maximization bridge, not a claim that these books state this parameterized signature. No new bibliography key is introduced.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ConjugateOptimizer`

**Lean:** `AnalysisBase.Convex.continuous_conjugate`, in `AnalysisBase.Convex.ConjugateOptimizer`

```lean
AnalysisBase.Convex.continuous_conjugate.{u_1} {Z : Type u_1} [TopologicalSpace Z] {d : ℕ}
  (H : Z → EuclideanSpace ℝ (Fin d) → ℝ) (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
  (hcont : Continuous fun z => H z.1 z.2)
  (hlower : ∀ (z : Z) (x : EuclideanSpace ℝ (Fin d)), C⁻¹ * ‖x‖ ^ r - C ≤ H z x) :
  (∀ (z : Z) (p : EuclideanSpace ℝ (Fin d)),
      AnalysisBase.Convex.conjugate (fun x => ↑(H z x)) ((innerSL ℝ) p) ≠ ⊤) ∧
    Continuous fun z =>
      (AnalysisBase.Convex.conjugate (fun x => ↑(H z.1 x)) ((innerSL ℝ) z.2)).toReal
```

**Proof record:** [[Continuous-Conjugate.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->

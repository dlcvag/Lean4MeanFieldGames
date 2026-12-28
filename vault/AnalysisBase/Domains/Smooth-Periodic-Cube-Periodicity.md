---
type: "theorem"
title: "Library smooth periodic tests are integer-periodic in coordinate space"
summary: "Reading a library `SmoothPeriodic d` test in supremum-norm coordinates satisfies the cube-side integer periodicity equation."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.SmoothPeriodic.cube_periodic"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and let $\varphi$ be a [[Smooth-Periodic-Function|smooth periodic test function]] on Euclidean $\mathbb{R}^d$. Then for every $k \in \mathbb{Z}^d$ and every $x \in \mathbb{R}^d$,
$$
\varphi(x + k) = \varphi(x)
$$
(after converting coordinate tuples to Euclidean $\mathbb{R}^d$).

## Why it matters

Supplies the exact periodicity hypothesis needed to feed library `SmoothPeriodic d` tests into cube-side weak-derivative equations.

## Proof idea

Directly applies `φ.periodic k (WithLp.toLp 2 x)`.

## Fidelity

Project bridge theorem in `AnalysisBase.Domains.CubeTorus`, included in `Challenges.AnalysisBase.Domains.CubeTorus`. It is a project lemma with no printed source: Brezis is cited as background only, for weak derivatives against smooth tests (chapter 9), and prints no theorem about the library's `SmoothPeriodic` bundle or about changing from Euclidean to supremum-norm coordinates. The proof is the coordinate identity $\iota(x+k)=\iota(x)+\iota(k)$ for the linear map $\iota$ = `WithLp.toLp 2`, followed by the bundle's periodicity field.

Vacuity check: `SmoothPeriodic d` is inhabited and the translation identity holds for every $k \in \mathbb{Z}^d$ and $x \in \mathbb{R}^d$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.SmoothPeriodic.cube_periodic`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.SmoothPeriodic.cube_periodic {d : ℕ}
  (φ : AnalysisBase.Domains.SmoothPeriodic d) (k : Fin d → ℤ) (x : (i : Fin d) → (fun x => ℝ) i) :
  φ.toFun (WithLp.toLp 2 (x + fun i => ↑(k i))) = φ.toFun (WithLp.toLp 2 x)
```

**Proof record:** [[Smooth-Periodic-Cube-Periodicity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->

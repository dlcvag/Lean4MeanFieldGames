---
type: "theorem"
title: "Cube-to-torus transfer followed by quotient pullback recovers periodic functions"
summary: "An integer-periodic coordinate function is recovered at every point of $\\mathbb{R}^d$ after transferring to $\\mathbb{T}^d$ and pulling back via the quotient map."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus_lift"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a type, and let $f : \mathbb{R}^d \to E$ be integer-periodic, meaning $f(x + k) = f(x)$ for all $k \in \mathbb{Z}^d$ and $x \in \mathbb{R}^d$. Then for every $x \in \mathbb{R}^d$, applying the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] and evaluating at the [[Torus-Measure|torus quotient]] $q(x)$ recovers $f(x)$:
$$
\operatorname{cubeToTorus}(f)(q(x)) = f(x).
$$

## Why it matters

Shows that integer-periodic coordinate functions descend cleanly to $\mathbb{T}^d$ without altering their values anywhere on $\mathbb{R}^d$, including on cell boundaries.

## Proof idea

Converts coordinate periodicity to Euclidean periodicity via `periodic_pi_iff` and applies `IsPeriodic.periodize_restrict`.

## Fidelity

Project bridge theorem in `AnalysisBase.Domains.CubeTorus`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge can now be written; none is attached yet.

Vacuity check: periodicity is satisfied by all constant functions and trigonometric polynomials; the equality holds at every $x \in \mathbb{R}^d$.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.cubeToTorus_lift`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus_lift.{u_1} {d : ℕ} {E : Type u_1} (f : (Fin d → ℝ) → E)
  (hf : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), f (x + fun i => ↑(k i)) = f x) (x : Fin d → ℝ) :
  AnalysisBase.Domains.cubeToTorus f (AnalysisBase.Domains.torusQuotient d (WithLp.toLp 2 x)) = f x
```

**Proof record:** [[Cube-Torus-Periodic-Round-Trip.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Measure]]
<!-- generated:end -->

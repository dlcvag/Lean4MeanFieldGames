---
type: "theorem"
title: "Equivalence of weak derivatives on the cube and the torus"
summary: "For an integrable function on $[0, 1)^d$, its cube-to-torus transfer has weak derivative $\\operatorname{cubeToTorus}(g)$ on $\\mathbb{T}^d$ if and only if $g \\in L^1([0, 1)^d)$ and satisfies periodic integration by parts on $[0, 1)^d$."
tags: ["analysis", "sobolev-spaces", "torus", "weak-derivative", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.hasWeakDeriv_cubeToTorus_iff"]
challenge: "Challenges.AnalysisBase.Sobolev.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $i \in \{1, \dots, d\}$, and let $f, g : \mathbb{R}^d \to \mathbb{R}$ with $f \in L^1([0, 1)^d)$. Then the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] of $g$ is the $i$-th [[Torus-Weak-Derivative|weak derivative on the torus]] of the transfer of $f$ if and only if $g \in L^1([0, 1)^d)$ and, for every $C^\infty$ integer-periodic test function $\varphi : \mathbb{R}^d \to \mathbb{R}$,
$$
\int_{[0, 1)^d} g(x) \varphi(x)\,dx = -\int_{[0, 1)^d} f(x) \, D\varphi(x)(e_i)\,dx.
$$

## Why it matters

Connects weak derivatives defined on $[0, 1)^d$ against smooth periodic coordinate tests (as used in papers) with the library's torus weak-derivative predicate `HasWeakDeriv`.

## Proof idea

Transfers integrability via `cubeToTorus_integrable_iff`, converts test functions between `Fin d → ℝ` and `SmoothPeriodic d` via `exists_smoothPeriodic_of_cube` and `SmoothPeriodic.cube_smooth`/`cube_periodic`/`cube_partialDeriv`, and equates the integrals via `cubeToTorus_integral`.

## Fidelity

Project bridge theorem in `AnalysisBase.Sobolev.TorusCube`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge could be written. The challenge `Challenges.AnalysisBase.Sobolev.CubeTorus` states the target independently.

Vacuity check: $f$ is explicitly assumed integrable on $[0, 1)^d$ and $g \in L^1([0, 1)^d)$ is part of the right-hand side; smooth periodic $\varphi$ and its derivatives $D\varphi(x)(e_i)$ are bounded and continuous on $[0, 1)^d$, so all integrals are genuine Bochner integrals and `fderiv ℝ φ` is the genuine Fréchet derivative.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CubeTorus`

**Lean:** `AnalysisBase.Sobolev.Torus.hasWeakDeriv_cubeToTorus_iff`, in `AnalysisBase.Sobolev.TorusCube`

```lean
AnalysisBase.Sobolev.Torus.hasWeakDeriv_cubeToTorus_iff {d : ℕ} {i : Fin d} {f g : (Fin d → ℝ) → ℝ}
  (hf :
    MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1))) :
  AnalysisBase.Domains.HasWeakDeriv i (AnalysisBase.Domains.cubeToTorus f)
      (AnalysisBase.Domains.cubeToTorus g) ↔
    MeasureTheory.MemLp g 1 (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1)) ∧
      ∀ (φ : (Fin d → ℝ) → ℝ),
        ContDiff ℝ (↑⊤) φ →
          (∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun j => ↑(k j)) = φ x) →
            ∫ (x : Fin d → ℝ) in Set.univ.pi fun x => Set.Ico 0 1, g x * φ x =
              -∫ (x : Fin d → ℝ) in Set.univ.pi fun x => Set.Ico 0 1,
                  f x * (fderiv ℝ φ x) ((Pi.basisFun ℝ (Fin d)) i)
```

**Proof record:** [[Cube-Torus-Weak-Derivative-Equivalence.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Weak-Derivative]]
<!-- generated:end -->

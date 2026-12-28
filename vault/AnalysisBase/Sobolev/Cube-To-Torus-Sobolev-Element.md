---
type: "theorem"
title: "Constructing a torus Sobolev element from cube data"
summary: "Cube $L^p$ data $(u, Du)$ satisfying the periodic cube weak-derivative equations ($1 \\le p \\le \\infty$) defines an element of $W^{1,p}(\\mathbb{T}^d)$ whose value and gradient agree almost everywhere with the cube-to-torus transfers."
tags: ["analysis", "sobolev-spaces", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.exists_w1p_of_cube"]
challenge: "Challenges.AnalysisBase.Sobolev.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$ and let $1 \le p \le \infty$. Let $u : \mathbb{R}^d \to \mathbb{R}$ and $Du : \mathbb{R}^d \to \mathbb{R}^d$ satisfy $u \in L^p([0, 1)^d)$ and $(Du)_i \in L^p([0, 1)^d) \cap L^1([0, 1)^d)$ for every $i \in \{1, \dots, d\}$, and suppose that for every $i \in \{1, \dots, d\}$ and every $C^\infty$ integer-periodic test function $\varphi : \mathbb{R}^d \to \mathbb{R}$,
$$
\int_{[0, 1)^d} (Du)_i(x) \varphi(x)\,dx = -\int_{[0, 1)^d} u(x) \, D\varphi(x)(e_i)\,dx.
$$
Then there exists an element $U$ of the [[Torus-Sobolev-Space|torus Sobolev space]] $W^{1,p}(\mathbb{T}^d)$ whose value agrees almost everywhere (with respect to [[Torus-Measure|normalized Haar measure]]) with the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] of $u$, and whose $i$-th weak gradient component agrees almost everywhere with the cube-to-torus transfer of $(Du)_i$ for every $i \in \{1, \dots, d\}$.

## Why it matters

Allows papers working with coordinate functions on $[0, 1)^d$ to construct library $W^{1,p}(\mathbb{T}^d)$ elements and invoke all torus Sobolev theorems (Poincaré, Rellich, reflexivity, density) without re-proving them on the cube.

## Proof idea

Transfer $L^p$ membership of $u$ and $(Du)_i$ to the torus via `cubeToTorus_memLp_iff`, deduce integrability of $u$ from $1 \le p$ and finite cube measure, apply `hasWeakDeriv_cubeToTorus_iff`, and construct $U$ using `ofWeakGradient`.

## Fidelity

Project bridge theorem in `AnalysisBase.Sobolev.TorusCube`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge could be written. The challenge `Challenges.AnalysisBase.Sobolev.CubeTorus` states the target independently.

Vacuity check: since $[0, 1)^d$ has finite measure $1$ and $1 \le p \le \infty$, `MemLp u p` implies integrability of $u$, and `MemLp (Du · i) 1` is explicit in `hweak`; smooth periodic tests are bounded and $C^\infty$, so all integrals and Fréchet derivatives are genuine.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CubeTorus`

**Lean:** `AnalysisBase.Sobolev.Torus.exists_w1p_of_cube`, in `AnalysisBase.Sobolev.TorusCube`

```lean
AnalysisBase.Sobolev.Torus.exists_w1p_of_cube {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : (Fin d → ℝ) → ℝ) (Du : (Fin d → ℝ) → Fin d → ℝ)
  (hu : MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1)))
  (hDu :
    ∀ (i : Fin d),
      MeasureTheory.MemLp (fun x => Du x i) p
        (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1)))
  (hweak :
    ∀ (i : Fin d),
      MeasureTheory.MemLp (fun x => Du x i) 1
          (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1)) ∧
        ∀ (φ : (Fin d → ℝ) → ℝ),
          ContDiff ℝ (↑⊤) φ →
            (∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun j => ↑(k j)) = φ x) →
              ∫ (x : Fin d → ℝ) in Set.univ.pi fun x => Set.Ico 0 1, Du x i * φ x =
                -∫ (x : Fin d → ℝ) in Set.univ.pi fun x => Set.Ico 0 1,
                    u x * (fderiv ℝ φ x) ((Pi.basisFun ℝ (Fin d)) i)) :
  ∃ U,
    ↑↑(AnalysisBase.Sobolev.Torus.value U) =ᵐ[AnalysisBase.Domains.torusMeasure d]
        AnalysisBase.Domains.cubeToTorus u ∧
      ∀ (i : Fin d),
        ↑↑((AnalysisBase.Sobolev.Torus.gradient i) U) =ᵐ[AnalysisBase.Domains.torusMeasure d]
          AnalysisBase.Domains.cubeToTorus fun x => Du x i
```

**Proof record:** [[Cube-To-Torus-Sobolev-Element.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->

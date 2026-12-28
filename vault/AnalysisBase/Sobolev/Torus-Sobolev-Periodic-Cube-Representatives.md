---
type: "theorem"
title: "Periodic measurable cube representatives for torus Sobolev elements"
summary: "Every element of $W^{1,p}(\\mathbb{T}^d)$ ($1 \\le p \\le \\infty$) admits globally measurable, integer-periodic coordinate representatives $(u, Du)$ on $\\mathbb{R}^d$ satisfying the cube $L^p$ and weak-derivative conditions."
tags: ["analysis", "sobolev-spaces", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.exists_periodic_cube_representatives"]
challenge: "Challenges.AnalysisBase.Sobolev.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $1 \le p \le \infty$, and let $U$ be an element of the [[Torus-Sobolev-Space|torus Sobolev space]] $W^{1,p}(\mathbb{T}^d)$. Then there exist functions $u : \mathbb{R}^d \to \mathbb{R}$ and $Du : \mathbb{R}^d \to \mathbb{R}^d$ such that:

1. $u$ and $Du$ are globally measurable on $\mathbb{R}^d$;
2. $u$ and $Du$ are integer-periodic, i.e., $u(x + k) = u(x)$ and $Du(x + k) = Du(x)$ for all $k \in \mathbb{Z}^d$ and $x \in \mathbb{R}^d$;
3. $u \in L^p([0, 1)^d)$ and $(Du)_i \in L^p([0, 1)^d) \cap L^1([0, 1)^d)$ for every $i \in \{1, \dots, d\}$;
4. for every $i \in \{1, \dots, d\}$ and every $C^\infty$ integer-periodic test function $\varphi : \mathbb{R}^d \to \mathbb{R}$,
   $$
   \int_{[0, 1)^d} (Du)_i(x) \varphi(x)\,dx = -\int_{[0, 1)^d} u(x) \, D\varphi(x)(e_i)\,dx;
   $$
5. the value of $U$ agrees almost everywhere (with respect to [[Torus-Measure|normalized Haar measure]]) with the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] of $u$, and the $i$-th gradient component of $U$ agrees almost everywhere with the cube-to-torus transfer of $(Du)_i$ for every $i \in \{1, \dots, d\}$.

## Why it matters

Provides the reverse direction of the Sobolev bridge: any solution obtained in the library space $W^{1,p}(\mathbb{T}^d)$ can be unpacked into concrete globally measurable, integer-periodic coordinate functions on $\mathbb{R}^d$ for paper-level statements.

## Proof idea

Pull back the canonical `Lp` representatives `value U` and `gradient i U` along the measurable coordinate quotient map $x \mapsto \operatorname{torusQuotient}_d(x)$. Quotient pullback immediately gives measurability, integer periodicity, and exact round-trip recovery under `cubeToTorus` (`cubeToTorus_quotient`), from which the cube $L^p$ and weak-derivative properties follow via `cubeToTorus_memLp_iff` and `hasWeakDeriv_cubeToTorus_iff`.

## Fidelity

Project bridge theorem in `AnalysisBase.Sobolev.TorusCube`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge could be written. The challenge `Challenges.AnalysisBase.Sobolev.CubeTorus` states the target independently.

Vacuity check: holds for every $U \in W^{1,p}(\mathbb{T}^d)$ (inhabited by $0$) and every $1 \le p \le \infty$; all integrals and derivatives in the weak-derivative conclusion are genuine.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement. It is the converse of [[Cube-To-Torus-Sobolev-Element]]: it lifts an element of $W^{1,p}(\mathbb{T}^d)$ to periodic functions on $\mathbb{R}^d$ whose restrictions to $[0, 1)^d$ satisfy the periodic weak-derivative identity.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CubeTorus`

**Lean:** `AnalysisBase.Sobolev.Torus.exists_periodic_cube_representatives`, in `AnalysisBase.Sobolev.TorusCube`

```lean
AnalysisBase.Sobolev.Torus.exists_periodic_cube_representatives {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (U : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) :
  ∃ u Du,
    Measurable u ∧
      Measurable Du ∧
        (∀ (k : Fin d → ℤ) (x : Fin d → ℝ), u (x + fun j => ↑(k j)) = u x) ∧
          (∀ (k : Fin d → ℤ) (x : Fin d → ℝ), Du (x + fun j => ↑(k j)) = Du x) ∧
            MeasureTheory.MemLp u p
                (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1)) ∧
              (∀ (i : Fin d),
                  MeasureTheory.MemLp (fun x => Du x i) p
                    (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1))) ∧
                (∀ (i : Fin d),
                    MeasureTheory.MemLp (fun x => Du x i) 1
                        (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1)) ∧
                      ∀ (φ : (Fin d → ℝ) → ℝ),
                        ContDiff ℝ (↑⊤) φ →
                          (∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun j => ↑(k j)) = φ x) →
                            ∫ (x : Fin d → ℝ) in Set.univ.pi fun x => Set.Ico 0 1, Du x i * φ x =
                              -∫ (x : Fin d → ℝ) in Set.univ.pi fun x => Set.Ico 0 1,
                                  u x * (fderiv ℝ φ x) ((Pi.basisFun ℝ (Fin d)) i)) ∧
                  ↑↑(AnalysisBase.Sobolev.Torus.value U) =ᵐ[AnalysisBase.Domains.torusMeasure d]
                      AnalysisBase.Domains.cubeToTorus u ∧
                    ∀ (i : Fin d),
                      ↑↑((AnalysisBase.Sobolev.Torus.gradient i)
                              U) =ᵐ[AnalysisBase.Domains.torusMeasure d]
                        AnalysisBase.Domains.cubeToTorus fun x => Du x i
```

**Proof record:** [[Torus-Sobolev-Periodic-Cube-Representatives.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->

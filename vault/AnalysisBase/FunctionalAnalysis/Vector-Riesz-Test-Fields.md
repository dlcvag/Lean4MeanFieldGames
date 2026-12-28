---
type: "theorem"
title: "Riesz representation by test fields on an open set"
summary: "A bounded functional on compactly supported test fields of an open set is represented by a unique finite vector measure without mass outside the set, whose total variation is the norm of the functional."
tags: ["analysis", "functional-analysis", "measure-theory", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.vector_riesz_open"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.VectorRiesz"
task: ""
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let $T$ be a linear subspace of $C_b(\mathbb R^d;\mathbb R^d)$ such that every $f\in T$ has compact support contained in $\Omega$, and $T$ contains every $C^\infty$ field with compact support in $\Omega$. Let $\Lambda:T\to\mathbb R$ be linear and bounded for the sup norm. Then there is a finite $\mathbb R^d$-valued Borel measure $D$ such that

* $\lvert D\rvert(\mathbb R^d)=\|\Lambda\|$ and $\lvert D\rvert(\mathbb R^d\setminus\Omega)=0$;
* $\Lambda(f)=\sum_{i=1}^d\bigl(\int f_i\,dD\bigr)_i$ for every $f\in T$, where $f_i$ is the $i$th component of $f$;
* every finite $\mathbb R^d$-valued measure $D'$ with no mass outside $\Omega$ and the same representation of $\Lambda$ equals $D$.

## Why it matters

It is the representation step for distributions that are bounded on test fields: the gradient of a function of bounded variation, [[BV-Derivative-Uniqueness-And-Mass]], and any distribution that is bounded on test fields. Mass equal to the norm is what identifies the variation of the function with the mass of its measure.

## Proof idea

Hahn–Banach extends $\Lambda$ to $C_b(\mathbb R^d;\mathbb R^d)$ with the same norm. [[Vector-Riesz-Representation]] represents the extension by a measure on $\mathbb R^d$ of mass at most $\|\Lambda\|$, and the restriction of that measure to $\Omega$ represents $\Lambda$ on $T$, since fields in $T$ vanish outside $\Omega$. The reverse bound $\|\Lambda\|\le\lvert D\rvert(\mathbb R^d)$ is the estimate $\lvert\int f\cdot dD\rvert\le\|f\|\,\lvert D\rvert(\mathbb R^d)$. Uniqueness applies [[Vector-Measure-Fundamental-Lemma]] to the difference of two representing measures, tested on the fields $\varphi\,e_i$ with $\varphi\in C_c^\infty(\Omega)$.

## Fidelity

Evans–Gariepy, revised edition, §1.8 and the proof of Theorem 5.1, printed pp. 194–195, where $T$ is the space of $C^1_c(\Omega;\mathbb R^d)$ fields; the statement here allows any space between $C_c^\infty(\Omega)$ fields and the bounded continuous fields with compact support in $\Omega$, which includes both. The pairing is written coordinatewise as $\sum_i(\int f_i\,dD)_i$, which equals the integral of $f\cdot dD$. The uniqueness clause is for measures of finite variation without mass outside $\Omega$; without that restriction the measure is not unique, because mass outside $\Omega$ is invisible to $T$. The case $d=0$ is allowed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.VectorRiesz`

**Lean:** `AnalysisBase.FunctionalAnalysis.vector_riesz_open`, in `AnalysisBase.FunctionalAnalysis.VectorRieszOpen`

```lean
AnalysisBase.FunctionalAnalysis.vector_riesz_open {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsOpen Ω)
  (T :
    Submodule ℝ (BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
  (hTΩ : ∀ f ∈ T, HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ Ω)
  (hT :
    ∀ (g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))),
      ContDiff ℝ ↑⊤ ⇑g → HasCompactSupport ⇑g → tsupport ⇑g ⊆ Ω → g ∈ T)
  (Λ : ↥T →L[ℝ] ℝ) :
  ∃ D,
    D.variation Set.univ = ENNReal.ofReal ‖Λ‖ ∧
      D.variation Ωᶜ = 0 ∧
        (∀ (f : ↥T),
            Λ f =
              ∑ i,
                ∫ᵛ (x : EuclideanSpace ℝ (Fin d)), (↑f x).ofLp i ∂[ContinuousLinearMap.lsmul ℝ ℝ;
                      D].ofLp
                  i) ∧
          ∀
            (D' :
              MeasureTheory.VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))),
            D'.variation Set.univ < ⊤ →
              D'.variation Ωᶜ = 0 →
                (∀ (f : ↥T),
                    Λ f =
                      ∑ i,
                        ∫ᵛ (x : EuclideanSpace ℝ (Fin d)),
                              (↑f x).ofLp i ∂[ContinuousLinearMap.lsmul ℝ ℝ; D'].ofLp
                          i) →
                  D' = D
```

**Proof record:** [[Vector-Riesz-Test-Fields.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

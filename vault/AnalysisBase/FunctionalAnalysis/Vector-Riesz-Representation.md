---
type: "theorem"
title: "Riesz representation of functionals on bounded continuous vector fields"
summary: "A bounded linear functional on the bounded continuous fields of Euclidean space is represented, on compactly supported fields, by a finite vector measure whose total variation is at most the bound."
tags: ["analysis", "functional-analysis", "measure-theory", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.vector_riesz_representation"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.VectorRiesz"
task: ""
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $d\in\mathbb N$ and let $L$ be a continuous real linear functional on the space $C_b(\mathbb R^d;\mathbb R^d)$ of bounded continuous fields with the sup norm, with $\|L\|\le C$ for a constant $C\ge 0$. Then there is a finite $\mathbb R^d$-valued Borel measure $D$ with $\lvert D\rvert(\mathbb R^d)\le C$ such that, for every bounded continuous $\varphi:\mathbb R^d\to\mathbb R$, every index $i$ and every compactly supported bounded continuous field $f$ with $f=\varphi\,e_i$,
$$\Bigl(\int\varphi\,dD\Bigr)_i=L(f).$$
Here $\lvert D\rvert$ is the total variation of $D$ for the Euclidean norm, and the integral is the vector-measure integral.

## Why it matters

It is the existence half of the representation of the distributional derivative of a function of bounded variation, [[BV-Derivative-Uniqueness-And-Mass]], now stated for any bounded functional. The test-field version is [[Vector-Riesz-Test-Fields]].

## Proof idea

Extend $L$ to a positive functional on the bounded scalar functions on the product of $\mathbb R^d$ with the closed Euclidean unit ball, where the field $f$ becomes the function $(x,\omega)\mapsto\langle f(x),\omega\rangle$ and the constant function $1$ is sent to $C$. Positivity of the extension is the inequality $\lvert L(f)\rvert\le C\lVert f\rVert$. Mathlib's positive Riesz–Markov theorem gives a finite measure $\mu$ on the product with mass at most $C$. The measure $D$ is the image under the projection to $\mathbb R^d$ of the vector measure with density $\omega$ with respect to $\mu$; its variation is at most $\mu$.

## Fidelity

Evans–Gariepy, revised edition, Theorem 1.38 (the Riesz representation theorem for vector-valued functionals, printed pp. 59–64: the statement is on p. 59 and the proof on pp. 60–64), in a restricted form. That theorem represents a linear functional on $C_c(\mathbb R^d;\mathbb R^m)$ that is bounded on the fields supported in each compact set, with a bound that may depend on the compact set, by a Radon measure that may have infinite mass (for $d=1$, $f\mapsto\int f\,dx$ is such a functional and its measure is Lebesgue measure). The Lean statement assumes a single bound $C$ for all compactly supported fields, and concludes that the measure is finite, with Euclidean total variation at most $C$: it is the globally bounded, finite-mass case of Theorem 1.38, not the full local result.

The proof is the project's own and not the book's: it extends the functional, positively, to a product with the closed unit ball and applies the scalar Riesz theorem there. Evans–Gariepy's proof constructs the variation measure as a supremum over test fields and then represents a positive scalar functional. The Lean statement was proved privately inside the proof of [[BV-Derivative-Uniqueness-And-Mass]] and made public without change.

It asserts the representation only on compactly supported fields of the form $\varphi\,e_i$, which is what the sup-norm functional determines on $C_c$; no claim is made off compactly supported fields. The mass bound is the Euclidean total variation, not a sum of coordinate variations. The case $d=0$ is allowed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.VectorRiesz`

**Lean:** `AnalysisBase.FunctionalAnalysis.vector_riesz_representation`, in `AnalysisBase.FunctionalAnalysis.VectorRiesz`

```lean
AnalysisBase.FunctionalAnalysis.vector_riesz_representation {d : ℕ}
  (L : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
  {C : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) :
  ∃ D,
    D.variation Set.univ ≤ ENNReal.ofReal C ∧
      ∀ (φ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
        (f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (i : Fin d),
        HasCompactSupport ⇑f →
          (∀ (x : EuclideanSpace ℝ (Fin d)), f x = φ x • EuclideanSpace.single i 1) →
            (∫ᵛ (x : EuclideanSpace ℝ (Fin d)), φ x ∂•D).ofLp i = L f
```

**Proof record:** [[Vector-Riesz-Representation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

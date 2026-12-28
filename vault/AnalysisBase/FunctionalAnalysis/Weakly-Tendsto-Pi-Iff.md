---
type: "theorem"
title: "Coordinatewise characterization of weak convergence in a finite product"
summary: "A sequence in a finite product of real normed spaces converges weakly if and only if every coordinate sequence converges weakly."
tags: ["analysis", "functional-analysis", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.weakly_tendsto_pi_iff"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakProduct"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $I$ be a finite index set, let $(X_i)_{i \in I}$ be a family of real normed spaces with continuous duals $X_i'$, let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $\prod_{i \in I} X_i$, and let $z \in \prod_{i \in I} X_i$. Then $f(u_n) \to f(z)$ as $n \to \infty$ for every continuous linear functional $f$ on $\prod_{i \in I} X_i$ if and only if for every $i \in I$ and every $f_i \in X_i'$, $f_i(u_n(i)) \to f_i(z(i))$ as $n \to \infty$.

## Why it matters

It extends [[Weakly-Tendsto-Prod-Iff]] to finite families of spaces, such as multi-component fields or coordinate tuples of weak derivatives.

## Proof idea

Compose functionals $f_i \in X_i'$ with the continuous coordinate projections to obtain coordinatewise convergence. Conversely, decompose any $f$ on $\prod_{i \in I} X_i$ as the finite sum $f(v) = \sum_{i \in I} (f \circ \iota_i)(v(i))$ using the canonical coordinate inclusions $\iota_i$.

## Fidelity

This result is standard and new to this project with no single source. In Lean, finiteness is `[Fintype ι]`, the product `∀ i, X i` carries the $\sup$-norm (`Pi.normedAddCommGroup`), and when $I$ is empty both sides of the equivalence hold vacuously (`StrongDual` on the zero space consists only of the zero map). Completeness is not assumed.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakProduct`

**Lean:** `AnalysisBase.FunctionalAnalysis.weakly_tendsto_pi_iff`, in `AnalysisBase.FunctionalAnalysis.WeakProduct`

```lean
AnalysisBase.FunctionalAnalysis.weakly_tendsto_pi_iff.{u_1, u_2} {ι : Type u_1} [Fintype ι]
  {X : ι → Type u_2} [(i : ι) → NormedAddCommGroup (X i)] [(i : ι) → NormedSpace ℝ (X i)]
  {u : ℕ → (i : ι) → X i} {z : (i : ι) → X i} :
  (∀ (f : StrongDual ℝ ((i : ι) → X i)),
      Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f z))) ↔
    ∀ (i : ι) (fi : StrongDual ℝ (X i)),
      Filter.Tendsto (fun n => fi (u n i)) Filter.atTop (nhds (fi (z i)))
```

**Proof record:** [[Weakly-Tendsto-Pi-Iff.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

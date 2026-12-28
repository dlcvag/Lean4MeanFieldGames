---
type: "theorem"
title: "Eberlein–Šmulian reflexivity criterion"
summary: "A real Banach space in which every bounded sequence admits a weakly convergent subsequence is reflexive."
tags: ["analysis", "functional-analysis", "reflexivity", "weak-topology"]
aliases: ["Eberlein–Šmulian theorem"]
lean: ["AnalysisBase.FunctionalAnalysis.reflexive_of_forall_bounded_exists_subseq_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.EberleinSmulian"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space such that for every bounded sequence $(u_n)_{n \in \mathbb{N}}$ in $E$, there exist $x \in E$ and a strictly increasing sequence of indices $\varphi : \mathbb{N} \to \mathbb{N}$ such that
$$
\lim_{n \to \infty} f(u_{\varphi(n)}) = f(x) \qquad \text{for every } f \in E^*.
$$
Then $E$ is reflexive: the canonical evaluation map from $E$ into its strong bidual $E^{**}$ is surjective.

## Why it matters

This is the converse to sequential weak compactness of bounded sets in reflexive Banach spaces, completing the characterization of reflexivity via weak sequential compactness of the closed unit ball.

## Proof idea

By scaling, it suffices to show that every $\xi \in E^{**}$ with $\lVert \xi \rVert \le 1$ lies in the image of the canonical evaluation map $J : E \to E^{**}$. Following Whitley's elementary proof (Brezis, Problem 10, pp. 448–450), construct inductively a bounded sequence $(u_n)$ in the closed unit ball of $E$ and finite sets $F_n \subset E^*$ such that the weak-* neighborhood of $\xi$ determined by $F_n$ contains $J(u_n)$ and $F_{n+1}$ norms the finite-dimensional span of $\{J(u_0), \dots, J(u_n), \xi\}$. Extracting a weakly convergent subsequence $u_{\varphi(n)} \rightharpoonup x$ and passing to the limit shows that $J(x) = \xi$.

## Fidelity

This formalizes Brezis (2011), Chapter 3, Section 3.5, Theorem 3.19 (*Eberlein–Šmulian*), printed p. 70 (proved via Whitley's argument in Problem 10, pp. 448–450 and 531). Reflexivity is expressed as `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)`, and weak convergence of the subsequence is expressed as pointwise convergence against all `f : StrongDual ℝ E`, which is equivalent to convergence in `WeakSpace ℝ E`.

Vacuity check: the hypotheses are satisfiable (e.g., $E = \mathbb{R}$, where every bounded sequence has a convergent subsequence by Bolzano–Weierstrass). No derivatives, integrals, or divisions appear in the signature, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.EberleinSmulian`

**Lean:** `AnalysisBase.FunctionalAnalysis.reflexive_of_forall_bounded_exists_subseq_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.EberleinSmulian`

```lean
AnalysisBase.FunctionalAnalysis.reflexive_of_forall_bounded_exists_subseq_weakly_tendsto.{u_1}
  {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (hseq :
    ∀ (u : ℕ → E),
      Bornology.IsBounded (Set.range u) →
        ∃ x φ,
          StrictMono φ ∧
            ∀ (f : StrongDual ℝ E),
              Filter.Tendsto (fun n => f (u (φ n))) Filter.atTop (nhds (f x))) :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ E)
```

**Proof record:** [[Eberlein-Smulian-Reflexive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

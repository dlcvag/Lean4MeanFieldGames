---
type: "theorem"
title: "Reflexivity, Weak Sequential Completeness, and Weak Sequential Compactness in Hilbert Spaces"
summary: "Every Hilbert space is reflexive and weakly sequentially complete, and a subset is weakly sequentially compact if and only if it is bounded and weakly sequentially closed."
tags: ["functional-analysis", "hilbert-space", "reflexivity", "weak-compactness"]
aliases: ["Hilbert-Reflexive-Weakly-SeqCompact", "Friedman Corollary 6.2.6"]
lean: ["AnalysisBase.FunctionalAnalysis.hilbert_reflexive_and_weakly_seqCompact_iff"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SeparableHilbert"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a Hilbert space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. Then:

1. $H$ is reflexive: the canonical evaluation embedding $H \to H^{\star\star}$ is surjective.
2. $H$ is weakly sequentially complete: for every sequence $(u_n)_{n \in \mathbb{N}}$ in $H$ such that $(f(u_n))_{n \in \mathbb{N}}$ is Cauchy in $\mathbb{K}$ for every continuous linear functional $f \in H^\star$, there exists $x \in H$ such that $f(u_n) \to f(x)$ as $n \to \infty$ for every $f \in H^\star$.
3. For every subset $K \subseteq H$, $K$ is weakly sequentially compact (every sequence $(u_n)$ in $K$ has a strictly increasing subsequence $(u_{\varphi(n)})$ and an element $x \in K$ with $f(u_{\varphi(n)}) \to f(x)$ for every $f \in H^\star$) if and only if $K$ is norm-bounded and weakly sequentially closed (whenever $(u_n)$ is a sequence in $K$ and $x \in H$ satisfies $f(u_n) \to f(x)$ for every $f \in H^\star$, we have $x \in K$).

## Why it matters

Weak sequential compactness of bounded closed sets in Hilbert spaces is the standard compactness mechanism behind direct methods in the calculus of variations, elliptic PDE, and variational formulations of mean field games.

## Proof idea

Reflexivity follows directly from the Fréchet–Riesz isomorphism $\sigma : H \to H^\star$ by mapping $\Phi \in H^{\star\star}$ to $\sigma^{-1}(\overline{\Phi \circ \sigma})$. Weak sequential completeness follows from the uniform boundedness principle applied to the canonical images of $(u_n)$ in $H^{\star\star}$, followed by reflexivity. For the compactness equivalence, weak sequential compactness implies boundedness by the uniform boundedness principle and weak sequential closedness by uniqueness of weak limits; conversely, boundedness yields a weakly convergent subsequence (over $\mathbb{R}$, hence over $\mathbb{K}$ by splitting into real and imaginary parts), and weak sequential closedness keeps the limit in $K$.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 6, Section 6.2, Corollary 6.2.6, printed p. 207 (specializing Theorems 4.10.8 and 4.10.9, printed pp. 162–163, with Definition 4.10.2, printed p. 161).
- **Differences:** Friedman states Chapter 6 over $\mathbb{C}$ while noting in Definition 6.1.1 (p. 201) that Sections 6.1–6.4 extend to $\mathbb{R}$; the Lean theorem covers both uniformly via `[RCLike 𝕜]`. Weak completeness, weak closedness, and weak compactness of subsets are formalized explicitly in sequential form using `StrongDual 𝕜 H`, matching Friedman's sequential definitions in Section 4.10.
- **Vacuity check:** No vacuous hypotheses or degenerate conventions; `H` is any Hilbert space over `ℝ` or `ℂ`, including `{0}`, and the characterization holds for every `K : Set H`, including `∅`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SeparableHilbert`

**Lean:** `AnalysisBase.FunctionalAnalysis.hilbert_reflexive_and_weakly_seqCompact_iff`, in `AnalysisBase.FunctionalAnalysis.SeparableHilbert`

```lean
AnalysisBase.FunctionalAnalysis.hilbert_reflexive_and_weakly_seqCompact_iff.{u_1, u_2}
  {𝕜 : Type u_1} [RCLike 𝕜] {H : Type u_2} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual 𝕜 H) ∧
    (∀ (u : ℕ → H),
        (∀ (f : StrongDual 𝕜 H), CauchySeq fun n => f (u n)) →
          ∃ x,
            ∀ (f : StrongDual 𝕜 H), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) ∧
      ∀ (K : Set H),
        (∀ (u : ℕ → H),
            (∀ (n : ℕ), u n ∈ K) →
              ∃ x ∈ K,
                ∃ φ,
                  StrictMono φ ∧
                    ∀ (f : StrongDual 𝕜 H),
                      Filter.Tendsto (fun n => f (u (φ n))) Filter.atTop (nhds (f x))) ↔
          Bornology.IsBounded K ∧
            ∀ (u : ℕ → H) (x : H),
              (∀ (n : ℕ), u n ∈ K) →
                (∀ (f : StrongDual 𝕜 H),
                    Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) →
                  x ∈ K
```

**Proof record:** [[Hilbert-Reflexive-Weakly-SeqCompact.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

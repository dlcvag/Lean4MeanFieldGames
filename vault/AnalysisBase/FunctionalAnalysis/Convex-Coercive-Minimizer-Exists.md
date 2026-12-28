---
type: "theorem"
title: "Existence of a Minimizer for Coercive Lower Semicontinuous Convex Functionals"
summary: "A proper, convex, lower semicontinuous, coercive extended-real functional on a closed convex subset of a reflexive real Banach space attains its minimum."
tags: ["analysis", "functional-analysis", "convex", "optimization", "reflexivity"]
aliases: ["Brezis Corollary 3.23", "Direct Method in Reflexive Spaces"]
lean: ["AnalysisBase.FunctionalAnalysis.convex_coercive_minimizer_exists"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Kakutani"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a reflexive real Banach space, let $A \subseteq E$ be a closed convex subset, and let $\varphi : E \to [-\infty, +\infty]$ be an extended-real function satisfying:
- the epigraph $\{(x, r) \in E \times \mathbb{R} \mid x \in A \text{ and } \varphi(x) \le r\}$ is convex;
- $\varphi$ is lower semicontinuous on $A$;
- $\varphi(x) \ne -\infty$ for all $x \in A$, and there exists $a \in A$ with $\varphi(a) \ne +\infty$;
- $\varphi$ is coercive on $A$: $\varphi(x) \to +\infty$ along the filter $\mathcal{P}(A) \sqcap \operatorname{cobounded}(E)$ (i.e., as $\|x\| \to \infty$ with $x \in A$).

Then there exists $x_0 \in A$ minimizing $\varphi$ on $A$, i.e., $\varphi(x_0) \le \varphi(x)$ for all $x \in A$.

## Why it matters

This is the abstract direct method of the calculus of variations in reflexive Banach spaces, guaranteeing existence of minimizers for convex variational problems and weak solutions of monotone PDEs.

## Proof idea

Pick $a \in A$ with $\varphi(a) = r_0 \in \mathbb{R}$ and consider the nonempty sublevel set $K = \{x \in A \mid \varphi(x) \le r_0\}$. Lower semicontinuity and convexity of the epigraph make $K$ closed and convex, while coercivity makes $K$ bounded; hence $K$ is weakly compact by reflexivity. Since every sublevel set $\{x \in K \mid \varphi(x) \le b\}$ is closed and convex, it is weakly closed, so $\varphi$ is weakly lower semicontinuous on the weakly compact set $K$ and attains its minimum there (and hence on all of $A$).

## Fidelity

This is Brezis (2011), Corollary 3.23, printed p. 71. Writing coercivity as `Tendsto φ (Filter.principal A ⊓ Bornology.cobounded E) (𝓝 ⊤)` automatically covers both bounded $A$ (where the filter is `⊥`) and unbounded $A$. Vacuity check: satisfied by $\varphi(x) = \|x\|^2$ on $A = E = \mathbb{R}$; no `fderiv`, integrals, or division appear.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Kakutani`

**Lean:** `AnalysisBase.FunctionalAnalysis.convex_coercive_minimizer_exists`, in `AnalysisBase.FunctionalAnalysis.Kakutani`

```lean
AnalysisBase.FunctionalAnalysis.convex_coercive_minimizer_exists.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (hE : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ E)) {A : Set E}
  (hA_closed : IsClosed A) (hA_conv : Convex ℝ A) {φ : E → EReal}
  (hφ_conv : Convex ℝ {p | p.1 ∈ A ∧ φ p.1 ≤ ↑p.2}) (hφ_lsc : LowerSemicontinuousOn φ A)
  (hφ_bot : ∀ x ∈ A, φ x ≠ ⊥) (hφ_proper : ∃ a ∈ A, φ a ≠ ⊤)
  (hφ_coerc : Filter.Tendsto φ (Filter.principal A ⊓ Bornology.cobounded E) (nhds ⊤)) :
  ∃ x₀ ∈ A, IsMinOn φ A x₀
```

**Proof record:** [[Convex-Coercive-Minimizer-Exists.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

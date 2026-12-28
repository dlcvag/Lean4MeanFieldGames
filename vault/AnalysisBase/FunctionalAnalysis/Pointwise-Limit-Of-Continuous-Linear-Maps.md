---
type: "theorem"
title: "Pointwise Limit of Continuous Linear Maps"
summary: "If a sequence of continuous linear operators on a real Banach space converges pointwise, it is uniformly bounded and its limit is a continuous linear operator whose norm is bounded by the liminf of the norms."
tags: ["analysis", "functional-analysis", "banach-spaces", "banach-steinhaus"]
aliases: ["Brezis Corollary 2.3"]
lean: ["AnalysisBase.FunctionalAnalysis.exists_continuousLinearMap_of_tendsto_pointwise"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space, let $F$ be a real normed space, and let $(T_n)_{n \in \mathbb{N}}$ be a sequence of continuous linear operators in $\mathcal{L}(E, F)$. Assume there exists $T_0 : E \to F$ such that $T_n x \to T_0 x$ in $F$ as $n \to \infty$ for every $x \in E$. Then:
- the sequence $(T_n)_{n \in \mathbb{N}}$ is bounded in $\mathcal{L}(E, F)$;
- there exists a continuous linear operator $T' \in \mathcal{L}(E, F)$ such that $T' x = T_0 x$ for all $x \in E$ and $\|T'\|_{\mathcal{L}(E, F)} \le \liminf_{n \to \infty} \|T_n\|_{\mathcal{L}(E, F)}$.

## Why it matters

This corollary of Banach–Steinhaus guarantees that pointwise limits of bounded linear operators on a Banach space stay bounded and linear without requiring uniform convergence.

## Proof idea

Pointwise convergence implies pointwise boundedness of $(\|T_n x\|)$, so Banach–Steinhaus yields a uniform operator-norm bound. Linearity of $T_0$ follows from uniqueness of limits, and taking the limit inferior in $\|T_n x\| \le \|T_n\| \|x\|$ gives $\|T_0 x\| \le (\liminf_n \|T_n\|)\|x\|$, proving continuity and the norm bound.

## Fidelity

This is Brezis (2011), Corollary 2.3, printed p. 33. Since the pointwise limit function `T₀` is given as an explicit input, completeness of the codomain $F$ is not needed and is omitted. Uniform boundedness is `Bornology.IsBounded (Set.range T)`. Vacuity check: holds for any pointwise convergent sequence of bounded linear operators on a real Banach space, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_continuousLinearMap_of_tendsto_pointwise`, in `AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`

```lean
AnalysisBase.FunctionalAnalysis.exists_continuousLinearMap_of_tendsto_pointwise.{u_1, u_2}
  {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℕ → E →L[ℝ] F) (T₀ : E → F)
  (hT : ∀ (x : E), Filter.Tendsto (fun n => (T n) x) Filter.atTop (nhds (T₀ x))) :
  Bornology.IsBounded (Set.range T) ∧
    ∃ T', (∀ (x : E), T' x = T₀ x) ∧ ‖T'‖ ≤ Filter.liminf (fun n => ‖T n‖) Filter.atTop
```

**Proof record:** [[Pointwise-Limit-Of-Continuous-Linear-Maps.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

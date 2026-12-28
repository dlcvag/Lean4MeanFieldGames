---
type: "definition"
title: "Strong topological dual space"
summary: "Type of continuous linear functionals; over a normed field it carries the strong topology, of uniform convergence on von Neumann bounded sets, which for a seminormed space over a nontrivially normed field is the operator-norm topology."
tags: ["analysis", "functional-analysis", "lp"]
aliases: []
lean: ["StrongDual"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $R$ be a semiring with a topology, and let $M$ be an additive commutative monoid with an $R$-module structure and a topology. The strong dual $M'$ (*StrongDual* $R\; M$) is the type $M \to_{L[R]} R$ of continuous $R$-linear functionals $\varphi : M \to R$. At this generality it is only a type: no continuity of the operations of $R$ or $M$ is assumed, and no topology on $M'$ is given.

**The strong topology.** When $R$ is a normed field and $M$ is an additive commutative group (still with an $R$-module structure and any topology), $M'$ carries the topology of uniform convergence on bounded subsets of $M$: a subset $S \subseteq M$ is bounded (von Neumann bounded) if every neighbourhood of $0$ in $M$ absorbs it, that is, $S \subseteq a V$ for every scalar $a$ of large enough norm. A basis of neighbourhoods of $0$ in $M'$ is formed by the sets $\{\varphi : \varphi(S) \subseteq V\}$, with $S \subseteq M$ bounded and $V$ a neighbourhood of $0$ in $R$. This needs no continuity of the operations of $M$, and it makes $M'$ a topological additive group.

**The normed case.** When moreover $R$ is a nontrivially normed field (there is a scalar of norm different from $0$ and $1$) and $M$ is a seminormed $R$-space, $M'$ is a normed space under the operator norm
$$
\|\varphi\|_{M'} = \inf\{\, c \ge 0 : \|\varphi(x)\|_R \le c\,\|x\|_M \text{ for all } x \in M \,\},
$$
and the topology of this norm is the strong topology above. If $R$ is also complete (for example $\mathbb{R}$ or $\mathbb{C}$), $M'$ is a Banach space; $M$ need not be complete. When $R$ is $\mathbb{R}$ or $\mathbb{C}$, $\|\varphi\|_{M'} = \sup_{\|x\|_M \le 1} \|\varphi(x)\|_R$. Over other fields the two can differ: over the $2$-adic numbers, with a rescaled norm on $M$, the supremum over the unit ball can be smaller than the operator norm.

## Why it matters

Used in [[Lp-Duality-Finite-Measure]], [[Lp-Duality-Sigma-Finite]], [[Lp-Reflexive]], [[Lp-Reflexive-Sigma-Finite]], [[Lp-Weak-Sequential-Compactness]], and [[Lp-Dual-Separable]] to represent continuous linear functionals on $L^p(\mu)$ and to formulate weak convergence and reflexivity.

## Behaviour

- Defined as a type abbreviation `abbrev StrongDual R M := M →L[R] R`, so any continuous linear functional $\varphi : M \to_{L[R]} R$ is definitionally an element of `StrongDual R M`.
- Contrast with `WeakDual R M`, which has the same underlying elements $M \to_{L[R]} R$ but carries the weak-$*$ (pointwise convergence) topology instead of the strong topology (which is the operator-norm topology when $M$ is a seminormed space over a nontrivially normed field, and need not come from any norm otherwise, as for $M = \mathbb{R}^{\mathbb{N}}$ with the product topology).

## Fidelity

1. Mathlib, `Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean`: `StrongDual R M` is the abbreviation `M →L[R] R`, with the minimal hypotheses of the Statement's first paragraph. Its docstring describes the strong topology, but the abbreviation does not supply it.
2. The strong topology is the instance `ContinuousLinearMap.topologicalSpace` of `Mathlib/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean`, the topology of uniform convergence on the family `{S | IsVonNBounded R S}`. Its hypotheses are those of the Statement's second paragraph: `NormedField R`, `AddCommGroup M`, `Module R M`, `TopologicalSpace M`, and a topological additive group as codomain, which $R$ is. Over a general topological semiring Mathlib gives no topology on $M'$, and none is claimed here.
3. The operator norm is `ContinuousLinearMap.opNorm` of `Mathlib/Analysis/Normed/Operator/Basic.lean`, defined as the infimum of the bounds, under `NontriviallyNormedField R` and a seminormed $M$. Mathlib builds the normed structure so that its uniformity is the uniformity of bounded convergence (`uniformity_eq_seminorm` there), so the two topologies agree. Completeness is `ContinuousLinearMap.instCompleteSpace`, which needs a complete codomain and not a complete $M$.
4. For a normed space over $\mathbb{R}$ or $\mathbb{C}$, this is the usual normed dual $M^*$ with the operator-norm topology.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `StrongDual`, in `Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic`

```lean
StrongDual.{u_1, u_2} (R : Type u_1) [Semiring R] [TopologicalSpace R] (M : Type u_2)
  [TopologicalSpace M] [AddCommMonoid M] [Module R M] : Type (max u_1 u_2)
```

## Lean dependencies

None with notes.
<!-- generated:end -->

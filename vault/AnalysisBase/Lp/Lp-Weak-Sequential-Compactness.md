---
type: "theorem"
title: "Weak sequential compactness of Lp"
summary: "On a separable finite measure space, bounded sequences in Lp have weakly convergent subsequences for 1 < p < infinity."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp"]
challenge: "Challenges.AnalysisBase.Lp.Reflexive"
task: "REFLEXIVE-LP-WEAK-SEQ"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Call a finite measure space $(\Omega, \mu)$ **separable** if there is a countable family of measurable sets such that every measurable set $S$ and every $\varepsilon > 0$ admit a member $T$ of the family with $\mu(S \mathbin{\triangle} T) < \varepsilon$. Let $(\Omega, \mu)$ be a separable finite measure space, let $1 < p < \infty$, and let $(u_n)$ be a bounded sequence in the real space $L^p(\mu)$. Then there are $u \in L^p(\mu)$ and a subsequence $(u_{n_k})$ with $f(u_{n_k}) \to f(u)$ for every $f$ in the dual of $L^p(\mu)$.

## Why it matters

It's the form used in limit passages on the torus and on cylinders.

## Proof idea

Combine [[Lp-Reflexive]], [[Lp-Dual-Separable]] and [[Weak-Sequential-Compactness]].

## Fidelity

Separability is Mathlib's `IsSeparable`, as defined in the Statement. It's weaker than the definition in Brezis (2011), printed p. 98, which asks for a countably generated $\sigma$-algebra: completed Lebesgue measure on $[0,1]$ satisfies this one and not Brezis's. So this is a slight generalization of his setting. This is the finite-measure, separable-measure corollary of Brezis, Theorems 3.18 and 4.10, whose general form needs neither restriction. Weak convergence is against every element of the dual. By [[Lp-Duality-Finite-Measure]], that means against every function in the conjugate space, which is how applications use it. This is for real values and finite measure, and the target table in plan.md also asks for $\mathbb{R}^d$ and the torus: the torus is a finite measure space, and $\mathbb{R}^d$ waits for duality on $\sigma$-finite measures. The theorem fails at $p = \infty$ for the weak topology $\sigma(L^\infty, (L^\infty)^*)$ (Brezis 2011, §3.5, Theorem 3.18, printed p. 69, and §4.3.C, printed pp. 101–102; weak-* sequential compactness against $L^1$ is instead covered by [[Linfty-Weak-Star-Compactness]]): on $[0, 1]$ with Lebesgue measure, the Rademacher sequence $r_n(x) = \operatorname{sign}(\sin(2^n \pi x))$ is bounded in $L^\infty([0, 1])$ and satisfies $\Vert \sum_k c_k r_k\Vert_\infty = \sum_k |c_k|$, so for any subsequence $(r_{n_k})$ Hahn–Banach yields $f \in (L^\infty([0, 1]))^*$ with $f(r_{n_k}) = (-1)^k$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 3.18, p. 69] restricted: Brezis proves it for every bounded sequence in any reflexive Banach space $E$ and weak convergence in $\sigma(E, E')$; this note takes $E = L^p(\mu)$, reflexive by his Theorem 4.10 (p. 95), on a finite separable measure space, with real scalars, and states convergence against every element of the dual. Anchor: "is a reflexive Banach space".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Reflexive`

**Lean:** `AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp`, in `AnalysisBase.Lp.Reflexive`

```lean
AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsSeparable μ]
  {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → ↥(MeasureTheory.Lp ℝ p μ)}
  (hu : Bornology.IsBounded (Set.range u)) :
  ∃ x φ,
    StrictMono φ ∧
      ∀ (f : StrongDual ℝ ↥(MeasureTheory.Lp ℝ p μ)),
        Filter.Tendsto (fun n => f (u (φ n))) Filter.atTop (nhds (f x))
```

**Proof record:** [[Lp-Weak-Sequential-Compactness.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

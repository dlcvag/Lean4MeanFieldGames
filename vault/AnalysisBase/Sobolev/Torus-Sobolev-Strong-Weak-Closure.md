---
type: "theorem"
title: "Closure of the torus Sobolev graph under strong and weak limits"
summary: "If values converge strongly and gradients weakly in Lp, the limits are the value and gradient of a torus Sobolev function, for every 1 <= p <= infinity."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_exists_of_strong_weak_limit"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusRellich"
task: "TORUS-SOBOLEV-STRONG-WEAK-CLOSURE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and $1\le p\le\infty$. Let $(u_n)$ be a sequence in the [[Torus-Sobolev-Space]] $W^{1,p}(\mathbb T^d)$, let $f\in L^p(\mathbb T^d)$ and $g_1,\dots,g_d\in L^p(\mathbb T^d)$, with normalized Haar measure from [[Torus-Measure]]. Suppose the values $u_n$ converge to $f$ in $L^p$, and that for every $i$ and every continuous linear functional $F$ on $L^p(\mathbb T^d)$, $F(\partial_iu_n)\to F(g_i)$. Then there is $v\in W^{1,p}(\mathbb T^d)$ with value $f$ and $\partial_iv=g_i$ for every $i$.

## Why it matters

It identifies limits of approximating sequences as Sobolev functions, without boundedness or reflexivity, and so serves also at $p=1$ and $p=\infty$ once weak gradient convergence is known by other means.

## Proof idea

For each periodic test function, the weak derivative identity for $u_n$ is a pairing of the value with one test and of $\partial_iu_n$ with another. Integration against a bounded test is a continuous linear functional on $L^p$, so both sides pass to the limit and give the identity for $(f,g_i)$.

## Fidelity

Periodic adaptation of Brezis, Proposition 9.1, p. 264, which refers to the weak-derivative graph argument of Proposition 8.1, proof (a), pp. 203–204. The strong–weak form, with no boundedness hypothesis, is a variant of that argument. Weak convergence is tested against every element of the dual of $L^p$, including at $p=\infty$, where this is a strong hypothesis.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusRellich`

**Lean:** `AnalysisBase.Sobolev.torus_exists_of_strong_weak_limit`, in `AnalysisBase.Sobolev.TorusRellich`

```lean
AnalysisBase.Sobolev.torus_exists_of_strong_weak_limit {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  {u : ℕ → ↥(AnalysisBase.Sobolev.Torus.W1p d p)}
  {f : ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Domains.torusMeasure d))}
  {g : Fin d → ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Domains.torusMeasure d))}
  (hf : Filter.Tendsto (fun n => AnalysisBase.Sobolev.Torus.value (u n)) Filter.atTop (nhds f))
  (hg :
    ∀ (i : Fin d) (F : StrongDual ℝ ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Domains.torusMeasure d))),
      Filter.Tendsto (fun n => F ((AnalysisBase.Sobolev.Torus.gradient i) (u n))) Filter.atTop
        (nhds (F (g i)))) :
  ∃ v,
    AnalysisBase.Sobolev.Torus.value v = f ∧
      ∀ (i : Fin d), (AnalysisBase.Sobolev.Torus.gradient i) v = g i
```

**Proof record:** [[Torus-Sobolev-Strong-Weak-Closure.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->

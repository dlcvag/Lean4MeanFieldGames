---
type: "theorem"
title: "Weak limits preserve torus weak derivatives"
summary: "If function and gradient classes satisfying the weak-derivative equations converge weakly in Lp along a nontrivial filter, the limits satisfy the same equations."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_weak_limit"]
challenge: "Challenges.AnalysisBase.Sobolev.Torus"
task: "TORUS-SOBOLEV-WEAK-LIMIT-CLOSURE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\ge 0$ and $1\le p\le\infty$. Let $(f_n,g_n)_{n\in\iota}$ be pairs in
$L^p(\mathbb T^d)\times L^p(\mathbb T^d)^d$, the ambient space of the [[Torus-Sobolev-Space|Sobolev space]] over
[[Torus-Measure|normalized Haar measure]], with $D_if_n=g_{n,i}$ in the sense of
[[Torus-Weak-Derivative]] for every $n$ and
$i$, and let $(f,g)$ be another such pair. Suppose that along a nontrivial filter, 
$F(f_n)\to F(f)$ and $F(g_{n,i})\to F(g_i)$ for every continuous linear functional $F$ on $L^p$ and every
$i$. Then $D_if=g_i$ weakly for every $i$.

## Why it matters

This is the closure step used whenever weak limits of Sobolev sequences are taken, for
example after [[Torus-Sobolev-Weak-Subsequence]]. It needs no boundedness or reflexivity.

## Proof idea

By [[Torus-Sobolev-Graph-Characterization]], each weak equation says that a continuous
linear functional of $(f,g)$ vanishes. Each such functional is a sum of continuous functionals
on $L^p$ applied to the components, so it passes to the limit.

## Fidelity

Local filter-strengthened periodic closed-graph argument. Compare Brezis, §9.1, Remark
4(i), p. 264 (strong graph closure) and Theorem 3.7, p. 60 (closed convex sets are weakly
closed). These are background, not the displayed theorem. At $p=\infty$ the hypothesis is
convergence in the full weak topology, not weak-star convergence.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Torus`

**Lean:** `AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_weak_limit`, in `AnalysisBase.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_weak_limit.{u_1} {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  {ι : Type u_1} {l : Filter ι} [l.NeBot] {u : ι → AnalysisBase.Sobolev.Torus.Ambient d p}
  {v : AnalysisBase.Sobolev.Torus.Ambient d p}
  (hu : ∀ (n : ι) (i : Fin d), AnalysisBase.Domains.HasWeakDeriv i ↑↑(u n).1 ↑↑((u n).2 i))
  (hf :
    ∀ (F : StrongDual ℝ ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Domains.torusMeasure d))),
      Filter.Tendsto (fun n => F (u n).1) l (nhds (F v.1)))
  (hg :
    ∀ (i : Fin d) (F : StrongDual ℝ ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Domains.torusMeasure d))),
      Filter.Tendsto (fun n => F ((u n).2 i)) l (nhds (F (v.2 i))))
  (i : Fin d) : AnalysisBase.Domains.HasWeakDeriv i ↑↑v.1 ↑↑(v.2 i)
```

**Proof record:** [[Torus-Sobolev-Weak-Limit-Closure.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
- [[Torus-Weak-Derivative]]
<!-- generated:end -->

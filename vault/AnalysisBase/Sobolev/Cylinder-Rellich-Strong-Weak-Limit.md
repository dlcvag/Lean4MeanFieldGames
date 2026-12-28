---
type: "theorem"
title: "Strong value and weak Sobolev limits on cylinders"
summary: "For 1 < p < infinity, one subsequence of a bounded cylinder Sobolev sequence converges weakly in the graph and strongly on values to the same limit."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_rellich_strong_weak_limit"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderRellich"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$ with $T>0$, and $1 < p < \infty$.
On $Q=(0,T)\times\mathbb T^d$, use the measure
$$
\mu_{d,T}=(\mathcal L^1\!\restriction(0,T))\otimes m_{\mathbb T^d}
$$
from [[Cylinder-Measure]], where $m_{\mathbb T^d}$ is Haar probability measure.
Let $G=W^{1,p}(Q)$ be the real [[Cylinder-Sobolev-Space|cylinder Sobolev graph]],
with its inherited finite-product maximum norm, and let
$V:G\to L^p(Q,\mu_{d,T})$ be its value projection.

For every sequence $(u_n)_{n\in\mathbb N}$ in $G$ whose range is bounded in the graph norm,
there exist $v\in G$ and a strictly increasing map $\varphi:\mathbb N\to\mathbb N$ such that
$$
\lim_{n\to\infty}\bigl\|V(u_{\varphi(n)})-V(v)\bigr\|_{L^p(Q,\mu_{d,T})}=0
$$
and, for every continuous real linear functional $F:G\to\mathbb R$,
$$
\lim_{n\to\infty}F(u_{\varphi(n)})=F(v).
$$
Thus the same subsequence converges strongly on values in $L^p$ and weakly in the Sobolev graph.

## Why it matters

The common Sobolev limit retains the weak time and spatial derivatives while its value is
the strong $L^p$ limit. Composing a continuous linear functional on $L^p$ with each derivative
projection gives weak $L^p$ convergence of the corresponding derivative along this subsequence.
This combination is useful for preserving weak equations while passing to nonlinear value terms.

## Proof idea

Reflexivity of the cylinder Sobolev graph, together with separability of its dual, gives a
weakly convergent subsequence with limit $v$. Compactness of the values, as used in
[[Cylinder-Rellich-Subsequence]], gives a further subsequence with a strong $L^p$ limit $f$.
For every continuous linear functional on $L^p$, its composition with the value map has weak
limit equal to its value at $V(v)$, while strong convergence gives its value at $f$.
Uniqueness of scalar limits and separation by the continuous dual imply $f=V(v)$.
Composing the two strictly increasing maps preserves the weak convergence and supplies the
single subsequence in the conclusion.

## Fidelity

The compactness input is the periodic-cylinder adaptation of Evans, *Partial Differential
Equations*, second edition, §5.7, Theorem 1, printed p. 286 and the remark on printed p. 289,
and Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
Theorem 9.16, printed pp. 285–286. The weak compactness input is Brezis, Theorem 3.18,
printed p. 69, or Evans, Appendix D.4, Theorem 3, printed p. 723 in the second edition,
together with the Sobolev reflexivity in Brezis, Proposition 9.1, printed p. 264.
The simultaneous conclusion combines these results; it is not a verbatim statement of one
of the cited theorems.

The sources use bounded Euclidean domains with $C^1$ boundary for compact embedding. The
formal domain is the periodic cylinder, with real almost-everywhere value and derivative
classes, unnormalized time measure, spatial Haar probability measure, and the maximum graph
norm rather than a sum norm. It allows $d=0$ and imposes no boundary or trace condition.
Only the same-exponent strong $L^p$ conclusion is formalized. The separate Lean assumption
$1\le p$ supplies the normed graph structure and follows mathematically from $1 < p$.

Weak convergence is tested against every continuous real linear functional on the entire
graph; it is neither strong graph convergence nor weak-* convergence. At $p=1$, ramps
converging in $L^1$ to an interior time step show why a Sobolev limit cannot generally be
required. The $p=\infty$ value-compactness endpoint discussed in [[Cylinder-Rellich-Subsequence]]
does not by itself give this full weak graph conclusion. For example, take $T=1$ and
$u_n(t,x)=\int_0^t r_n(s)\,ds$, where $r_n$ are the dyadic Rademacher functions. The values
converge uniformly to zero and the $W^{1,\infty}$ norms are bounded, but the time derivatives
$r_n$ have no weakly convergent subsequence in $L^\infty$. Indeed, their finite linear
combinations satisfy $\|\sum_n a_n r_n\|_\infty=\sum_n|a_n|$, so Hahn–Banach supplies a
continuous linear functional taking alternating values on any chosen subsequence.
Both endpoint issues already occur for time-dependent functions when $d=0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderRellich`

**Lean:** `AnalysisBase.Sobolev.cylinder_rellich_strong_weak_limit`, in `AnalysisBase.Sobolev.CylinderRellich`

```lean
AnalysisBase.Sobolev.cylinder_rellich_strong_weak_limit {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ENNReal}
  [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
  {u : ℕ → AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p}
  (hu : Bornology.IsBounded (Set.range u)) :
  ∃ v φ,
    StrictMono φ ∧
      Filter.Tendsto (fun n => (AnalysisBase.Sobolev.Cylinder.valueMap d T p) (u (φ n)))
          Filter.atTop (nhds ((AnalysisBase.Sobolev.Cylinder.valueMap d T p) v)) ∧
        ∀ (F : StrongDual ℝ (AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p)),
          Filter.Tendsto (fun n => F (u (φ n))) Filter.atTop (nhds (F v))
```

**Proof record:** [[Cylinder-Rellich-Strong-Weak-Limit.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
<!-- generated:end -->

---
type: "theorem"
title: "Strong value and weak gradient subsequences on the torus"
summary: "For 1 < p < infinity, a bounded sequence in W^{1,p} of the torus has a subsequence converging strongly in value and weakly in every gradient coordinate to a Sobolev limit."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_rellich_subsequence_weak_gradient"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusRellich"
task: "TORUS-RELLICH-STRONG-VALUE-WEAK-GRADIENT-SUBSEQUENCE"
sources: ["brezisFunctionalAnalysisSobolev2010", "evansPartialDifferentialEquations2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and $1< p<\infty$. If $(u_n)$ is a bounded sequence in the [[Torus-Sobolev-Space]] $W^{1,p}(\mathbb T^d)$, then there are $v\in W^{1,p}(\mathbb T^d)$ and a strictly increasing $\varphi:\mathbb N\to\mathbb N$ such that the values $u_{\varphi(n)}$ converge to the value of $v$ in $L^p(\mathbb T^d)$, with normalized Haar measure from [[Torus-Measure]], and, for every $i$ and every continuous linear functional $F$ on $L^p(\mathbb T^d)$,
$$
F(\partial_iu_{\varphi(n)})\to F(\partial_iv).
$$
The same subsequence serves the value and every gradient coordinate.

## Why it matters

Existence proofs by compactness need both strong convergence of values, to pass to the limit in nonlinear terms, and weak convergence of gradients, to keep the limit in $W^{1,p}$.

## Proof idea

Reflexivity of $W^{1,p}(\mathbb T^d)$ for $1<p<\infty$ gives a weakly convergent subsequence, whose projections converge weakly. A further subsequence converges strongly in value by [[Torus-Rellich-Subsequence]], and the strong and weak limits of the values agree.

## Fidelity

Combines Brezis, Proposition 9.1, p. 264 (reflexivity), Theorem 3.18, p. 69 (weakly convergent subsequences), and Theorem 9.16, pp. 285–286, with Evans, §5.7, pp. 286–289, adapted to the torus. The range $1 < p < \infty$ is the reflexive range used for the joint conclusion, although the cited compactness of values alone also holds at both endpoints.

The original task asked for $1\le p<\infty$; the joint conclusion is false at $p=1$ in positive dimension. For $u_n(x)=\min(nx,1)-x$ on $[0,1]$, with $n\ge1$ and extended periodically, $(u_n)$ is bounded in $W^{1,1}$ and converges in $L^1$ to $1-x$, which jumps at the seam. Its derivatives have no weakly convergent subsequence in $L^1$, since such a limit would be the weak derivative of this discontinuous limit.

The endpoint $p=\infty$ is also excluded: $W^{1,\infty}(\mathbb T^d)$ is not reflexive for $d\ge1$, and the weak-gradient conclusion can fail even when the values converge uniformly. On the circle, let $s(x)=\min(x,1-x)$ on $[0,1]$, extended periodically, and set $u_n(x)=2^{-n}s(2^n x)$. Then $\|u_n\|_\infty=2^{-n-1}\to0$, while $r_n=u_n'$ takes values $\pm1$ almost everywhere. Every finite sign pattern of the $r_n$ occurs on a dyadic interval of positive measure, so $\|\sum_k a_k r_{n_k}\|_\infty=\sum_k|a_k|$ for every finite real linear combination. For any subsequence $(r_{n_k})$, the bounded linear functional $\sum_k a_k r_{n_k}\mapsto\sum_k(-1)^k a_k$ on its linear span extends by Hahn–Banach to a continuous linear functional on $L^\infty$. Its values on that subsequence alternate between $1$ and $-1$, ruling out weak convergence. The conclusion tests against the full dual of $L^\infty$; weak-* convergence would be a different assertion.

Both counterexamples extend to every $d\ge1$ by dependence on one coordinate. For $d=0$ the torus is a point and these endpoint obstructions do not occur. The counterexamples are mathematical arguments, not Lean refutations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusRellich`

**Lean:** `AnalysisBase.Sobolev.torus_rellich_subsequence_weak_gradient`, in `AnalysisBase.Sobolev.TorusRellich`

```lean
AnalysisBase.Sobolev.torus_rellich_subsequence_weak_gradient {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → ↥(AnalysisBase.Sobolev.Torus.W1p d p)}
  (hu : Bornology.IsBounded (Set.range u)) :
  ∃ v φ,
    StrictMono φ ∧
      Filter.Tendsto (fun n => AnalysisBase.Sobolev.Torus.value (u (φ n))) Filter.atTop
          (nhds (AnalysisBase.Sobolev.Torus.value v)) ∧
        ∀ (i : Fin d)
          (F : StrongDual ℝ ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Domains.torusMeasure d))),
          Filter.Tendsto (fun n => F ((AnalysisBase.Sobolev.Torus.gradient i) (u (φ n))))
            Filter.atTop (nhds (F ((AnalysisBase.Sobolev.Torus.gradient i) v)))
```

**Proof record:** [[Torus-Rellich-Strong-Value-Weak-Gradient-Subsequence.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->

---
type: "theorem"
title: "Compact embedding of BD into L1"
summary: "On a bounded Lipschitz domain, every BD-bounded sequence has a subsequence converging in L1 to a BD field."
tags: ["analysis", "bounded-variation", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bd_compact_embedding"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationLipschitz"
task: "BD-COMPACT-EMBEDDING"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary, in the sense of [[Lipschitz-Boundary]]. Let $u_k\in BD(\Omega)$ with $\lVert u_k\rVert_{L^1(\Omega)}+\lvert\varepsilon(u_k)\rvert(\Omega)\le C<\infty$ for every $k$, in the sense of [[Bounded-Deformation]]. Then there are a subsequence $u_{k_m}$ and $v\in BD(\Omega)$ with $\lVert u_{k_m}-v\rVert_{L^1(\Omega)}\to0$.

Here $\mathbb R^{n+1}$ is the Euclidean space of [[Bounded-Variation]].

## Why it matters

It is the compactness behind existence for the Hencky plasticity problem and behind [[BD-Poincare-Korn]].

## Proof idea

The proof is direct, in every dimension $n+1$, and uses neither an extension across the boundary nor the trace theorem. It shows that the sequence is totally bounded in $L^1(\Omega)$.

*Cutoff.* If $\chi$ is smooth with compact support in $\Omega$ and $0\le\chi\le1$, then the product rule in the pairing with a symmetric unit tensor field gives $\lvert\varepsilon(\chi u)\rvert(\mathbb R^{n+1})\le\lvert\varepsilon(u)\rvert(\Omega)+c_\chi\int_\Omega\lvert u\rvert$, where $c_\chi$ depends on $\nabla\chi$ only.

*Interior translation estimate.* The identity $\Delta u_i=\sum_j\partial_j(2\varepsilon_{ij}-\delta_{ij}\operatorname{tr}\varepsilon)$ writes a compactly supported $u$ as the convolution of $\varepsilon(u)$ with first derivatives of the fundamental solution of the Laplacian, a kernel homogeneous of degree $-n$ and so locally integrable, whose translates are continuous in $L^1$ on compact sets. By duality this gives $\int\lvert u(x+h)-u(x)\rvert\,dx\le\omega_R(\lvert h\rvert)\,\lvert\varepsilon(u)\rvert(\mathbb R^{n+1})$ for fields supported in a ball of radius $R$, with $\omega_R(t)\to0$ as $t\to0$ independent of $u$ (on the line the kernel is not needed and $\omega_R(t)=t$). The modulus is not linear in $\lvert h\rvert$ in general: that would give the $L^1$ Korn inequality, which fails (Temam and Strang, p. 8).

*Boundary strips.* In a chart of the Lipschitz boundary the inward directions form a cone. For a unit vector $\xi$ in the cone, $\partial_\xi(\xi\cdot u)=\xi^{\mathsf T}\varepsilon(u)\xi$ is a measure of mass at most $\lvert\varepsilon(u)\rvert(\Omega)$. Shifting inward by $t\xi$ and averaging over the shift length $t\in(0,\delta)$ bounds $\int$ of $\lvert\xi\cdot u\rvert$ over the strip $\{0<\text{height}<\Lambda\delta\}$ by $K\sqrt{\Lambda\delta}\,\lVert u\rVert_{BD}$; $n+1$ independent directions in the cone control all components. Finitely many charts cover the compact frontier, so for every $\epsilon>0$ there is $\eta>0$ with $\int_{\Omega\cap\{\operatorname{dist}(\cdot,\partial\Omega)<\eta\}}\lvert u\rvert\le\epsilon\lVert u\rVert_{BD}$ for all $u\in BD(\Omega)$.

*Total boundedness.* Given $\epsilon>0$ take $\eta$ as above and a cutoff $\chi$ equal to $1$ on the compact set $\overline\Omega\cap\{\operatorname{dist}(\cdot,\partial\Omega)\ge\eta\}\subseteq\Omega$. Then $\lVert u_k-\chi u_k\rVert_{L^1(\Omega)}\le\epsilon\lVert u_k\rVert_{BD}$ uniformly in $k$. The fields $\chi u_k$, extended by zero, are bounded in $L^1$, vanish outside a fixed ball and have $\lvert\varepsilon(\chi u_k)\rvert(\mathbb R^{n+1})$ bounded by the cutoff estimate, so by the translation estimate their components are bounded and uniformly translation-equicontinuous in $L^1(\mathbb R^{n+1})$, with trivial tightness. The Kolmogorov--Riesz theorem makes each component family totally bounded, and finitely many components make the vector family totally bounded. Hence $\{u_k\}$ lies within $\epsilon$ of a totally bounded set for every $\epsilon>0$, so it is totally bounded in the complete space $L^1(\Omega;\mathbb R^{n+1})$, and a subsequence converges in $L^1(\Omega)$ to some $v$.

*The limit.* $v$ is integrable on $\Omega$, and $\lvert\varepsilon(v)\rvert(\Omega)\le\liminf_m\lvert\varepsilon(u_{k_m})\rvert(\Omega)\le C$ by [[BD-Variation-Lower-Semicontinuity]], so $v\in BD(\Omega)$.

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. Remark 2.4, p. 19, proves that a bounded sequence in $BD(\Omega)$ has a subsequence converging in $L^1(\Omega)^N$, for $\Omega$ bounded with $C^1$ boundary, citing Suquet for the compactness of $BD(\Omega)\subseteq L^p$, $1\le p<N/(N-1)$ (Remark 2.3). The statement here assumes a Lipschitz boundary, weaker than $C^1$, so it goes beyond the paper. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. The dimension is written $n+1$ because [[Lipschitz-Boundary]] is stated in that form. The statement is in every dimension. The plane, $n=1$, is the case that matters most for the project. The library's BV compactness results are on boxes (`BV-Box-Compactness`) and locally (`BV-Local-Compactness`); a Lipschitz-domain extension for BV or BD is not in the library.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationLipschitz`

**Lean:** `AnalysisBase.BoundedVariation.bd_compact_embedding`, in `AnalysisBase.BoundedVariation.DeformationCompactEmbedding`

```lean
AnalysisBase.BoundedVariation.bd_compact_embedding {n : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
  (hL : AnalysisBase.Domains.HasLipschitzBoundary Ω)
  {u : ℕ → AnalysisBase.BoundedVariation.E (n + 1) → AnalysisBase.BoundedVariation.E (n + 1)}
  (hu : ∀ (k : ℕ), AnalysisBase.BoundedVariation.MemBD Ω (u k)) {C : ENNReal} (hC : C < ⊤)
  (hbd : ∀ (k : ℕ), AnalysisBase.BoundedVariation.bdNorm Ω (u k) ≤ C) :
  ∃ φ,
    StrictMono φ ∧
      ∃ v,
        AnalysisBase.BoundedVariation.MemBD Ω v ∧
          Filter.Tendsto
            (fun k => MeasureTheory.eLpNorm (u (φ k) - v) 1 (MeasureTheory.volume.restrict Ω))
            Filter.atTop (nhds 0)
```

**Proof record:** [[BD-Compact-Embedding.proof]]

## Lean dependencies

- [[Bounded-Deformation]]
- [[Bounded-Variation]]
- [[Lipschitz-Boundary]]
<!-- generated:end -->

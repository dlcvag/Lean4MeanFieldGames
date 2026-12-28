---
type: "theorem"
title: "The smooth chain rule in torus Sobolev spaces"
summary: "For a smooth function F with bounded derivative and u in the torus Sobolev space with 1 ≤ p ≤ ∞, F∘u has weak derivatives F′(u)Dᵢu."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_comp_smooth"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusLattice"
task: "TORUS-SMOOTH-CHAIN-RULE"
sources: ["evansgariepy2015", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex", "claude"]
review: "agent"
---

## Statement

Let $d\ge 0$, $1\le p\le\infty$, $u$ in the [[Torus-Sobolev-Space|Sobolev space]] $W^{1,p}(\mathbb T^d)$ over [[Torus-Measure|normalized Haar measure]], and
$F:\mathbb R\to\mathbb R$ be $C^\infty$ with $|F'(t)|\le C$ for all $t$. Then for every
coordinate $i$,
$$
D_i\bigl(F\circ u\bigr)=F'(u)\,D_iu
$$
in the sense of [[Torus-Weak-Derivative]]. No condition $F(0)=0$ is imposed.

## Why it matters

The chain rule is the basic tool for nonlinear estimates, truncation and
renormalization in torus PDE.

## Proof idea

Replace $F$ by $F-F(0)$, which is Lipschitz and vanishes at $0$. Approximate $u$ by
smooth periodic functions in $W^{1,p}$, apply the classical chain rule, and pass to the limit
in $L^p$ using the bounded continuous derivative. Constants have zero weak derivative, so
adding $F(0)$ back changes nothing.

## Fidelity

Evans–Gariepy (revised edition, 2015), §4.2.2, Theorem 4.4(ii) and the finite-measure
remark, p. 153 (proof pp. 154–155): periodic analogue with the stronger $C^\infty$ assumption
for $1\le p<\infty$, extended here to $p=\infty$: the torus has finite measure, so
$W^{1,\infty}(\mathbb T^d)\subset W^{1,1}(\mathbb T^d)$, and the case $p=1$ applies. Brezis, Proposition 9.5,
p. 270, states the $C^1$ rule for $1\le p\le\infty$ with $F(0)=0$. The weak relation includes
integrability of both $F\circ u$ and $F'(u)D_iu$.

The proposal also groups `value_compSmooth` and `gradient_compSmooth`, which describe the
constructed Sobolev element. They are not stated here, because their signatures use
`AnalysisBase.Sobolev.TorusLattice.compSmooth`, which is not in a `Spec/` module.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusLattice`

**Lean:** `AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_comp_smooth`, in `AnalysisBase.Sobolev.TorusLattice`

```lean
AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_comp_smooth {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) {F : ℝ → ℝ} (hF : ContDiff ℝ (↑⊤) F) {C : NNReal}
  (hC : ∀ (t : ℝ), ‖deriv F t‖₊ ≤ C) (i : Fin d) :
  AnalysisBase.Domains.HasWeakDeriv i (fun x => F (↑↑(AnalysisBase.Sobolev.Torus.value u) x))
    fun x =>
    deriv F (↑↑(AnalysisBase.Sobolev.Torus.value u) x) *
      ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x
```

**Proof record:** [[Torus-Smooth-Chain-Rule.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
- [[Torus-Weak-Derivative]]
<!-- generated:end -->

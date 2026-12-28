---
type: "theorem"
title: "Extension of Sobolev functions from a bounded Lipschitz domain"
summary: "On a bounded open set with Lipschitz boundary there is a bounded linear extension W^{1,p}(Ω) → W^{1,p}(ℝ^{n+1}), 1 ≤ p ≤ ∞, inverse to restriction, with values vanishing outside any given open neighbourhood of the closure."
tags: ["analysis", "sobolev-spaces", "extension", "lipschitz-domains"]
aliases: []
lean: ["AnalysisBase.Sobolev.exists_extensionL_of_hasLipschitzBoundary"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzExtension"
task: "LIPSCHITZ-SOBOLEV-EXTENSION"
sources: ["evansPartialDifferentialEquations2010", "evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]), let $V$ be an open set containing $\overline\Omega$, and let
$1\le p\le\infty$. There is a bounded linear operator
$$E:W^{1,p}(\Omega)\to W^{1,p}(\mathbb R^{n+1})$$
such that for every $u\in W^{1,p}(\Omega)$, the restriction of $Eu$ to $\Omega$ is $u$, and $Eu=0$
almost everywhere outside $V$.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]], and restriction to a smaller open set is that of [[Sobolev-Restriction-Open-Sets]].

## Why it matters

It transfers whole-space results to bounded Lipschitz domains: density of functions smooth up to
the boundary ([[Lipschitz-Domain-Density]]), the Sobolev inequality
([[Lipschitz-Domain-Sobolev-Embedding]]) and Rellich compactness ([[Lipschitz-Domain-Rellich]]),
and through them the Poincaré–Sobolev inequalities used for elliptic equations.

## Proof idea

Cover $\partial\Omega$ by finitely many chart balls $B_r(x_i)$, take a smooth partition of unity
$\psi_0,\dots,\psi_N$ on $\overline\Omega$ with $\psi_0$ supported in $\Omega$ and $\psi_i$ in
$B_{r_i/2}(x_i)$. The interior piece $\psi_0u$ extends by zero. For a boundary piece, move
$\Omega\cap B_{r_i}(x_i)$ by the chart's rigid motion into the region above a Lipschitz graph,
extend $\psi_iu$ by zero to the whole region, extend it across the graph by reflection in the
flattened coordinates, move back and multiply by a cut-off equal to $1$ on $B_{r_i/2}(x_i)$ and
supported in $B_{r_i}(x_i)\cap V$. The operator is the sum of these continuous linear maps.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., §5.4, Theorem 1, p. 268, states this for
$\partial U$ of class $C^1$, $1\le p\le\infty$ and bounded $V\supset\supset U$, with support of
$Eu$ in $V$. Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
§4.4, Theorem 4.7, p. 158, state it for Lipschitz $\partial U$ and $1\le p<\infty$. The statement
here has Lipschitz boundary and includes $p=\infty$. Instead of Evans's condition that $Eu$ have
support in $V$, it asks only that $Eu$ vanish almost everywhere outside an open
$V\supseteq\overline\Omega$. That is weaker for a single function: if $K\subset(1,\tfrac32)$ is a
closed nowhere dense set of positive measure, $V=(-2,2)\setminus K$ and $f$ is a Lipschitz function
positive exactly on $V$, then $f$ vanishes outside $V$ but its support $[-2,2]$ is not in $V$, even
up to null sets. The theorem nevertheless gives Evans's conclusion: apply it to a bounded open $V_0$
with $\overline\Omega\subseteq V_0$ and $\overline{V_0}\subseteq V$; then $Eu$ vanishes almost
everywhere outside $V_0$, so its essential support lies in $\overline{V_0}\subseteq V$. No bound on the norm of $E$ is stated beyond its existence as a continuous linear map.
The reflection across a Lipschitz graph and the zero extension across the artificial part of a
chart's boundary are TauCeti's `TauCeti.W1p.normalEpigraphExtensionL` and `TauCeti.W1p.localizeL`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzExtension`

**Lean:** `AnalysisBase.Sobolev.exists_extensionL_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzExtension`

```lean
AnalysisBase.Sobolev.exists_extensionL_of_hasLipschitzBoundary {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω)
  {V : Set (AnalysisBase.Domains.Ambient (n + 1))} (hVo : IsOpen V) (hV : closure ↑Ω ⊆ V)
  (p : ENNReal) [Fact (1 ≤ p)] :
  ∃ ext,
    ∀ (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p)),
      (AnalysisBase.Sobolev.w1p_restrictL ⋯) (ext u) = u ∧
        ∀ᵐ (x : AnalysisBase.Domains.Ambient (n + 1)), x ∉ V → ↑↑(TauCeti.W1p.value (ext u)) x = 0
```

**Proof record:** [[Lipschitz-Domain-Extension.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Restriction-Open-Sets]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->

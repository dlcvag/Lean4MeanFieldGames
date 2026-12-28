---
type: "theorem"
title: "The C1 chain rule for weak cylinder derivatives"
summary: "Composition with a C1 scalar function with bounded derivative preserves each integrable weak cylinder derivative pair."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_smooth_chain_rule"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderDensity"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$ and $T\in\mathbb R$, and use [[Cylinder-Measure]]
$\mu=\mu_{d,T}$ on $\mathbb R\times\mathbb T^d$. Let $G:\mathbb R\to\mathbb R$
be $C^1$, and let $C\in\mathbb R$ satisfy
$$
\lvert G'(s)\rvert\le C\qquad\text{for every }s\in\mathbb R.
$$
For every $f,g:\mathbb R\times\mathbb T^d\to\mathbb R$, the following implications
hold in the sense of [[Cylinder-Weak-Derivatives]]:
$$
\begin{aligned}
D_t f=g&\quad\Longrightarrow\quad D_t(G\circ f)=(G'\circ f)g,\\
D_i f=g&\quad\Longrightarrow\quad D_i(G\circ f)=(G'\circ f)g
\quad\text{for every }i\in\{0,\ldots,d-1\}.
\end{aligned}
$$
Each hypothesis includes $f,g\in L^1(\mu)$, and each conclusion includes
$G\circ f,(G'\circ f)g\in L^1(\mu)$. Each implication requires only the indicated
directional weak derivative. The weak relations use the periodic $C^1$ tests of
[[Cylinder-Test-Function]], with both time faces zero for the time relation and no face
restriction for the spatial relation. There is no condition $G(0)=0$.
All real $T$ are allowed; for $T\le0$ the measure is zero. For $d=0$ there is no
spatial assertion.

## Why it matters

This rule justifies nonlinear substitutions in weak cylinder equations using a scalar
$C^1$ function with bounded derivative. It supplies the calculus needed for smooth
regularizations of truncations and other nonlinear tests.

## Proof idea

Smooth the directional weak derivative pair in $L^1$ using the cylinder approximation
operators. Apply the classical chain rule and integration by parts to each approximant,
then extract an almost-everywhere convergent subsequence. The derivative bound makes
$G$ globally Lipschitz, so the compositions converge in $L^1$. For the derivative product,
split off the $L^1$ error in the weak derivative and use dominated convergence with the
bounded continuous function $G'$. The resulting integral limits give the required weak
relation. Finite cylinder measure makes the constant $G(0)$ integrable. The proof handles
$T\le0$ separately using the zero measure.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(2015), Chapter 4, §4.2.2, Theorem 4.4(ii), printed p. 153 (PDF p. 169), gives the
chain rule for $f\in W^{1,p}(U)$, $1\le p<\infty$, on a Euclidean open set, with
$G\in C^1(\mathbb R)$, bounded derivative, and $G(0)=0$. The remark on the same page
removes $G(0)=0$ when $U$ has finite measure. The cylinder measure is always finite,
so the formal theorem uses that version.

The formal statement is a periodic-cylinder analogue for a single integrable weak
derivative pair at a time. It has no exponent parameter, requires no simultaneous
existence of the other derivatives, and concludes the corresponding $L^1$ weak relation
rather than membership in a full $W^{1,p}$ space. The source's essentially bounded
derivative is expressed by an explicit pointwise bound $|G'(s)|\le C$ for all real $s$;
for continuous $G'$ these boundedness conditions are equivalent. There is no separate
nonnegativity assumption on $C$, since the bound implies it.

The spatial Haar measure, open time interval, globally extended periodic $C^1$ tests,
and their time-face convention are project choices. The theorem includes all natural
dimensions and all real horizons, including the zero-measure case $T\le0$. It requires
only $C^1$ regularity of $G$, despite the declaration's name containing `smooth`.
That regularity ensures `deriv G` is the classical derivative everywhere. The weak
relations include integrability, so the positive-time assertion does not rely on junk
derivatives or junk integrals.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderDensity`

**Lean:** `AnalysisBase.Sobolev.cylinder_smooth_chain_rule`, in `AnalysisBase.Sobolev.CylinderDensity`

```lean
AnalysisBase.Sobolev.cylinder_smooth_chain_rule {d : ℕ} {T : ℝ} {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
  {C : ℝ} (hC : ∀ (s : ℝ), ‖deriv G s‖ ≤ C) :
  (∀ {f g : ℝ × UnitAddTorus (Fin d) → ℝ},
      AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv f g →
        AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv (fun z => G (f z)) fun z =>
          deriv G (f z) * g z) ∧
    ∀ (i : Fin d) {f g : ℝ × UnitAddTorus (Fin d) → ℝ},
      AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i f g →
        AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i (fun z => G (f z)) fun z =>
          deriv G (f z) * g z
```

**Proof record:** [[Cylinder-Smooth-Chain-Rule.proof]]

## Lean dependencies

- [[Cylinder-Weak-Derivatives]]
<!-- generated:end -->

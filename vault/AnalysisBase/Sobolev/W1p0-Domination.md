---
type: "theorem"
title: "Domination in W^{1,p}_0"
summary: "A function of W^{1,p}(Ω) bounded in absolute value by a function of W^{1,p}_0(Ω) lies in W^{1,p}_0(Ω), for p < ∞."
tags: ["analysis", "sobolev-spaces", "boundary-values", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.mem_w1p0Submodule_of_abs_le"]
challenge: "Challenges.AnalysisBase.Sobolev.BoundaryInequality"
sources: ["GilTru"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space with an additive Haar measure, let
$\Omega\subseteq E$ be open and let $1\le p<\infty$. If $u\in W^{1,p}(\Omega)$,
$v\in W^{1,p}_0(\Omega)$ and $|u|\le v$ almost everywhere in $\Omega$, then
$u\in W^{1,p}_0(\Omega)$.

No boundedness or boundary regularity of $\Omega$ is assumed.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

It is the step that makes [[Boundary-Inequality-Sobolev-Sense]] usable: zero boundary values in the
Sobolev sense pass to anything squeezed between $0$ and a function that has them. Every rule of
[[Boundary-Inequality-Calculus]] reduces to it.

## Proof idea

First let $0\le u\le v$. Choose smooth $\varphi_j$ with compact support in $\Omega$ converging to
$v$ in $W^{1,p}(\Omega)$, and set $u_j=\min(u,\varphi_j^+)=u-(u-\varphi_j^+)^+$. Since $u\ge0$,
$u_j$ vanishes outside the support of $\varphi_j$, a compact subset of $\Omega$, so
$u_j\in W^{1,p}_0(\Omega)$. The positive part is continuous on $W^{1,p}(\Omega)$ for $p<\infty$,
so $u_j\to u-(u-v^+)^+=u$. The space $W^{1,p}_0(\Omega)$ is closed. In general apply this to
$u^+$ and $u^-$, which lie between $0$ and $v$.

## Fidelity

The statement is used without proof in the theory of boundary values in the Sobolev sense, as in
Gilbarg and Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §8.1,
p. 179. A textbook statement for $0\le u\le v$ is in Heinonen, Kilpeläinen and Martio,
*Nonlinear Potential Theory of Degenerate Elliptic Equations*, Lemma 1.25, which is not among the
books in `literature/` and has not been checked; the note does not rely on it. This note is a
project lemma: no source in `literature/` prints it in this form.

The hypothesis $p<\infty$ is needed. At $p=\infty$, $W^{1,\infty}_0(\Omega)$, the closure of the
smooth compactly supported functions in the $W^{1,\infty}$ norm, contains only $C^1$ functions,
since values and gradients converge uniformly. On $\Omega=(-2,2)$ let $v\ge0$ be a smooth function
with compact support in $\Omega$, maximum $1$ and $v'\ne0$ wherever $v=\tfrac12$, and let
$u=\min(v,\tfrac12)$. Then
$0\le u\le v$, $v\in W^{1,\infty}_0(\Omega)$ and $u\in W^{1,\infty}(\Omega)$, but $u$ is not $C^1$,
so $u\notin W^{1,\infty}_0(\Omega)$.

The setting, any finite-dimensional real inner product space $E$ with any additive Haar measure
$\mu$ in place of $\mathbb R^n$ with Lebesgue measure, is the generalization the owner allowed on 25
November 2026 for the Sobolev spaces reached through the TauCeti interface, recorded in
`docs/SPEC_CHANGES.md` under "owner ruling on the setting of the TauCeti Sobolev spaces". Such an
$E$ is $\mathbb R^n$ with some inner product, and $\mu$ is a constant multiple of Lebesgue measure,
so nothing mathematical changes.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoundaryInequality`

**Lean:** `AnalysisBase.Sobolev.mem_w1p0Submodule_of_abs_le`, in `AnalysisBase.Sobolev.BoundaryInequality`

```lean
AnalysisBase.Sobolev.mem_w1p0Submodule_of_abs_le.{u_1} {E : Type u_1} [MeasurableSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  {mu : MeasureTheory.Measure E} [mu.IsAddHaarMeasure] {Omega : TopologicalSpace.Opens E}
  {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {u v : ↥(AnalysisBase.Sobolev.W1p mu Omega p)}
  (hv : v ∈ AnalysisBase.Sobolev.w1p0Submodule mu Omega p)
  (huv : ∀ᵐ (x : E) ∂mu.restrict ↑Omega, |↑↑(TauCeti.W1p.value u) x| ≤ ↑↑(TauCeti.W1p.value v) x) :
  u ∈ AnalysisBase.Sobolev.w1p0Submodule mu Omega p
```

**Proof record:** [[W1p0-Domination.proof]]

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->

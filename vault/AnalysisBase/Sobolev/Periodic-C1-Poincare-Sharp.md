---
type: "theorem"
title: "Sharp Poincaré–Wirtinger inequality for C¹ periodic functions on the unit cell"
summary: "A C¹, Z^d-periodic function of mean zero on [0,1]^d has 4π² times its squared L² norm at most the sum of the squared L² norms of its partial derivatives."
tags: ["analysis", "sobolev-spaces", "fourier-series", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.periodic_c1_poincare_sharp"]
challenge: "Challenges.AnalysisBase.Sobolev.PeriodicC1Wirtinger"
task: "PERIODIC-C1-SHARP-WIRTINGER"
sources: []
authored_by: ["claude"]
---

## Statement

Let $d\ge0$ and let $f:\mathbb R^d\to\mathbb R$ be of class $C^1$ and $\mathbb Z^d$-periodic in the
sense that shifting any one coordinate by $1$ leaves $f$ unchanged,
$f(x+e_i)=f(x)$ for all $x$ and all $i$. Let $Q=[0,1]^d$ and assume $\int_Q f\,dx=0$. Then
$$
4\pi^2\int_Q f(x)^2\,dx\le\sum_{i=1}^d\int_Q(\partial_i f(x))^2\,dx .
$$
The integrals are with respect to Lebesgue measure on $Q$. The dimension $d=0$ is included, where
$f$ is constant and of mean zero, so zero, and both sides vanish. The one-dimensional case is
[[Periodic-C1-Wirtinger-Unit-Period]].

## Why it matters

The constant $4\pi^2$ is sharp, as $f(x)=\sin2\pi x_1$ shows, and is the constant of
[[Torus-Poincare-Sharp-L2]] (there $(2\pi)^{-2}$ in the squared form) for Sobolev functions. This
version is for classical $C^1$ functions, in the coordinates `Fin d → ℝ`, and is the form that is
used before any passage to weak derivatives, for example for estimates on the periodic unit cell.

## Proof idea

Induction on $d$. For $d+1$ coordinates write $x=(t,y)$ and let $g(y)=\int_0^1f(t,y)\,dt$, a $C^1$,
$\mathbb Z^d$-periodic function of mean zero (differentiation under the integral sign, and Fubini
over the cell). For each $y$ the slice $t\mapsto f(t,y)-g(y)$ is $C^1$, $1$-periodic, of mean zero,
so [[Periodic-C1-Wirtinger-Unit-Period]] and the orthogonality
$\int_0^1 f(t,y)^2dt=\int_0^1(f(t,y)-g(y))^2dt+g(y)^2$ give
$4\pi^2\int_Q f^2\le\int_Q(\partial_1f)^2+4\pi^2\int g^2$. Jensen's inequality gives
$(\partial_jg(y))^2\le\int_0^1(\partial_{j+1}f(t,y))^2dt$, and the induction hypothesis for $g$
finishes.

## Fidelity

No printed source in the project's bibliography states this exact $C^1$ form on the unit cell; it is
a project lemma. The related Sobolev statement is [[Torus-Poincare-Sharp-L2]], which concerns weak
derivatives on the torus. For a $C^1$ periodic $f$ the two statements agree: the weak gradient is
the classical one. The Lean hypotheses are as displayed: `ContDiff ℝ 1 f` makes all integrals of
continuous functions on the compact cell finite, and the mean-zero hypothesis is over the closed
cell $[0,1]^d$, which differs from the half-open cell by a null set. The result was found in a
private formalization; the Lean proof of the cell step is adapted from it, and its one-dimensional
base case was proved afresh from Parseval's identity.

In Lean, $Q$ is `Set.pi Set.univ (fun _ => Set.Icc 0 1)` with Lebesgue measure on `Fin d → ℝ`, the
periodicity hypothesis is `f (Function.update x i (x i + 1)) = f x`, and $\partial_i f(x)$ is
`fderiv ℝ f x (Pi.single i 1)`. The statement uses no definition of the project.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.PeriodicC1Wirtinger`

**Lean:** `AnalysisBase.Sobolev.periodic_c1_poincare_sharp`, in `AnalysisBase.Sobolev.PeriodicC1Wirtinger`

```lean
AnalysisBase.Sobolev.periodic_c1_poincare_sharp {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
  (hp : ∀ (x : Fin d → ℝ) (i : Fin d), f (Function.update x i (x i + 1)) = f x)
  (hmean : ∫ (x : Fin d → ℝ) in Set.univ.pi fun x => Set.Icc 0 1, f x = 0) :
  4 * Real.pi ^ 2 * ∫ (x : Fin d → ℝ) in Set.univ.pi fun x => Set.Icc 0 1, f x ^ 2 ≤
    ∑ i, ∫ (x : Fin d → ℝ) in Set.univ.pi fun x => Set.Icc 0 1, (fderiv ℝ f x) (Pi.single i 1) ^ 2
```

**Proof record:** [[Periodic-C1-Poincare-Sharp.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

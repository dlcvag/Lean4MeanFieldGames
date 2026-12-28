---
type: "theorem"
title: "The weak product rule for a periodic cylinder test"
summary: "Multiplication by a periodic C1 test preserves each integrable weak derivative pair and satisfies the Leibniz rule."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_test_multiplier"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderDensity"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$ and $T\in\mathbb R$, and use [[Cylinder-Measure]]
$\mu=\mu_{d,T}$ on $\mathbb R\times\mathbb T^d$. Fix a
[[Cylinder-Test-Function|periodic $C^1$ cylinder test]] $\varphi$, a globally $C^1$
real-valued function on $\mathbb R\times\mathbb R^d$ that is integer-periodic in space.
Write $\varphi$, $\partial_t\varphi$, and $\partial_i\varphi$ for its descended value
and classical derivatives.

For every $f,g:\mathbb R\times\mathbb T^d\to\mathbb R$, the following implications
hold in the sense of [[Cylinder-Weak-Derivatives]]:
$$
\begin{aligned}
D_t f=g&\quad\Longrightarrow\quad
D_t(\varphi f)=(\partial_t\varphi)f+\varphi g,\\
D_i f=g&\quad\Longrightarrow\quad
D_i(\varphi f)=(\partial_i\varphi)f+\varphi g
\quad\text{for every }i\in\{0,\ldots,d-1\}.
\end{aligned}
$$
Each hypothesis includes $f,g\in L^1(\mu)$, and each conclusion includes integrability
of the product and its displayed derivative. Each implication assumes only the indicated
directional weak derivative. The weak time relation is tested against periodic $C^1$
tests vanishing at both time faces; the spatial relation uses all periodic $C^1$ tests.
The multiplier $\varphi$ need not vanish at either face. All real $T$ are allowed;
for $T\le0$ the measure is zero. For $d=0$ there is no spatial assertion.

## Why it matters

The rule permits classical cutoffs and weights in weak cylinder identities, including
time-dependent multipliers in energy estimates.

## Proof idea

Apply the weak identity for $(f,g)$ to the product $\varphi\psi$ of the multiplier with
an admissible test. In the time case this product retains the test's zero time faces.
Expand its classical derivative by the product rule and rearrange the integrals.
Boundedness of the multiplier and its derivatives on the finite cylinder guarantees
integrability of every term.

## Fidelity

Evans, *Partial Differential Equations*, second edition (2010), Chapter 5, §5.2.3,
Theorem 1(iv), printed p. 261 (PDF p. 276), gives the multiindex Leibniz rule for
$u\in W^{k,p}(U)$ multiplied by $\zeta\in C_c^\infty(U)$ on a Euclidean open set.
The formal theorem treats only first derivatives on the periodic cylinder and requires
only the integrable weak derivative pair for the direction in question. It has no
exponent parameter and asserts no higher-order or full $W^{k,p}$ conclusion.

The multiplier here is globally $C^1$ and spatially periodic, with no compact-support
or time-face condition. Its value and first derivatives are bounded on the finite
cylinder, which supplies the integrability used by the proof. The measure and the
periodic $C^1$ weak-test conventions are the project's cylinder choices, rather than
Evans's compactly supported smooth Euclidean tests. No initial or terminal condition
is imposed on $f$.

The two implications are combined in the single declaration `cylinder_test_multiplier`.
The zero-measure case $T\le0$ is included. For positive time, the explicit integrability
in each weak relation prevents junk integral identities, and the multiplier's bundled
$C^1$ regularity makes its classical derivatives genuine everywhere before descent.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderDensity`

**Lean:** `AnalysisBase.Sobolev.cylinder_test_multiplier`, in `AnalysisBase.Sobolev.CylinderDensity`

```lean
AnalysisBase.Sobolev.cylinder_test_multiplier {d : ℕ} {T : ℝ}
  (φ : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d) :
  (∀ {f g : ℝ × UnitAddTorus (Fin d) → ℝ},
      AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv f g →
        AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv (fun z => φ.toCylinder z * f z) fun z =>
          φ.timeDeriv z * f z + φ.toCylinder z * g z) ∧
    ∀ (i : Fin d) {f g : ℝ × UnitAddTorus (Fin d) → ℝ},
      AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i f g →
        AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i (fun z => φ.toCylinder z * f z) fun z =>
          φ.spaceDeriv i z * f z + φ.toCylinder z * g z
```

**Proof record:** [[Cylinder-Test-Multiplier.proof]]

## Lean dependencies

- [[Cylinder-Test-Function]]
- [[Cylinder-Weak-Derivatives]]
<!-- generated:end -->

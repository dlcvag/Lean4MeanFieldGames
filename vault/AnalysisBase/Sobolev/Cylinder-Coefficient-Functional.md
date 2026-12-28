---
type: "theorem"
title: "Cylinder coefficient functionals"
summary: "Dual-exponent volume and initial-trace coefficients determine a unique bounded linear functional on the cylinder product space."
tags: ["analysis", "sobolev-spaces", "duality"]
aliases: []
lean: ["AnalysisBase.Sobolev.existsUnique_cylinder_coefficient_functional"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderDual"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["codex", "claude"]
---

## Statement

Let $d\in\mathbb N$, $T>0$, and $1\le p,q\le\infty$. On
$Q=(0,T)\times\mathbb T^d$, use the [[Cylinder-Measure|cylinder measure]]
$\mu_{d,T}=(\mathcal L^1\!\restriction(0,T))\otimes m_{\mathbb T^d}$, where
$m_{\mathbb T^d}$ is the [[Torus-Measure|Haar probability measure on the torus]]. Write $p',q'$
for the Hölder conjugates, with $1'=\infty$ and $\infty'=1$.

Let $W^{1,q}(Q)$ denote the full [[Cylinder-Sobolev-Space|cylinder Sobolev graph]],
whose coordinates are the value, weak time derivative and $d$ weak spatial derivatives.
Its norm is the maximum of the $L^q(\mu_{d,T})$ norms of these coordinates. Set
$$
\begin{gathered}
X=L^p(\mu_{d,T})\times W^{1,q}(Q),\\
\Vert(\eta,\nu)\Vert_X=\max\{\Vert\eta\Vert_{L^p(\mu_{d,T})},\Vert\nu\Vert_{W^{1,q}(Q)}\}.
\end{gathered}
$$
For $\nu\in W^{1,q}(Q)$, let $\operatorname{tr}_0\nu\in L^q(m_{\mathbb T^d})$ be its
[[Cylinder-Initial-Trace|initial trace]], the value at time zero of its canonical continuous
$L^q(m_{\mathbb T^d})$-valued time representative on $[0,T]$. No initial or terminal
condition is imposed on $\nu$.

Let $f,a,b_i:\mathbb R\times\mathbb T^d\to\mathbb R$ for $i=1,\ldots,d$, and let
$c:\mathbb T^d\to\mathbb R$. Suppose
$$
f\in L^{p'}(\mu_{d,T}),\qquad
a,b_i\in L^{q'}(\mu_{d,T})\quad(1\le i\le d),\qquad
c\in L^{q'}(m_{\mathbb T^d}).
$$
Then there is exactly one bounded real linear functional $F\in X'$ such that, for
every $(\eta,\nu)\in X$,
$$
F(\eta,\nu)=
\int_Q\left(f\eta+a\,\partial_t\nu+
  \sum_{i=1}^d b_i\,\partial_i\nu\right)\,d\mu_{d,T}
-\int_{\mathbb T^d}c\,\operatorname{tr}_0\nu\,dm_{\mathbb T^d}.
$$
All displayed products are integrable under these hypotheses. Uniqueness concerns
$F$ for the prescribed coefficients, not the coefficients themselves.

## Why it matters

This assembles the volume and initial-data terms of a weak cylinder operator into a
bounded dual element. Restricting it to tests with zero terminal trace gives the test
space used in the motivating mean field game formulation. The quantitative estimate is
[[Cylinder-Coefficient-Functional-Norm-Bound]].

## Proof idea

Use scalar Hölder pairings for each coefficient and its conjugate-exponent test class.
Compose these bounded linear maps with the product projections, the time and spatial
derivative projections, and the bounded initial-trace map. Add the volume terms and
subtract the trace pairing. Hölder gives integrability before splitting the volume
integral into a finite sum. Equality on every pair proves uniqueness by extensionality.

## Fidelity

The source is Gomes and Üçer (2026), bibliography key
`gomesExistenceStructureFirstOrder2026`, equation (3.1) (`defA`) and Proposition 3.1
with its proof, printed p. 23, in the registered 1 November 2026 TeX source
(`literature/papers/GomesUcer2026/main.tex:1461–1483`). The printed locators were checked
by recompiling that source; the bundled PDF predates it. This extracts the
bounded-functional assembly from the well-definedness argument; the exact generalized
theorem is not stated separately in the paper.

The paper uses $p=\beta$, $q=\gamma=\alpha\beta'$, with
$f=\upsilon_t-H$, $a=-\mu$, $b=\mu D_pH$ and $c=m_0$.
The formal theorem assumes arbitrary real coefficients with the displayed dual-exponent
integrability, rather than deriving them from the paper's nonlinear expressions under
Problem 1 and Assumptions 1–2. The paper's continuous nonnegative $m_0$ is replaced by
an arbitrary real $L^{q'}$ coefficient, without a sign condition. The formal statement
allows all $1\le p,q\le\infty$ and every natural dimension, including $d=0$. It acts on
the full Sobolev graph, rather than imposing a zero terminal trace on tests, and uses
the inherited maximum norms on the graph and its product with $L^p$. Spatial pairings
are a sum of scalar coordinate products. Time measure is unnormalized and spatial Haar
measure has mass one. It proves neither the paper's nonlinear coefficient estimates,
monotonicity or hemicontinuity, nor a representation of every element of $X'$ by such
coefficients.

In Lean, `ν.1 (some none)` is the weak time-derivative class and
`ν.1 (some (some i))` is the $i$th weak spatial-derivative class. The boundary term uses
`CylinderTraceTheorem.initialSlice ν`, not the value at zero of an arbitrary
representative of a cylinder $L^q$ class. `initialSlice ν` is the `Lp` class of the reconstructed representative at time zero, guarded by `if h : MemLp … then h.toLp _ else 0`. The guard is not a vacuity: `memLp_canonicalRep_initial_slice` proves it holds for every `ν` in the graph, and `initialTrace_apply_eq_initialSlice` proves that `initialSlice ν` equals the bounded linear `initialTrace hT q ν` for $T>0$. The coefficient `MemLp` assumptions and the
trace's $L^q$ codomain ensure that the integrals do not rely on totalization at
nonintegrable functions.

The definition notes linked in the Statement cover the measures, the Sobolev graph and
the initial trace. `initialSlice` is in `AnalysisBase.Spec.Sobolev.CylinderTrace`, moved
there on 4 December 2026, and the challenge imports only Mathlib and `Spec/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderDual`

**Lean:** `AnalysisBase.Sobolev.existsUnique_cylinder_coefficient_functional`, in `AnalysisBase.Sobolev.CylinderDual`

```lean
AnalysisBase.Sobolev.existsUnique_cylinder_coefficient_functional {d : ℕ} {T : ℝ} (hT : 0 < T)
  {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (f a : ℝ × UnitAddTorus (Fin d) → ℝ)
  (b : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ) (c : UnitAddTorus (Fin d) → ℝ)
  (hf : MeasureTheory.MemLp f p.conjExponent (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (ha : MeasureTheory.MemLp a q.conjExponent (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hb :
    ∀ (i : Fin d),
      MeasureTheory.MemLp (b i) q.conjExponent (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hc : MeasureTheory.MemLp c q.conjExponent (AnalysisBase.Domains.torusMeasure d)) :
  ∃! F,
    ∀ (η : ↥(AnalysisBase.Sobolev.Cylinder.CylinderLp d T p))
      (ν : AnalysisBase.Sobolev.Cylinder.SobolevGraph d T q),
      F (η, ν) =
        ∫ (z : ℝ × UnitAddTorus (Fin d)),
            f z * ↑↑η z + a z * ↑↑(↑ν (some none)) z +
              ∑ i,
                b i z *
                  ↑↑(↑ν (some (some i))) z ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T -
          ∫ (x : UnitAddTorus (Fin d)),
            c x *
              ↑↑(AnalysisBase.Sobolev.CylinderTraceTheorem.initialSlice ν)
                x ∂AnalysisBase.Domains.torusMeasure d
```

**Proof record:** [[Cylinder-Coefficient-Functional.proof]]

## Lean dependencies

- [[Cylinder-Initial-Trace]]
- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
- [[Torus-Measure]]
<!-- generated:end -->

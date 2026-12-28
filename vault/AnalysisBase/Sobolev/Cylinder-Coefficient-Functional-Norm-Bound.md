---
type: "theorem"
title: "Norm bound for cylinder coefficient functionals"
summary: "The operator norm is bounded by the sum of the volume coefficient norms and the initial coefficient norm times an explicit trace constant."
tags: ["analysis", "sobolev-spaces", "duality"]
aliases: []
lean: ["AnalysisBase.Sobolev.norm_cylinder_coefficient_functional_le"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderDual"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["codex", "claude"]
---

## Statement

Let $d\in\mathbb N$, $T>0$, and $1\le p,q\le\infty$. On
$Q=(0,T)\times\mathbb T^d$, use the [[Cylinder-Measure|cylinder measure]]
$\mu_{d,T}=(\mathcal L^1\!\restriction(0,T))\otimes m_{\mathbb T^d}$, where
$m_{\mathbb T^d}$ is the [[Torus-Measure|Haar probability measure on the torus]]. Let $p',q'$ be the Hölder
conjugates, with $1'=\infty$ and $\infty'=1$.

Use the full [[Cylinder-Sobolev-Space|cylinder Sobolev graph]] $W^{1,q}(Q)$, with norm
equal to the maximum of the $L^q(\mu_{d,T})$ norms of the value, weak time derivative
and $d$ weak spatial derivatives. Set
$$
\begin{gathered}
X=L^p(\mu_{d,T})\times W^{1,q}(Q),\\
\Vert(\eta,\nu)\Vert_X=\max\{\Vert\eta\Vert_{L^p(\mu_{d,T})},\Vert\nu\Vert_{W^{1,q}(Q)}\}.
\end{gathered}
$$
Here the second formula specifies the product norm.
Write $\operatorname{tr}_0\nu$ for the [[Cylinder-Initial-Trace|initial trace]] of $\nu$, the
value at time zero of its canonical continuous $L^q(m_{\mathbb T^d})$-valued time
representative on $[0,T]$. There is no initial or
terminal condition on $\nu$.

Let $f,a,b_i:\mathbb R\times\mathbb T^d\to\mathbb R$ for $i=1,\ldots,d$, and
$c:\mathbb T^d\to\mathbb R$, with
$$
f\in L^{p'}(\mu_{d,T}),\qquad
a,b_i\in L^{q'}(\mu_{d,T})\quad(1\le i\le d),\qquad
c\in L^{q'}(m_{\mathbb T^d}).
$$
Suppose $F\in X'$ is a bounded real linear functional satisfying, for every
$(\eta,\nu)\in X$,
$$
F(\eta,\nu)=
\int_Q\left(f\eta+a\,\partial_t\nu+
  \sum_{i=1}^d b_i\,\partial_i\nu\right)\,d\mu_{d,T}
-\int_{\mathbb T^d}c\,\operatorname{tr}_0\nu\,dm_{\mathbb T^d}.
$$
Then its operator norm satisfies
$$
\begin{aligned}
\Vert F\Vert_{X'}\le{}&
\Vert f\Vert_{L^{p'}(\mu_{d,T})}+\Vert a\Vert_{L^{q'}(\mu_{d,T})}
+\sum_{i=1}^d\Vert b_i\Vert_{L^{q'}(\mu_{d,T})}\\
&+\Vert c\Vert_{L^{q'}(m_{\mathbb T^d})}
\left(T^{-1}T^{1-1/q}+2T^{1-1/q}\right).
\end{aligned}
$$
Here $1/\infty=0$. Each coefficient norm is taken in the indicated space of
almost-everywhere classes. The products in the formula for $F$ are
integrable by the stated hypotheses.

## Why it matters

The estimate controls the dual element constructed in [[Cylinder-Coefficient-Functional]]
directly from its coefficients. It retains the dependence on the time horizon and is
available at both endpoint exponents.

## Proof idea

Apply Hölder to each volume product and to the trace product, after justifying
integrability and separating the finite sum. Each derivative coordinate norm and the
$L^p$ test norm are at most the maximum product norm. The initial trace is bounded by
$\left(T^{-1}T^{1-1/q}+2T^{1-1/q}\right)\Vert\nu\Vert_{W^{1,q}(Q)}$.
The triangle inequality therefore gives a bound by the displayed coefficient sum times
$\Vert(\eta,\nu)\Vert_X$; taking the operator norm proves the result.

## Fidelity

The source is Gomes and Üçer (2026), bibliography key
`gomesExistenceStructureFirstOrder2026`, the boundedness conclusion in the proof of
Proposition 3.1 following equation (3.1) (`defA`), printed p. 23, in the registered
1 November 2026 TeX source,
`literature/papers/GomesUcer2026/main.tex:1482–1483`, using the integrability argument
at lines 1472–1480. The locators were checked by recompiling this source rather than
using its older bundled PDF. The explicit trace constant is derived in the formal library from
`CylinderTraceTheorem.norm_sliceTrace_apply_le`; it is not a constant printed in the
paper and is not claimed optimal.

The paper specializes to $p=\beta$, $q=\gamma=\alpha\beta'$, with
$f=\upsilon_t-H$, $a=-\mu$, $b=\mu D_pH$ and $c=m_0$, under Problem 1 and
Assumptions 1–2. The formal theorem concerns arbitrary coefficients satisfying the
stated dual-exponent conditions and any bounded linear functional with the specified
formula. In particular, it replaces the paper's continuous nonnegative $m_0$ by an
arbitrary real $L^{q'}$ coefficient, without a sign condition. It does not derive the
paper's nonlinear coefficient estimates, monotonicity or hemicontinuity. It includes $p,q=1,\infty$
and $d=0$, works on the full graph without a terminal condition, and uses the maximum
graph and product norms. The spatial coefficient contribution is the sum of scalar
$L^{q'}$ norms, with no further dimension factor. Unnormalized time measure accounts
for the displayed powers of $T$.

The coefficient norms in Lean are `‖hf.toLp f‖`, `‖ha.toLp a‖`,
`‖(hb i).toLp (b i)‖` and `‖hc.toLp c‖`. Its exponent `1 - q.toReal⁻¹` agrees with
$1-1/q$ under $1/\infty=0$. In particular, the trace factor is $T^{-1}+2$ at $q=1$
and $1+2T$ at $q=\infty$. The negative initial boundary pairing uses
`CylinderTraceTheorem.initialSlice ν`; all products are integrable, including this boundary
term. `initialSlice ν` is the `Lp` class of the reconstructed representative at time zero, guarded by `if h : MemLp … then h.toLp _ else 0`. The guard is not a vacuity: `memLp_canonicalRep_initial_slice` proves it holds for every `ν` in the graph, and `initialTrace_apply_eq_initialSlice` proves that `initialSlice ν` equals the bounded linear `initialTrace hT q ν` for $T>0$.

The definition of `initialSlice` is described in [[Cylinder-Initial-Trace]]. It is in
`AnalysisBase.Spec.Sobolev.CylinderTrace`, moved there on 4 December 2026, and the challenge
imports only Mathlib and `Spec/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderDual`

**Lean:** `AnalysisBase.Sobolev.norm_cylinder_coefficient_functional_le`, in `AnalysisBase.Sobolev.CylinderDual`

```lean
AnalysisBase.Sobolev.norm_cylinder_coefficient_functional_le {d : ℕ} {T : ℝ} (hT : 0 < T)
  {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (f a : ℝ × UnitAddTorus (Fin d) → ℝ)
  (b : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ) (c : UnitAddTorus (Fin d) → ℝ)
  (hf : MeasureTheory.MemLp f p.conjExponent (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (ha : MeasureTheory.MemLp a q.conjExponent (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hb :
    ∀ (i : Fin d),
      MeasureTheory.MemLp (b i) q.conjExponent (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hc : MeasureTheory.MemLp c q.conjExponent (AnalysisBase.Domains.torusMeasure d))
  (F :
    StrongDual ℝ
      (↥(AnalysisBase.Sobolev.Cylinder.CylinderLp d T p) ×
        AnalysisBase.Sobolev.Cylinder.SobolevGraph d T q))
  (hF :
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
                x ∂AnalysisBase.Domains.torusMeasure d) :
  ‖F‖ ≤
    ‖MeasureTheory.MemLp.toLp f hf‖ + ‖MeasureTheory.MemLp.toLp a ha‖ +
        ∑ i, ‖MeasureTheory.MemLp.toLp (b i) ⋯‖ +
      ‖MeasureTheory.MemLp.toLp c hc‖ * (T⁻¹ * T ^ (1 - q.toReal⁻¹) + 2 * T ^ (1 - q.toReal⁻¹))
```

**Proof record:** [[Cylinder-Coefficient-Functional-Norm-Bound.proof]]

## Lean dependencies

- [[Cylinder-Initial-Trace]]
- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
- [[Torus-Measure]]
<!-- generated:end -->

---
type: "definition"
title: "The cylinder initial trace"
summary: "The initial trace of a cylinder Sobolev class is the Lp class on the torus of its representative reconstructed from the weak time derivative, at time zero; it is a bounded linear map."
tags: ["analysis", "sobolev-spaces", "traces"]
aliases: []
lean: ["AnalysisBase.Sobolev.CylinderTraceTheorem.initialSlice", "AnalysisBase.Sobolev.CylinderTrace.SpatialLp", "AnalysisBase.Sobolev.CylinderRepresentative.canonicalRep", "AnalysisBase.Sobolev.CylinderRepresentative.terminalTraceFun", "AnalysisBase.Sobolev.CylinderRepresentative.timeMean", "AnalysisBase.Sobolev.CylinderRepresentative.scalarTerminalPrimitive"]
task: ""
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $d\in\mathbb N$, $T>0$, and $1\le p\le\infty$. Write $\mu_{d,T}$ for the [[Cylinder-Measure|cylinder measure]] on $\mathbb R\times\mathbb T^d$, $m_{\mathbb T^d}$ for the [[Torus-Measure|Haar probability measure on the torus]], and $L^p(\mathbb T^d)=L^p(m_{\mathbb T^d})$ for the real spatial $L^p$ space. Let $u$ be in the [[Cylinder-Sobolev-Space|cylinder Sobolev graph]] $W^{1,p}(Q)$, with value class $u$ and weak time derivative $\partial_t u$, and fix representatives $f$ of $u$ and $g$ of $\partial_t u$ as functions on $\mathbb R\times\mathbb T^d$.

From $f$ and $g$ define, for $t\in\mathbb R$ and $x\in\mathbb T^d$,
$$
\begin{gathered}
P(t,x)=-\int_t^T g(s,x)\,ds,\qquad
\tau(x)=\frac1T\int_{(0,T)}\bigl(f(t,x)-P(t,x)\bigr)\,dt,\\
R(t,x)=\tau(x)+P(t,x),
\end{gathered}
$$
with oriented interval integrals. The initial trace $\operatorname{tr}_0u\in L^p(\mathbb T^d)$ is the class of the slice $x\mapsto R(0,x)$.

This slice is in $L^p(\mathbb T^d)$, so the class exists, and it doesn't depend on the chosen representatives $f,g$. The map $\operatorname{tr}_0:W^{1,p}(Q)\to L^p(\mathbb T^d)$ is linear and bounded, with
$$
\|\operatorname{tr}_0 u\|_{L^p(\mathbb T^d)}\le\bigl(T^{-1}T^{1-1/p}+2\,T^{1-1/p}\bigr)\,\|u\|_{W^{1,p}(Q)},
$$
where $1/\infty=0$ and $\|\cdot\|_{W^{1,p}(Q)}$ is the graph's maximum norm. These three facts are theorems of the library, listed under Behaviour, and not part of the definition.

Concretely, $\operatorname{tr}_0u$ is the class of
$$
x\mapsto\frac1T\int_{(0,T)}\Bigl(f(t,x)-\int_0^t g(s,x)\,ds\Bigr)\,dt .
$$

## Why it matters

The Sobolev graph is a space of almost-everywhere classes on the open cylinder, so the value of a representative at $t=0$ means nothing. The initial trace gives a meaning to the initial value, and pairing it with initial data gives the boundary term of a weak formulation in time, as in [[Cylinder-Coefficient-Functional]] and [[Cylinder-Coefficient-Functional-Norm-Bound]].

## Behaviour

The definition is `initialSlice u` in `AnalysisBase.Spec.Sobolev.CylinderTrace`. The rest is proved in `AnalysisBase.Sobolev.CylinderTraceTheorem`. There, `memLp_canonicalRep_initial_slice` proves that the slice $x\mapsto R(0,x)$ is in $L^p(\mathbb T^d)$ for $T\ge0$. For $s\in[0,T]$, the slice trace `sliceTrace hT p hs` is the bounded linear map $u\mapsto U(s)$, where $U$ is the canonical time representative (`sobolevTimeRep`): $U(s)$ is the class of $x\mapsto R(s,x)$ for $s\in[0,T]$ and $0$ otherwise. `initialTrace hT p` is `sliceTrace` at $s=0$, and `initialTrace_apply_eq_initialSlice` proves that, for $T>0$, `initialTrace hT p u = initialSlice u`. So $\operatorname{tr}_0$ is linear and bounded.

In the same module, `isTimeRepresentative_sobolevTimeRep` proves that, for $T>0$, $U$ is continuous on $[0,T]$ and $U(t)$ agrees with the slice $u(t,\cdot)$ for almost every $t\in(0,T)$. `sobolevTimeRep_unique` proves that every curve with these two properties agrees with $U$ on $[0,T]$, so $\operatorname{tr}_s$ does not depend on the chosen representatives $f,g$, and is evaluation at $s$ of the unique continuous representative. `norm_sliceTrace_apply_le` and `norm_sliceTrace_le` give the bound above, `norm_sliceTrace_sub_le` gives $\|\operatorname{tr}_tu-\operatorname{tr}_su\|\le|t-s|^{1-1/p}\|\partial_tu\|_{L^p}$, and `sliceTrace_c1` proves that on a $C^1$ spatially periodic test function $\varphi$ the slice trace is the class of $x\mapsto\varphi(s,x)$. `initialTrace` is `sliceTrace` at $s=0$, and `terminalTrace` is the same at $s=T$.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.9.2, Theorem 2 (Calculus in an abstract space), printed p. 302, takes a real Banach space $X$, $1\le p\le\infty$ and $u\in W^{1,p}(0,T;X)$. It states that (i) after redefinition on a null set $u\in C([0,T];X)$, (ii) $u(t)=u(s)+\int_s^tu'(r)\,dr$ for $0\le s\le t\le T$, and (iii) $\max_{0\le t\le T}\|u(t)\|\le C\|u\|_{W^{1,p}(0,T;X)}$, with $C$ depending only on $T$. This definition is that continuous representative for $X=L^p(\mathbb T^d)$, evaluated at $t=0$. The formula for $R$ is (ii) averaged over $t\in(0,T)$: $u(s)=\frac1T\int_0^T\bigl(u(t)-\int_s^tu'(r)\,dr\bigr)\,dt$. Evans proves the theorem by mollification and doesn't write this formula.

The settings differ in four ways. First, Evans's $u$ is a Bochner function of time with values in $X$, while here $u$ and $\partial_tu$ are classes on the product cylinder, and the time representative is built from the scalar slices $x\mapsto R(s,x)$. For $p<\infty$ the two descriptions correspond, but for $p=\infty$ a class in $L^\infty(\mu_{d,T})$ need not be a strongly measurable $L^\infty(\mathbb T^d)$-valued function, so the definition here doesn't pass through Evans's space. The continuity and the bound are proved directly in the library (`continuousOn_canonicalTimeRep`, `norm_sobolevTimeRep_le`). Second, the derivative in the graph is the weak time derivative against $C^1$ periodic tests of [[Cylinder-Sobolev-Space]], not Evans's $X$-valued weak derivative against $C_c^\infty(0,T)$. Third, Evans's norm is $\bigl(\int_0^T\|u\|^p+\|u'\|^p\bigr)^{1/p}$, while the graph norm here is a maximum and also includes the spatial derivatives. Fourth, Evans's constant is unspecified, while the constant here is the explicit one above and is not claimed optimal.

The Lean names are: `SpatialLp d p` for $L^p(\mathbb T^d)$; `scalarTerminalPrimitive T g` for $P$; `timeMean T` for $h\mapsto T^{-1}\int_{(0,T)}h(t,\cdot)\,dt$; `terminalTraceFun T f g` for $\tau$; `canonicalRep T f g` for $R$; and `initialSlice u` for $\operatorname{tr}_0u$, with $f$ and $g$ the coercions of `u.1 none` and `u.1 (some none)`. All six are in `AnalysisBase.Spec.Sobolev.CylinderTrace`. The name `terminalTraceFun` reflects that $R(T,\cdot)=\tau$, since $P(T,\cdot)=0$.

`initialSlice u` is `if h : MemLp (fun x => canonicalRep T f g (0, x)) p (torusMeasure d) then h.toLp _ else 0`. The guard is there only so that the definition needs no proof, and it is not a vacuity: `memLp_canonicalRep_initial_slice` proves that it holds for every `u` in the graph when $T\ge0$, so the `else` branch is never taken. The definition doesn't take `hT`, and the statements that use it assume $T>0$. The bounded linear map of the library, `initialTrace hT p`, agrees with it by `initialTrace_apply_eq_initialSlice`, so a statement may use either.

The time integral in `timeMean` is a Bochner integral, which Lean sets to $0$ where $t\mapsto f(t,x)-P(t,x)$ isn't integrable, and $P$ is an interval integral with the same convention. For $f,g\in L^p(\mu_{d,T})$ these integrals exist for almost every $x$, so the convention changes $R(s,\cdot)$ only on a null set, and doesn't affect the class $U(s)$. The exponent $1-1/p$ is `1 - p.toReal⁻¹`, which is $1$ at $p=\infty$. The cylinder measure isn't normalized in time, which is why powers of $T$ appear. No initial or terminal condition is imposed on $u$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.CylinderTraceTheorem.initialSlice`, in `AnalysisBase.Spec.Sobolev.CylinderTrace`

```lean
AnalysisBase.Sobolev.CylinderTraceTheorem.initialSlice {d : ℕ} {T : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p) :
  ↥(AnalysisBase.Sobolev.CylinderTrace.SpatialLp d p)
```

## Lean dependencies

- [[Cylinder-Sobolev-Space]]
- [[Torus-Measure]]
<!-- generated:end -->

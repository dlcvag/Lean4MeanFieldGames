---
type: "theorem"
title: "The elementary processes are dense in V(S, T)"
summary: "For a finite measure P, the closure of the elementary processes in L²(dt ⊗ P) on [S, T] × Ω is the class V(S, T) of jointly measurable, adapted, square integrable processes (Øksendal, Steps 1–3 of Section 3.1)."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["Oksendal Section 3.1 Steps 1-3", "density of elementary processes"]
lean: ["AnalysisBase.Stochastic.elementaryClosure_eq_itoClass"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoDensity"
task: "OKSENDAL-ELEMENTARY-PROCESSES-DENSE"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a finite measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $0\le S\le T$. The closure of the elementary processes ([[Elementary-Processes]]) in $L^2(dt\otimes P)$ on $[S,T]\times\Omega$ is the class $\mathcal V(S,T)$ ([[Ito-Class]]). That is, for every jointly measurable adapted process $f$ with $E\int_S^T f(t,\omega)^2\,dt<\infty$ there are elementary processes $\varphi_n$ with
$$
E\Bigl[\int_S^T\bigl(f(t,\omega)-\varphi_n(t,\omega)\bigr)^2\,dt\Bigr]\longrightarrow0,
$$
and conversely every such limit has a jointly measurable adapted representative.

## Why it matters

This is what Øksendal's Steps 1–3 prove, and what lets Definition 3.1.6 integrate every $f\in\mathcal V(S,T)$: the Itô integral is defined on the closure of the elementary processes ([[Ito-Integral]]), and this theorem says that the closure is all of $\mathcal V(S,T)$. The Itô isometry and the continuity of the integral on $\mathcal V(S,T)$ follow ([[Ito-Isometry]]).

## Proof idea

One inclusion is [[Ito-Class-Closed]]. For the other, truncation reduces to bounded $f$ (Step 3, by dominated convergence). Øksendal's Step 2 smooths a bounded $f$ in time, $g_n(t,\omega)=\int_0^t\psi_n(s-t)f(s,\omega)\,ds$. He notes that the $\mathcal F_t$-measurability of $g_n(t,\cdot)$ is a subtle point and refers to Karatzas and Shreve, because it needs more than adaptedness, namely progressive measurability. The proof here follows Karatzas and Shreve's argument for measurable adapted processes (*Brownian Motion and Stochastic Calculus*, proof of Lemma 3.2.4). Extend $f$ by $0$ outside $[S,T]$ and sample it along a shifted grid of mesh $\delta$, $\varphi^{\delta,s}(t,\omega)=f(s+\delta\lfloor(t-s)/\delta\rfloor,\omega)$. Each $\varphi^{\delta,s}$ is elementary and adapted, because it uses only values of $f$ at grid times at or before $t$. Averaged over the shift $s\in(0,\delta]$, the error $E\int_S^T(f-\varphi^{\delta,s})^2\,dt$ is at most the average over $r\in[0,\delta)$ of $E\int|f(t-r)-f(t)|^2\,dt$, which tends to $0$ with $\delta$ by the continuity of translations in $L^2(dt)$ and dominated convergence in $\omega$. So for a small mesh some shift gives an elementary process as close to $f$ as wanted.

## Fidelity

Øksendal (6th edition), Section 3.1, printed pp. 26–28, proves this in three approximation steps, each in the norm of $L^2([S,T]\times\Omega)$ and within $\mathcal V$. Step 1: a bounded $g\in\mathcal V$ with continuous paths is a limit of elementary $\varphi_n$, that is, $E[\int_S^T(g-\varphi_n)^2\,dt]\to0$. Step 2: a bounded $h\in\mathcal V$ is a limit of bounded $g_n\in\mathcal V$ with continuous paths, $E[\int_S^T(h-g_n)^2\,dt]\to0$. Step 3: any $f\in\mathcal V$ is a limit of bounded $h_n\in\mathcal V$, $E[\int_S^T(f-h_n)^2\,dt]\to0$. Together they give elementary $\varphi_n\in\mathcal V$ with $E[\int_S^T|f-\varphi_n|^2\,dt]\to0$.

Differences:

- **One statement.** The three steps are stated together, as the density of the elementary processes, which is what the construction uses. The intermediate steps are not stated separately.
- **Both inclusions.** The book needs only the density. The equality also contains [[Ito-Class-Closed]].
- **Finite measure.** Øksendal's $P$ is a probability measure. Here $P$ is any finite measure, which keeps the generators square integrable.
- **No Brownian motion.** The density is a statement about processes and the filtration only.
- **Step 2.** The book refers to Karatzas and Shreve for the measurability of the smoothed process. The statement proved here is unaffected by how that point is handled.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoDensity`

**Lean:** `AnalysisBase.Stochastic.elementaryClosure_eq_itoClass`, in `AnalysisBase.Stochastic.ItoDensity`

```lean
AnalysisBase.Stochastic.elementaryClosure_eq_itoClass.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  (ℱ : MeasureTheory.Filtration NNReal mΩ) (P : MeasureTheory.Measure Ω)
  [MeasureTheory.IsFiniteMeasure P] (S T : NNReal) :
  AnalysisBase.Stochastic.elementaryClosure ℱ P S T = AnalysisBase.Stochastic.itoClass ℱ P S T
```

**Proof record:** [[Elementary-Processes-Dense.proof]]

## Lean dependencies

- [[Elementary-Processes]]
- [[Ito-Class]]
<!-- generated:end -->

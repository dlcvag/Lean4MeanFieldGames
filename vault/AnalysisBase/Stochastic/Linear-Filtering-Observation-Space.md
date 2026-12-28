---
type: "theorem"
title: "In the linear filtering problem the closed span of the observations is the set of their stochastic integrals"
summary: "In the one-dimensional linear filtering problem, the closure L(Z, T) in L²(P) of the linear combinations c_0 + c_1 Z_{t_1} + … + c_k Z_{t_k}, t_i ≤ T, is the set of the random variables c_0 + ∫_0^T f(t) dZ_t with f ∈ L²[0, T] and c_0 ∈ ℝ (Øksendal, Lemma 6.2.4)."
tags: ["analysis", "stochastic", "filtering", "kalman-bucy", "oksendal"]
aliases: ["Oksendal Lemma 6.2.4", "L(Z, T)"]
lean: ["AnalysisBase.Stochastic.IsLinearFilteringProblem.mem_closure_span_observations_iff"]
challenge: "Challenges.AnalysisBase.Stochastic.LinearFilteringObservationSpace"
task: "OKSENDAL-LINEAR-FILTERING-OBSERVATION-SPACE"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X$, $Z$, $U$, $V$, $F$, $C$, $G$, $D$ form a one-dimensional linear filtering problem ([[Linear-Filtering-Problem]]) on a probability space: $dX_t=F(t)X_t\,dt+C(t)\,dU_t$ and $dZ_t=G(t)X_t\,dt+D(t)\,dV_t$, $Z_0=0$. For $T\ge0$ let $L(Z,T)$ be the closure in $L^2(P)$ of the linear combinations
$$c_0+c_1Z_{t_1}+\dots+c_kZ_{t_k},\qquad 0\le t_i\le T,\ c_j\in\mathbb R .$$
Then
$$L(Z,T)=\Big\{c_0+\int_0^Tf(t)\,dZ_t \;:\; f\in L^2[0,T],\ c_0\in\mathbb R\Big\},$$
where $\int_0^Tf\,dZ=\int_0^Tf(t)G(t)X_t\,dt+\int_0^Tf(t)D(t)\,dV_t$.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]]. The stochastic integrals are Itô integrals in the sense of [[Ito-Integral]].

## Why it matters

It is the first step towards the innovation process (Step 2 of the book's solution of the filtering problem): every element of $L(Z,T)$, and so the best estimate $\hat X_t=E[X_t\mid\mathcal G_t]$ ([[Gaussian-Linear-Estimate]], [[Linear-Filtering-Gaussian-Process]]), is a constant plus a stochastic integral of a deterministic function against the observations. Lemma 6.2.5 uses it to show that the innovation process $N_t=Z_t-\int_0^tG\hat X\,ds$ spans the same space as $Z$.

## Proof idea

The book's proof. Write $N(Z,T)$ for the right-hand side. For $f\in L^2[0,T]$,
$$A_0\int_0^Tf^2\,dt\le E\Big[\Big(\int_0^Tf\,dZ\Big)^2\Big]\le A_2\int_0^Tf^2\,dt \tag{6.2.11}$$
with constants $A_0,A_2>0$ independent of $f$: the upper bound by the Cauchy–Schwarz inequality and the Itô isometry, the lower bound because $|D|$ is bounded away from $0$ and the cross term $E[\int fGX\,dt\int fD\,dV]$ vanishes, $X$ being independent of $V$. Then

1. $N(Z,T)\subset L(Z,T)$: for a step function $f=\sum_jc_j\mathbf 1_{[t_j,t_{j+1})}$, $\int_0^Tf\,dZ=\sum_jc_j(Z_{t_{j+1}}-Z_{t_j})$, and step functions are dense in $L^2[0,T]$, so the upper bound passes to every $f$ (the book uses continuous $f$ and Riemann sums);
2. $N(Z,T)$ contains every $c_0+c_1Z_{t_1}+\dots+c_kZ_{t_k}$, since $Z_t=\int_0^T\mathbf 1_{[0,t)}\,dZ$;
3. $N(Z,T)$ is closed in $L^2(P)$, by the lower bound and the completeness of $L^2[0,T]$.

The Lean proof follows these steps in the language of continuous linear maps. $\int_0^Tf\,dZ$ is written out as above (`observationIntegral`); it is linear in $f$ up to null sets, and $\int_0^T\mathbf 1_{[0,b)}\,dZ=Z_b$ for $b\le T$. The estimate (6.2.11) is proved in the form: $\|\int_0^Tf\,dZ\|_{L^2(P)}\le K\|f\|_{L^2[0,T]}$, and both $|c_0|$ and $\|f\|_{L^2[0,T]}$ are at most $K\|c_0+\int_0^Tf\,dZ\|_{L^2(P)}$. For the lower bound the cross term vanishes because $X_t$ is orthogonal to every $\xi$ that is orthogonal to $X_0$ and to the $U_s$ (the argument of [[Linear-Filtering-Gaussian-Process]]), and $\int_0^TfD\,dV$ is such a $\xi$, since $V$ is independent of $X_0$ and of $U$. The variance of $c_0+\int_0^Tf\,dZ$ is then at least $\int_0^Tf^2D^2\,dt$, which bounds $f$, and the mean bounds $c_0$. So $\Phi(c_0,f)=c_0+\int_0^Tf\,dZ$ is a continuous linear map from $\mathbb R\times L^2[0,T]$ to $L^2(P)$ that is bounded below, and its range is closed (Mathlib's `AntilipschitzWith.isClosed_range`). The range contains $1$ and the $Z_t$, $t\le T$, hence $L(Z,T)$ (steps 2 and 3). Conversely, step functions are dense in $L^2[0,T]$ (`exists_sum_indicator_Ico_mul_sub_eLpNorm_lt`) and $\Phi$ maps them into the span of $1$ and the $Z_t$, so by continuity the range lies in $L(Z,T)$ (step 1).

## Fidelity

Øksendal (6th edition), Lemma 6.2.4, printed p. 93: "$L(Z,T)=\{c_0+\int_0^Tf(t)dZ_t;\ f\in L^2[0,T],\ c_0\in\mathbb R\}$", with $L(Z,T)$ defined at the start of Step 2 (p. 92) as "the closure in $L^2(P)$ of all linear combinations $c_0+c_1Z_{t_1}+\dots+c_kZ_{t_k}$; $0\le t_i\le T$, $c_j\in\mathbb R$". Differences, to be confirmed by the owner:

- The setting is [[Linear-Filtering-Problem]], with the differences recorded there. $P$ is a probability measure, as on p. 86.
- $L(Z,T)$ is the topological closure, in Mathlib's `Lp ℝ 2 P`, of the span of the classes almost everywhere equal to $1$ or to some $Z_t$, $t\le T$. Each $Z_t$ is square integrable in this setting (a lemma of the proof of [[Linear-Filtering-Gaussian-Process]]), so every combination of the book is there.
- The statement is a membership criterion: $Y\in L(Z,T)$ if and only if $Y=c_0+\int_0^Tf\,dZ$ almost surely for some $c_0$ and $f$, which is the equality of the two sets of classes.
- $\int_0^Tf\,dZ$ is written out as $\int_0^Tf(t)G(t)X_t\,dt+\int_0^Tf(t)D(t)\,dV_t$, as the book does on p. 93 when it proves (6.2.11): the integral against the Itô process $Z$. The first integral is taken path by path (a Bochner integral, which almost every continuous path makes a genuine one); the second is the Itô integral of Definition 3.1.6 (`itoIntegral`), since $fD$ is deterministic and in $\mathcal V(0,T)$.
- $f\in L^2[0,T]$ is `MemLp f 2 (timeVolume 0 T)`, as in the challenges of Section 4.3. Both integrals depend only on the class of $f$: the Itô integral of an integrand depends only on its class in $L^2(dt\otimes P)$ (`itoIntegral_congr_ae`), and the path integral does not change at all (`observationIntegral_congr_ae`).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearFilteringObservationSpace`

**Lean:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.mem_closure_span_observations_iff`, in `AnalysisBase.Stochastic.LinearFilteringObservationSpace`

```lean
AnalysisBase.Stochastic.IsLinearFilteringProblem.mem_closure_span_observations_iff.{u_1}
  {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {X Z U V : NNReal → Ω → ℝ} {F C G D : NNReal → ℝ}
  {ℱ : MeasureTheory.Filtration NNReal mΩ}
  (h : AnalysisBase.Stochastic.IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : NNReal)
  (Y : ↥(MeasureTheory.Lp ℝ 2 P)) :
  Y ∈ (Submodule.span ℝ {W | (↑↑W =ᵐ[P] fun x => 1) ∨ ∃ t ≤ T, ↑↑W =ᵐ[P] Z t}).topologicalClosure ↔
    ∃ c₀ f,
      MeasureTheory.MemLp f 2 (AnalysisBase.Stochastic.timeVolume 0 T) ∧
        ↑↑Y =ᵐ[P] fun ω =>
          c₀ +
            (∫ (t : NNReal), f t * G t * X t ω ∂AnalysisBase.Stochastic.timeVolume 0 T +
              ↑↑(AnalysisBase.Stochastic.itoIntegral V ℱ P 0 T fun t x => f t * D t) ω)
```

**Proof record:** [[Linear-Filtering-Observation-Space.proof]]

## Lean dependencies

- [[Ito-Class]]
- [[Ito-Integral]]
- [[Linear-Filtering-Problem]]
<!-- generated:end -->

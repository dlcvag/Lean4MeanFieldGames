---
type: "theorem"
title: "The finite-dimensional laws of Brownian motion"
summary: "For times 0 = t_0 < t_1 < … < t_k and Borel sets F_1, …, F_k of ℝⁿ, an n-dimensional pre-Brownian motion started at x satisfies P(B_{t_1} ∈ F_1, …, B_{t_k} ∈ F_k) = ∫_{F_1 × ⋯ × F_k} p(t_1, x, x_1) p(t_2 − t_1, x_1, x_2) ⋯ p(t_k − t_{k−1}, x_{k−1}, x_k) dx_1 ⋯ dx_k."
tags: ["analysis", "stochastic", "brownian-motion", "oksendal"]
aliases: ["Oksendal (2.2.2)", "Finite-dimensional distributions of Brownian motion", "Joint laws of Brownian motion"]
lean: ["AnalysisBase.Stochastic.IsPreBrownianMotion.measure_forall_mem_eq_lintegral"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotionTransition"
task: "OKSENDAL-BROWNIAN-MOTION-FINITE-DIMENSIONAL-LAWS"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be an $n$-dimensional pre-Brownian motion started at $x\in\mathbb R^n$ under a measure $P$ ([[Brownian-Motion]]), and let $p$ be the transition density of [[Transition-Density]]. Let $k\in\mathbb N$, let $0=t_0 < t_1 < \cdots < t_k$ be times, and let $F_1,\dots,F_k$ be Borel subsets of $\mathbb R^n$. Then
$$
P\bigl(B_{t_1}\in F_1,\dots,B_{t_k}\in F_k\bigr)
=\int_{F_1\times\cdots\times F_k}p(t_1-t_0,x_0,x_1)\,p(t_2-t_1,x_1,x_2)\cdots p(t_k-t_{k-1},x_{k-1},x_k)\,dx_1\cdots dx_k,
$$
where $x_0=x$ is the starting point and $dx_1\cdots dx_k$ is Lebesgue measure on $(\mathbb R^n)^k$.

## Why it matters

This is Øksendal's (2.2.2), the formula by which the book defines Brownian motion (Definition 2.2.1). Here Brownian motion is defined by its coordinates ([[Brownian-Motion]]), and the theorem shows that such a process has the book's finite-dimensional laws, so every result the book derives from (2.2.2) applies to it. The product of transition densities is also the Markov property in its simplest form: from each position $x_{j-1}$ the motion moves on with the density $p(t_j-t_{j-1},x_{j-1},\cdot)$, whatever happened before.

## Proof idea

The increments $Z_j=B_{t_j}-B_{t_{j-1}}$, $j=1,\dots,k$, are independent ([[Brownian-Motion-Independent-Increments]], `IsPreBrownianMotion.hasIndepIncrements`), and $Z_j$ has the density $p(t_j-t_{j-1},0,\cdot)$ ([[Brownian-Motion-Transition-Density]], `IsPreBrownianMotion.map_sub_eq_withDensity`). So the law of $(Z_1,\dots,Z_k)$ is the product of their laws (Mathlib's `iIndepFun.map_fun_eq_pi_map`), which has the product density $h(z)=\prod_jp(t_j-t_{j-1},0,z_j)$ (`AnalysisBase.Stochastic.Upstream.pi_withDensity`).

Since $t_0=0$ and $B_0=x$ almost surely ([[Brownian-Motion-Start]]), the values telescope: almost surely $B_{t_j}=x+Z_1+\cdots+Z_j$ for every $j$ (`partialSumsFrom_sub_eq`). So $(B_{t_1},\dots,B_{t_k})=\Phi_x(Z_1,\dots,Z_k)$, where $\Phi_x(z)=(x+z_1,\,x+z_1+z_2,\,\dots)$ is the walk started at $x$ with steps $z$ (`partialSumsFrom`).

The walk preserves Lebesgue measure on $(\mathbb R^n)^k$, for every starting point (`measurePreserving_partialSumsFrom`). By induction on $k$: splitting off the first step, $\Phi_x(z_1,z')=(x+z_1,\Phi_{x+z_1}(z'))$; the translation $z_1\mapsto x+z_1$ preserves Lebesgue measure, and for each $z_1$ the map $\Phi_{x+z_1}$ preserves it by induction, so the skew product preserves the product measure (Mathlib's `MeasurePreserving.skew_product`). No determinant is computed. The inverse of $\Phi_x$ takes successive differences, $y\mapsto(y_1-x,\,y_2-y_1,\,\dots)$ (`partialSumsFrom_sub_cons`), so the image of $h(z)\,dz$ under $\Phi_x$ is $h(y_1-x,y_2-y_1,\dots)\,dy$ (`map_partialSumsFrom_withDensity`). Since $p(s,0,y-x')=p(s,x',y)$ (`transitionDensity_zero_sub`), this density is the integrand of (2.2.2). Finally the event is the preimage of the box $F_1\times\cdots\times F_k$ under $(B_{t_1},\dots,B_{t_k})$.

## Fidelity

Øksendal (6th edition), Section 2.2, printed p. 12. For $0\le t_1\le t_2\le\cdots\le t_k$ the book defines the measure $\nu_{t_1,\dots,t_k}$ on $\mathbb R^{nk}$ by $\nu_{t_1,\dots,t_k}(F_1\times\cdots\times F_k)=\int_{F_1\times\cdots\times F_k}p(t_1,x,x_1)p(t_2-t_1,x_1,x_2)\cdots p(t_k-t_{k-1},x_{k-1},x_k)\,dx_1\cdots dx_k$ (2.2.1), with respect to Lebesgue measure, and with $p(0,x,y)\,dy$ read as the unit mass $\delta_x$. Kolmogorov's theorem then gives a space $(\Omega,\mathcal F,P^x)$ and a process $\{B_t\}_{t\ge0}$ with these laws, $P^x(B_{t_1}\in F_1,\cdots,B_{t_k}\in F_k)=\int_{F_1\times\cdots\times F_k}p(t_1,x,x_1)\cdots p(t_k-t_{k-1},x_{k-1},x_k)\,dx_1\dots dx_k$ (2.2.2). Definition 2.2.1 names any such process a Brownian motion starting at $x$, and notes that $P^x(B_0=x)=1$.

Differences:

- **Strict times: a restriction of the formal statement.** The theorem takes $0=t_0<t_1<\cdots<t_k$, `StrictMono t` with `t 0 = 0`, where the book allows $0\le t_1\le\cdots\le t_k$. The density form cannot express the remaining cases. When $t_j=t_{j-1}$, or $t_1=0$, the book's factor $p(0,x_{j-1},x_j)\,dx_j$ is its convention $\delta_{x_{j-1}}(x_j)$, a point mass, which has no density with respect to Lebesgue measure; and `transitionDensity n 0` is a junk value, $0$ for $n\ge1$, which would make the right side $0$. Those cases follow from the strict one, as the book's convention intends, and are not formalized: if $t_j=t_{j-1}$ with $j\ge2$, then $B_{t_j}=B_{t_{j-1}}$ and the point mass sets $x_j=x_{j-1}$, so both sides are those of the shorter list of times with $F_{j-1}$ replaced by $F_{j-1}\cap F_j$; if $t_1=0$, then $B_{t_1}=B_0=x$ almost surely ([[Brownian-Motion-Start]]) and the point mass sets $x_1=x$, so both sides are $\mathbf 1_{F_1}(x)$ times those of the list $t_2,\dots,t_k$, still started at $x$.
- **Measurable sets.** The sets `F j` are measurable, that is Borel subsets of $\mathbb R^n$. The book leaves this implicit; the integral needs it.
- **Indexing.** Lean counts from $0$. The book's times $t_1,\dots,t_k$ are `t 1, …, t k`, written `t j.succ` for `j : Fin k`, and `t 0 = 0` is the time $t_0$. The sets $F_1,\dots,F_k$ are `F 0, …, F (k - 1)`, and the variables $x_1,\dots,x_k$ are `y 0, …, y (k - 1)`. The sequence `Fin.cons x y` is $(x_0,x_1,\dots,x_k)$ with $x_0=x$, so the factor with index `j` is $p(t_{j+1}-t_j,x_j,x_{j+1})$, and the first factor is the book's $p(t_1,x,x_1)$.
- **Time differences.** `(t j.succ - t j.castSucc : ℝ)` subtracts the two times as real numbers, $t_{j+1}-t_j>0$, not with the truncated subtraction of `ℝ≥0`.
- **Lebesgue measure.** `volume` on `EuclideanSpace ℝ (Fin n)` is Lebesgue measure on $\mathbb R^n$, the product of one-dimensional Lebesgue measures under the coordinates (Mathlib's `PiLp.volume_preserving_toLp`), and on `Fin k → EuclideanSpace ℝ (Fin n)` it is the product of $k$ copies, Lebesgue measure on $(\mathbb R^n)^k=\mathbb R^{nk}$, the book's $dx_1\cdots dx_k$. `Set.univ.pi F` is the box $F_1\times\cdots\times F_k$.
- **The integral.** The right side is a lower Lebesgue integral of `ENNReal.ofReal` of the integrand. The integrand is positive, so this is the book's integral.
- **(2.2.1) and (2.2.2).** The book defines the measures $\nu_{t_1,\dots,t_k}$ by (2.2.1) on boxes and extends them to unordered times by (K1). The theorem is (2.2.2), the probability of the event, for boxes. The proof shows more, that the law of $(B_{t_1},\dots,B_{t_k})$ is the measure with this density on every Borel set of $\mathbb R^{nk}$, but the statement keeps the book's form.
- **The measure.** $P$ is any measure under which $B$ is a pre-Brownian motion started at $x$, and plays the role of the book's $P^x$; it is a probability measure ([[Brownian-Motion-Start]]). Only laws are used, so the theorem holds for a pre-Brownian motion, which covers a Brownian motion.
- **The case $k=0$.** With no times, the event is all of $\Omega$ and the integrand is the empty product $1$ on a one-point space, so both sides are $1$.
- **Route.** The book takes (2.2.2) as the definition of Brownian motion. Here it is derived from the coordinate form of [[Brownian-Motion]], through independent increments and the walk, so the theorem proves that the coordinate definition gives the book's Brownian motion. The converse, that (2.2.2) implies the coordinate form, is (2.2.15) in the book. It is proved in [[Brownian-Motion-Coordinates]], for a process with measurable values that is at $x$ at time $0$ almost surely.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotionTransition`

**Lean:** `AnalysisBase.Stochastic.IsPreBrownianMotion.measure_forall_mem_eq_lintegral`, in `AnalysisBase.Stochastic.BrownianMotionTransition`

```lean
AnalysisBase.Stochastic.IsPreBrownianMotion.measure_forall_mem_eq_lintegral.{u_1} {Ω : Type u_1}
  [MeasurableSpace Ω] {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  {x : EuclideanSpace ℝ (Fin n)} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsPreBrownianMotion B x P) {k : ℕ} {t : Fin (k + 1) → NNReal}
  (ht : StrictMono t) (ht0 : t 0 = 0) {F : Fin k → Set (EuclideanSpace ℝ (Fin n))}
  (hF : ∀ (j : Fin k), MeasurableSet (F j)) :
  P {ω | ∀ (j : Fin k), B (t j.succ) ω ∈ F j} =
    ∫⁻ (y : Fin k → EuclideanSpace ℝ (Fin n)) in Set.univ.pi F,
      ∏ j,
        ENNReal.ofReal
          (AnalysisBase.Stochastic.transitionDensity n (↑(t j.succ) - ↑(t j.castSucc))
            (Fin.cons x y j.castSucc) (y j))
```

**Proof record:** [[Brownian-Motion-Finite-Dimensional-Laws.proof]]

## Lean dependencies

- [[Brownian-Motion]]
- [[Transition-Density]]
<!-- generated:end -->

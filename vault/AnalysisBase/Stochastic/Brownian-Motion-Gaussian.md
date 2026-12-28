---
type: "theorem"
title: "Brownian motion is a Gaussian process"
summary: "An n-dimensional pre-Brownian motion started at x is a Gaussian process; cov(B_s^(i), B_t^(j)) = min(s, t) if i = j and 0 otherwise; and for any times t_1, …, t_k the vector (B_{t_a}^(i)) is multinormal with mean (x, …, x) and covariance min(t_a, t_b) δ_ij."
tags: ["analysis", "stochastic", "brownian-motion", "oksendal"]
aliases: ["Oksendal (2.2.3)", "Oksendal (2.2.6)", "Oksendal (2.2.7)", "Brownian motion is a Gaussian process"]
lean: ["AnalysisBase.Stochastic.IsPreBrownianMotion.isGaussianProcess", "AnalysisBase.Stochastic.IsPreBrownianMotion.covariance_eval_coord", "AnalysisBase.Stochastic.IsPreBrownianMotion.hasLaw_multivariateGaussian"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotionGaussian"
task: "OKSENDAL-BROWNIAN-MOTION-GAUSSIAN"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be an $n$-dimensional pre-Brownian motion started at $x\in\mathbb R^n$ under a measure $P$ ([[Brownian-Motion]]).

1. **$B$ is a Gaussian process.** For every finite set $I\subset[0,\infty)$ of times, the random vector $(B_s)_{s\in I}$, with values in $(\mathbb R^n)^I$, has a Gaussian law: its image under every continuous linear functional is a real Gaussian law, possibly degenerate.
2. **Covariances of the coordinates.** For all times $s,t\ge0$ and coordinates $i,j\in\{1,\dots,n\}$,
$$
\operatorname{Cov}\bigl(B_s^{(i)},B_t^{(j)}\bigr)=\begin{cases}\min(s,t)&i=j,\\0&i\ne j.\end{cases}
$$
3. **The multinormal law.** For every $k\in\mathbb N$ and all times $t_1,\dots,t_k\ge0$, in any order and possibly repeated, the random vector $Z=\bigl(B_{t_a}^{(i)}\bigr)_{(a,i)}$, indexed by the pairs $(a,i)\in\{1,\dots,k\}\times\{1,\dots,n\}$ and valued in the Euclidean space $\mathbb R^{\{1,\dots,k\}\times\{1,\dots,n\}}$, has the multivariate normal law $N(M,C)$ with mean and covariance matrix
$$
M_{(a,i)}=x_i,\qquad C_{(a,i),(b,j)}=\begin{cases}\min(t_a,t_b)&i=j,\\0&i\ne j.\end{cases}
$$

## Why it matters

These are properties (i), (2.2.3) and (2.2.6)–(2.2.7), of Øksendal's Section 2.2. They describe every finite-dimensional law of Brownian motion, and give the moment formulas (2.2.8)–(2.2.10) (see [[Brownian-Motion-Mean]], [[Brownian-Motion-Covariance]] and [[Brownian-Motion-Increment-Second-Moment]]). Joint Gaussianity and the covariances are also what prove that the increments are independent, (2.2.11), in [[Brownian-Motion-Independent-Increments]].

## Proof idea

For each coordinate $i$, $W^i=B^{(i)}-x_i$ is a real pre-Brownian motion, so a Gaussian process (Mathlib's `IsPreBrownianReal.isGaussianProcess`). Fix a finite set $I$ of times. The $n$ random vectors $\bigl(W^i_s\bigr)_{s\in I}$ are Gaussian. They are functions of the $n$ coordinate paths, which are independent, so they are independent. Independent Gaussian vectors are jointly Gaussian (Mathlib's `iIndepFun.hasGaussianLaw`). Rearranging the coordinates is a continuous linear map, and adding the constant $x$ keeps a law Gaussian, so $(B_s)_{s\in I}$ is Gaussian.

For the covariances with $i=j$, subtracting the constant $x_i$ changes no covariance, and Mathlib's `IsPreBrownianReal.covariance_eval` gives $\operatorname{Cov}(W^i_s,W^i_t)=\min(s,t)$. For $i\ne j$ the two coordinates are independent, and both have finite second moments, so their covariance is $0$.

For the multinormal law, $Z$ is a linear image of a finite-dimensional marginal of $B$, so it is Gaussian. A Gaussian measure on a Euclidean space is determined by its mean and its covariance bilinear form (Mathlib's `IsGaussian.ext`). The mean of $Z$ is computed coordinate by coordinate. Its covariance form is $(u,v)\mapsto\sum_{p,q}u_pv_qC_{pq}$, by item 2. Mathlib's `multivariateGaussian M C` is $N(M,C)$ only when $C$ is positive semidefinite, and is the Dirac mass at $M$ otherwise, so the proof shows that $C$ is positive semidefinite. It does so without any matrix analysis, because $C$ is the covariance matrix of $Z$: $u^{\mathsf T}Cu=\operatorname{Var}\langle u,Z\rangle\ge0$.

## Fidelity

Øksendal (6th edition), Section 2.2, property (i), printed p. 13: Brownian motion is a Gaussian process: for all $0\le t_1\le\cdots\le t_k$ the vector $Z=(B_{t_1},\dots,B_{t_k})\in\mathbb R^{nk}$ is multinormal. He means that there are $M\in\mathbb R^{nk}$ and a non-negative definite $C$ with $E^x\exp\bigl(i\sum_j u_jZ_j\bigr)=\exp\bigl(-\tfrac12\sum_{j,m}u_jc_{jm}u_m+i\sum_j u_jM_j\bigr)$, (2.2.3). He then computes $M=E^x[Z]=(x,x,\dots,x)$, (2.2.6), and the block matrix $C$ of (2.2.7), whose block $(a,b)$ is $t_{\min(a,b)}I_n$.

Differences:

- **Times.** Item 3 allows any times $t_1,\dots,t_k\ge0$, unordered and possibly repeated. For ordered times $\min(t_a,t_b)I_n=t_{\min(a,b)}I_n$, so the statement contains the book's and is stronger. Item 1 is Mathlib's `IsGaussianProcess`, which asks for a Gaussian law at every finite set of times.
- **Indexing.** Øksendal lists $Z\in\mathbb R^{nk}$ block by block. Here a coordinate of $Z$ is a pair $(a,i)$, and $Z$ lives in `EuclideanSpace ℝ (Fin k × Fin n)`, with indices from $0$ in Lean. The pair $(a,i)$ is the book's coordinate $(a-1)n+i$, and under this relabelling the mean and the matrix are (2.2.6) and (2.2.7).
- **The matrix is a genuine covariance matrix.** Mathlib's `multivariateGaussian M C` is defined for every square matrix $C$. When $C$ is not positive semidefinite it is the Dirac mass at $M$, since $C^{1/2}$ is then taken to be $0$. Here $C$ is positive semidefinite, as the proof shows by $u^{\mathsf T}Cu=\operatorname{Var}\langle u,Z\rangle\ge0$, so item 3 asserts the genuine normal law $N(M,C)$.
- **Multinormality.** The book defines it by the characteristic function (2.2.3). Item 3 says that $P\circ Z^{-1}$ is Mathlib's `multivariateGaussian M C`, the image of the standard Gaussian under $y\mapsto M+C^{1/2}y$. Since $C$ is positive semidefinite, its characteristic function is $\exp\bigl(i\langle u,M\rangle-\tfrac12u^{\mathsf T}Cu\bigr)$ (Mathlib's `charFun_multivariateGaussian`), which is (2.2.3). Item 1 uses Mathlib's `IsGaussian`, which says that every continuous linear functional has a real Gaussian law. That is equivalent to the characteristic-function form (Mathlib's `isGaussian_iff_charFun_eq`).
- **What is not stated separately.** (2.2.4) and (2.2.5) say that the parameters of a multinormal law are its mean and covariance. They are facts about Gaussian laws (Øksendal's Appendix A), not about Brownian motion, and are not stated here. Item 2 states the entries of (2.2.7) directly, as covariances.
- **Route.** The book computes the characteristic function from the joint laws (2.2.2). The proof here starts from the coordinate form (2.2.15) of the definition, as [[Brownian-Motion]] explains.
- **Starting point and continuity.** Øksendal's $E^x$ is the integral against $P$ for the process started at $x$, as in [[Brownian-Motion]]. Only laws are used, so everything is stated for a pre-Brownian motion, which covers a Brownian motion.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotionGaussian`

**Lean:** `AnalysisBase.Stochastic.IsPreBrownianMotion.isGaussianProcess`, in `AnalysisBase.Stochastic.BrownianMotionGaussian`

```lean
AnalysisBase.Stochastic.IsPreBrownianMotion.isGaussianProcess.{u_1} {Ω : Type u_1}
  [MeasurableSpace Ω] {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  {x : EuclideanSpace ℝ (Fin n)} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsPreBrownianMotion B x P) : ProbabilityTheory.IsGaussianProcess B P
```

**Proof record:** [[Brownian-Motion-Gaussian.proof]]

## Lean dependencies

- [[Brownian-Motion]]
<!-- generated:end -->

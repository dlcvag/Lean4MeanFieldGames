---
type: "theorem"
title: "Kolmogorov's continuity theorem"
summary: "A process in ℝⁿ with measurable values such that, on every [0, T], E|X_t − X_s|^α ≤ D|t − s|^(1+β) for some positive α, β, D has a version with measurable values and every path continuous."
tags: ["analysis", "stochastic", "kolmogorov", "continuity", "oksendal"]
aliases: ["Oksendal Theorem 2.2.3", "Kolmogorov–Chentsov theorem", "Continuous version of a process"]
lean: ["AnalysisBase.Stochastic.exists_continuous_version_real", "AnalysisBase.Stochastic.exists_continuous_version"]
challenge: "Challenges.AnalysisBase.Stochastic.KolmogorovContinuity"
task: "OKSENDAL-KOLMOGOROV-CONTINUITY-THEOREM"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a probability space, $n\in\mathbb N$, and let $X=(X_t)_{t\ge0}$ be a process with values in $\mathbb R^n$, each $X_t$ measurable. Suppose that for every $T>0$ there are constants $\alpha,\beta,D>0$, which may depend on $T$, such that
$$
E\bigl[|X_t-X_s|^\alpha\bigr]\le D\,|t-s|^{1+\beta}\qquad\text{for }0\le s,t\le T ,
$$
where the expectation of the nonnegative variable $|X_t-X_s|^\alpha$ is its Lebesgue integral, possibly $+\infty$. Then $X$ has a continuous version: there is a process $Y=(Y_t)_{t\ge0}$ with values in $\mathbb R^n$, each $Y_t$ measurable and every path $t\mapsto Y_t(\omega)$ continuous, such that
$$
P(Y_t=X_t)=1\qquad\text{for every }t\ge0 .
$$
The real case, for a process with values in $\mathbb R$, is stated on its own as well.

## Why it matters

The theorem turns a bound on the moments of the increments, which concerns the two-time laws of a process only, into a statement about its paths. Øksendal applies it on p. 15 to Brownian motion, with $\alpha=4$, $\beta=1$ and the fourth moment of [[Brownian-Motion-Fourth-Moment]], and from then on works with a continuous version ([[Brownian-Motion-Continuous-Version]]). The construction of [[Brownian-Motion-Existence]] ran the same argument for Brownian motion alone, at the dyadic times; this note states it for every process that meets the condition.

## Proof idea

The book gives no proof; it refers to Stroock and Varadhan (1979, p. 51) and Kallenberg (2002, Theorem 3.23). The proof here is the dyadic chaining argument.

1. *Real case: small dyadic increments.* Fix $N\in\mathbb N$ and the constants $\alpha,\beta,D$ of $[0,N+1]$, which serve on $[0,N]$. Between consecutive dyadic points of level $n$ in $[0,N]$ the increment of $X$ has $E|\Delta X|^\alpha\le D\,2^{-n(1+\beta)}$, so by Markov's inequality it exceeds $(n+1)^{-2}$ with probability at most $D\,2^{-n(1+\beta)}(n+1)^{2\alpha}$. There are $N2^n$ such increments, so the probability that one of them exceeds $(n+1)^{-2}$ is at most $ND\,(n+1)^{2\alpha}2^{-n\beta}$, which is summable in $n$. By the Borel–Cantelli lemma, almost surely, for every $N$, all increments of level $n$ in $[0,N]$ are at most $(n+1)^{-2}$ once $n$ is large. The threshold doesn't depend on $N$, although $\alpha$ and $\beta$ do.
2. *Extension.* A function on the dyadic points with such increments extends to a continuous function on $[0,\infty)$, the limit along the dyadic floors $\lfloor2^nt\rfloor/2^n$, since $\sum_n(n+1)^{-2}<\infty$ (`continuous_dyadicExtension`). Let $Y$ be that extension of the path of $X$ on the event of step 1, and $0$ off it. Every path of $Y$ is continuous, and each $Y_t$, a pointwise limit of measurable functions, is measurable.
3. *Version.* For fixed $t$, the values of $X$ at the dyadic floors $d_n$ of $t$ converge to $X_t$ in probability, by Markov's inequality, since $E|X_t-X_{d_n}|^\alpha\le D\,|t-d_n|^{1+\beta}\to0$. On the event of step 1 they converge to $Y_t$. Limits in probability are unique almost surely, so $Y_t=X_t$ almost surely.
4. *$\mathbb R^n$.* Each coordinate satisfies the condition with the same constants, since $|X^i_t-X^i_s|\le|X_t-X_s|$. The continuous versions of the coordinates form a continuous version of $X$.

## Fidelity

Øksendal (6th edition), Theorem 2.2.3, printed p. 14: a process $X=\{X_t\}_{t\ge0}$ has a continuous version if for every $T>0$ there are $\alpha,\beta,D>0$ with $E[|X_t-X_s|^\alpha]\le D\cdot|t-s|^{1+\beta}$ for $0\le s,t\le T$ (2.2.13). A version is Definition 2.2.2: $P(\{\omega;X_t(\omega)=Y_t(\omega)\})=1$ for all $t$. Differences, all deliberate:

- The condition is copied with constants that may depend on $T$. Mathlib's `IsKolmogorovProcess` asks one set of constants for all times, which as a hypothesis would ask more than the book; [[Brownian-Motion-Fourth-Moment]] proves it for Brownian motion as a conclusion, which is stronger and harmless.
- The expectation is the lower Lebesgue integral of $\|X_t-X_s\|_e^\alpha$, with values in $[0,\infty]$. A Bochner integral would give a non-integrable increment the value $0$, and the hypothesis would then hold vacuously.
- The process takes values in $\mathbb R^n$, as in Definition 2.1.4 (`EuclideanSpace ℝ (Fin n)`), and each $X_t$ is measurable, the book's convention for random variables. $P$ is a probability measure. The real case is a separate target, for processes with values in `ℝ`, as Mathlib's real Brownian motion has.
- The version has every path continuous, more than almost every path, and each $Y_t$ measurable, so that $Y$ is again a stochastic process in the book's sense.
- The theorem doesn't give the local Hölder continuity of the paths, of every order below $\beta/\alpha$, that Kallenberg's form adds and the book doesn't state.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.KolmogorovContinuity`

**Lean:** `AnalysisBase.Stochastic.exists_continuous_version_real`, in `AnalysisBase.Stochastic.KolmogorovContinuity`

```lean
AnalysisBase.Stochastic.exists_continuous_version_real.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {X : NNReal → Ω → ℝ}
  (hXm : ∀ (t : NNReal), Measurable (X t))
  (hX :
    ∀ (T : NNReal),
      0 < T →
        ∃ α β D,
          0 < α ∧
            0 < β ∧
              0 < D ∧
                ∀ (s t : NNReal),
                  s ≤ T →
                    t ≤ T →
                      ∫⁻ (ω : Ω), ‖X t ω - X s ω‖ₑ ^ α ∂P ≤
                        ENNReal.ofReal (D * |↑t - ↑s| ^ (1 + β))) :
  ∃ Y,
    (∀ (t : NNReal), Measurable (Y t)) ∧
      (∀ (ω : Ω), Continuous fun t => Y t ω) ∧ ∀ (t : NNReal), Y t =ᵐ[P] X t
```

**Proof record:** [[Kolmogorov-Continuity-Theorem.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

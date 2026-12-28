---
type: "theorem"
title: "The coordinates of Brownian motion"
summary: "A process in ℝⁿ with measurable values, at x at time 0 almost surely, and with the finite-dimensional laws (2.2.2) at all times 0 = t_0 < t_1 < … < t_k is a pre-Brownian motion started at x: the coordinates of B − x are independent real pre-Brownian motions. With almost surely continuous paths it is a Brownian motion, and the library's definition of Brownian motion agrees with the book's."
tags: ["analysis", "stochastic", "brownian-motion", "oksendal"]
aliases: ["Oksendal (2.2.15)", "Oksendal Exercise 2.11", "Independent coordinates of Brownian motion"]
lean: ["AnalysisBase.Stochastic.isPreBrownianMotion_of_measure_forall_mem_eq_lintegral", "AnalysisBase.Stochastic.isBrownianMotion_of_measure_forall_mem_eq_lintegral", "AnalysisBase.Stochastic.isPreBrownianMotion_iff_measure_forall_mem_eq_lintegral"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotionCoordinates"
task: "OKSENDAL-BROWNIAN-MOTION-COORDINATES"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B=(B_t)_{t\ge0}$ be a process in $\mathbb R^n$ on a measure space $(\Omega,\mathcal F,P)$, with each $B_t$ measurable, let $x\in\mathbb R^n$, and let $p$ be the transition density of [[Transition-Density]]. Suppose that $B_0=x$ almost surely, and that for every $k\in\mathbb N$, all times $0=t_0 < t_1 < \cdots < t_k$ and all Borel sets $F_1,\dots,F_k$ of $\mathbb R^n$,
$$
P\bigl(B_{t_1}\in F_1,\dots,B_{t_k}\in F_k\bigr)
=\int_{F_1\times\cdots\times F_k}p(t_1-t_0,x_0,x_1)\,p(t_2-t_1,x_1,x_2)\cdots p(t_k-t_{k-1},x_{k-1},x_k)\,dx_1\cdots dx_k,
$$
with $x_0=x$. Then:

1. $B$ is a pre-Brownian motion started at $x$ in the sense of [[Brownian-Motion]]: the processes $B^{(1)}-x_1,\dots,B^{(n)}-x_n$ are real pre-Brownian motions, and they are independent.
2. If moreover almost every path $t\mapsto B_t(\omega)$ is continuous, then $B$ is a Brownian motion started at $x$.
3. Together with [[Brownian-Motion-Finite-Dimensional-Laws]] and [[Brownian-Motion-Start]]: a process in $\mathbb R^n$ with measurable values is a pre-Brownian motion started at $x$ if and only if $B_0=x$ almost surely and it has the laws above.

## Why it matters

Øksendal defines Brownian motion by its finite-dimensional laws (2.2.2) (Definition 2.2.1), and states (2.2.15), that its coordinates are independent one-dimensional Brownian motions, leaving the proof as Exercise 2.11. The library takes the coordinate form as its definition ([[Brownian-Motion]]), and [[Brownian-Motion-Finite-Dimensional-Laws]] shows that this form has the laws (2.2.2). This theorem is the converse. So the two definitions describe the same processes, and every theorem of the library about Brownian motion applies to every process that is a Brownian motion in the book's sense.

## Proof idea

No Gaussian computation is needed: the laws (2.2.2) determine the law of the whole path, and a Brownian motion with that law exists.

- [[Brownian-Motion-Existence]] gives a Brownian motion $B'$ started at $x$ on some probability space $(\Omega',P')$, and [[Brownian-Motion-Finite-Dimensional-Laws]] shows that it has the laws (2.2.2) too. So for $0 < t_1 < \cdots < t_k$ the laws of $(B_{t_1},\dots,B_{t_k})$ and $(B'_{t_1},\dots,B'_{t_k})$ agree on the boxes $F_1\times\cdots\times F_k$. The boxes form a π-system that generates the Borel sets of $(\mathbb R^n)^k$, so the two laws are equal.
- Every finite set of times is a set $\{t_1 < \cdots < t_k\}$ of positive times, possibly with $0$ added, and $B_0=x=B'_0$ almost surely. So $B$ and $B'$ have the same finite-dimensional laws at every finite set of times, and therefore the same law on the path space $(\mathbb R^n)^{[0,\infty)}$ with the product σ-algebra, by the uniqueness of projective limits (`map_eq_map_of_forall_finset`).
- Both conditions of [[Brownian-Motion]] depend only on the law of the path. Each coordinate's finite-dimensional laws are images of those of $B$. The independence of the coordinate processes says that their joint law is the product of their laws (Mathlib's `iIndepFun_iff_map_fun_eq_pi_map`), and each side is an image of the law of the path. Both conditions hold for $B'$, so they hold for $B$ (`IsPreBrownianMotion.of_map_eq`, which also gives $P(\Omega)=P'(\Omega')=1$ from the equality of the laws).

## Fidelity

Øksendal (6th edition), Section 2.2, printed p. 15, equation (2.2.15): the coordinates $\{B_t^{(j)}\}_{t\ge0}$, $1\le j\le n$, of an $n$-dimensional Brownian motion are one-dimensional Brownian motions, independent of each other. The proof is Exercise 2.11, printed p. 18. By Definition 2.2.1, printed p. 12, a Brownian motion starting at $x$ is a process whose finite-dimensional distributions are given by (2.2.2), and the book remarks that then $P^x(B_0=x)=1$.

Differences:

- **The hypothesis (2.2.2)** is written as the conclusion of [[Brownian-Motion-Finite-Dimensional-Laws]], for strict times $0=t_0 < t_1 < \cdots < t_k$, with the same indexing (`t j.succ`, `F j`, `Fin.cons x y`), the same measurable sets, Lebesgue measure and lower integral; that note's Fidelity section explains each. The book's ties $t_j=t_{j-1}$ with $j\ge2$ follow from the strict case, as that note explains, so the hypothesis asks no more than the book's (2.2.2).
- **The start $B_0=x$ is a separate hypothesis** (`hB0 : ∀ᵐ ω ∂P, B 0 ω = x`). In the book it is the case $t_1=0$ of (2.2.2), through the convention $p(0,x,y)\,dy=\delta_x(y)$, and the book observes that $P^x(B_0=x)=1$. The density form at strict times cannot express it, and the theorem is false without it: changing $B_0$ to any other point changes no law at positive times.
- **Measurable values.** Each $B_t$ is measurable (`hBm`), the book's convention that a stochastic process is a collection of random variables (Definition 2.1.4, printed p. 10). The proof uses it: the path $\omega\mapsto(B_t(\omega))_{t\ge0}$ is then measurable for the product σ-algebra.
- **The measure.** $P$ is any measure, playing the role of the book's $P^x$. That it is a probability measure follows from (2.2.2), so it is not assumed.
- **The starting points of the coordinates.** The book's one-dimensional Brownian motion $B^{(j)}$ starts at $x_j$. Mathlib's real pre-Brownian motion (`IsPreBrownianReal`) starts at $0$, so the conclusion is about $B^{(j)}-x_j$, as in [[Brownian-Motion]].
- **Independence.** The coordinate processes are independent as random elements of $\mathbb R^{[0,\infty)}$ with the product σ-algebra (`iIndepFun`), that is, the σ-algebras they generate are independent, which is the book's Definition 2.1.3 (printed p. 10) for the collection $\{B^{(j)}\}_j$.
- **Pre-Brownian and Brownian.** Statement 1 is about laws only, as the book's Definition 2.2.1 is. Statement 2 adds almost surely continuous paths, the continuous version the book takes from p. 15 on, and concludes that $B$ is a Brownian motion, whose coordinates less those of $x$ are then real Brownian motions in Mathlib's sense (`IsBrownianReal`, pre-Brownian with almost surely continuous paths); that last step unfolds the definitions and is not stated separately.
- **Statement 3** is the equivalence of the library's definition with the book's, for processes with measurable values, and has no counterpart in the book, which has only one definition.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotionCoordinates`

**Lean:** `AnalysisBase.Stochastic.isPreBrownianMotion_of_measure_forall_mem_eq_lintegral`, in `AnalysisBase.Stochastic.BrownianMotionCoordinates`

```lean
AnalysisBase.Stochastic.isPreBrownianMotion_of_measure_forall_mem_eq_lintegral.{u_1} {Ω : Type u_1}
  [MeasurableSpace Ω] {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  {x : EuclideanSpace ℝ (Fin n)} {P : MeasureTheory.Measure Ω}
  (hBm : ∀ (t : NNReal), Measurable (B t)) (hB0 : ∀ᵐ (ω : Ω) ∂P, B 0 ω = x)
  (hB :
    ∀ (k : ℕ) (t : Fin (k + 1) → NNReal),
      StrictMono t →
        t 0 = 0 →
          ∀ (F : Fin k → Set (EuclideanSpace ℝ (Fin n))),
            (∀ (j : Fin k), MeasurableSet (F j)) →
              P {ω | ∀ (j : Fin k), B (t j.succ) ω ∈ F j} =
                ∫⁻ (y : Fin k → EuclideanSpace ℝ (Fin n)) in Set.univ.pi F,
                  ∏ j,
                    ENNReal.ofReal
                      (AnalysisBase.Stochastic.transitionDensity n (↑(t j.succ) - ↑(t j.castSucc))
                        (Fin.cons x y j.castSucc) (y j))) :
  AnalysisBase.Stochastic.IsPreBrownianMotion B x P
```

**Proof record:** [[Brownian-Motion-Coordinates.proof]]

## Lean dependencies

- [[Brownian-Motion]]
- [[Transition-Density]]
<!-- generated:end -->

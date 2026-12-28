---
type: "theorem"
title: "The Itô integral on the class W is a local martingale"
summary: "For a Brownian motion with almost surely continuous paths and f in W(0, T) for every T, the integral t ↦ ∫_0^t f dB has a version with measurable values and every path continuous on [0, ∞), and, when the filtration contains the null sets, every such version is a local martingale."
tags: ["analysis", "stochastic", "ito-integral", "local-martingale", "stopping-time", "oksendal"]
aliases: ["Oksendal Section 3.3 local martingale", "Oksendal Exercise 7.12", "W-integral is a local martingale"]
lean: ["AnalysisBase.Stochastic.exists_continuous_itoIntegralW", "AnalysisBase.Stochastic.localMartingale_itoIntegralW", "AnalysisBase.Stochastic.locally_martingale_itoIntegralW"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoIntegralWLocalMartingale"
task: "OKSENDAL-ITO-INTEGRAL-W-LOCAL-MARTINGALE"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$, and $B$ a real Brownian motion for $(\mathcal F_t)$ ([[Filtered-Brownian-Motion]]) whose paths are continuous almost surely. Let $f\in\mathcal W(0,T)$ for every $T\ge0$ ([[Ito-Class-W]]).

1. There is a process $M=(M_t)_{t\ge0}$, each $M_t$ measurable and every path $t\mapsto M_t(\omega)$ continuous on $[0,\infty)$, such that
$$
M_t=\int_0^t f(s,\omega)\,dB_s(\omega)\quad\text{almost surely, for every }t\ge0,
$$
the integral being the integral on $\mathcal W(0,t)$ of [[Ito-Integral-W]].
2. Suppose that $\mathcal F_0$ contains every measurable $P$-null set. Then every such $M$ is a local martingale: $M$ is adapted, and there are stopping times $\tau_1\le\tau_2\le\cdots$ with $\tau_k\to\infty$ almost surely such that $t\mapsto M_{t\wedge\tau_k}$ is a martingale for every $k$.
3. Under the hypotheses of 2, $M$ is locally a martingale in Mathlib's sense: there are stopping times $\tau_k$, non-decreasing in $k$ and tending to $\infty$ almost surely, such that $t\mapsto 1_{\{\tau_k>0\}}M_{t\wedge\tau_k}$ is a martingale for every $k$.

## Why it matters

The integral of a process of $\mathcal V$ is a martingale ([[Ito-Integral-Martingale]]). On the larger class $\mathcal W$, whose integrands need only $\int_0^T f^2\,dt<\infty$ almost surely, it need not be one: the book points to Dudley's theorem (Theorem 12.1.5). It is still a local martingale, which is the form in which the integrals of Itô processes ([[Ito-Process]], [[Ito-Formula]]) enter martingale arguments, such as Dynkin's formula with stopping times and the lower bounded local martingales of Exercise 7.12 c).

## Proof idea

The book gives no proof; it refers to Karatzas and Shreve (1991, p. 146), which wasn't consulted, and to Exercise 7.12. A common route stops at the times $\inf\{t:\int_0^tf^2\,ds\ge k\}$, which are stopping times when $f$ is progressively measurable; the class $\mathcal W$ here asks only joint measurability and adaptedness. So the proof stops at the times when $|M|$ first reaches a level, and approximates $M$ by martingales.

1. *A continuous version on $[0,\infty)$.* The continuous versions on $[0,n]$ ([[Ito-Integral-W-Continuous-Version]]) agree almost surely at each time of $[0,n]$, hence at all of them at once, since their paths are continuous. Off a measurable null set they fit together into one process with continuous paths, and on that set it is put to $0$.
2. *Uniform approximation by continuous martingales.* For each $T$, the integral processes $I_n(t)=\int_0^t\varphi_n\,dB$ of a fast sequence of elementary approximations of $f$ on $[0,T]$ converge uniformly on $[0,T]$ almost surely ([[Ito-Integral-W-Continuous-Version]]), and their limit is $M$, by step 1's argument. Each $I_n$ is a martingale. Put to $0$ on a null set, which lies in $\mathcal F_0$, it has every path continuous, starts at $0$, and is still an adapted martingale.
3. *Adaptedness.* $M_t$ is almost surely the limit of the $\mathcal F_t$-measurable $I_n(t)$, and $\mathcal F_t$ contains the null sets, so the measurable $M_t$ is $\mathcal F_t$-measurable.
4. *Stopping times.* Let $\tau_k=\inf\{t:|M_t|\ge k+1\}$. Every path of $M$ is continuous and $M$ is adapted, so $\tau_k$ is a stopping time, the path is at level $k+1$ at $\tau_k$, and $|M_t|\le k+1$ for $t\le\tau_k$ when $M_0=0$. The $\tau_k$ increase with $k$, and tend to $\infty$, since a continuous path is bounded on each $[0,N]$.
5. *The stopped process is a martingale.* Fix $s\le t$ and the approximations $I_n$ on $[0,t]$. Let $\sigma_n=\inf\{r:|I_n(r)|\ge k+2\}$ and $\rho_n=\tau_k\wedge\sigma_n$. Optional sampling for martingales with continuous paths makes $I_n(\cdot\wedge\rho_n)$ a martingale, bounded by $k+2$. Where $I_n\to M$ uniformly on $[0,t]$, the paths of $I_n$ stay below $k+2$ up to $\tau_k\wedge t$ for large $n$, so $I_n(r\wedge\rho_n)=I_n(r\wedge\tau_k)\to M_{r\wedge\tau_k}$ for $r\le t$. Bounded convergence passes $\int_AI_n(t\wedge\rho_n)\,dP=\int_AI_n(s\wedge\rho_n)\,dP$, for $A\in\mathcal F_s$, to $M_{\cdot\wedge\tau_k}$. One stopping time is not enough here: $\tau_k$ alone bounds $M$, not the $I_n$.
6. *Mathlib's form.* $\{\tau_k=0\}=\{|M_0|\ge k+1\}$ is a null set, since $M_0=0$ almost surely, so $1_{\{\tau_k>0\}}M_{\cdot\wedge\tau_k}$ is a version of $M_{\cdot\wedge\tau_k}$, and a martingale.

The tools in continuous time, hitting times of closed sets by continuous adapted processes and optional sampling for martingales with continuous paths, are proved for this note: by rounding stopping times up to dyadic grids, Mathlib's optional sampling for countably many values applies.

## Fidelity

Øksendal (6th edition), Section 3.3, printed p. 35, after defining the integral (3.3.1) on $\mathcal W_{\mathcal H}$: the integral has a $t$-continuous version, as before (the book refers to Friedman (1975, Chap. 4) and McKean (1969, Chap. 2)). It need not be a martingale (Dudley's theorem, Theorem 12.1.5), but it is a local martingale (Karatzas and Shreve (1991), p. 146, and Exercise 7.12). Exercise 7.12 (printed p. 135) defines: an $\mathcal N_t$-adapted process $Z(t)\in\mathbb R^n$ is a local martingale for $\{\mathcal N_t\}$ if some increasing $\mathcal N_t$-stopping times $\tau_k$, with $\tau_k\to\infty$ a.s., make every $Z(t\wedge\tau_k)$ an $\mathcal N_t$-martingale. Differences, all deliberate:

- $f\in\mathcal W_{\mathcal H}=\bigcap_{T>0}\mathcal W_{\mathcal H}(0,T)$ is written as $f\in\mathcal W(0,T)$ for every $T$. The filtration is any one for which $B$ is a Brownian motion, as in [[Ito-Integral-W]]; the book's $\mathcal H_t$ plays that role.
- The paths of $B$ are continuous almost surely, the book's convention from p. 15 on.
- Statements 2 and 3 assume that $\mathcal F_0$ contains every measurable $P$-null set. The book includes the null sets in $\mathcal F_t$ too (Definition 3.1.2); the condition here is that one, restricted to measurable sets as in [[Ito-Integral-Martingale]]. It makes a measurable version of the integral adapted, and lets the approximating martingales of the proof be changed on a null set so that all their paths are continuous; without it, a version that is both adapted and continuous on every path need not exist.
- The version $M$ in statements 2 and 3 has each $M_t$ measurable and every path continuous: the book's "t-continuous version", which statement 1 shows exists.
- Statement 2 copies the definition of Exercise 7.12, with "increasing" read as non-decreasing for every $\omega$. Statement 3 uses Mathlib's definition, which differs in three ways: its sequence need only be non-decreasing almost surely, it doesn't ask $M$ to be adapted, and it stops $1_{\{\tau_k>0\}}M$ rather than $M$. Both are proved, so that the choice of definition stays open.
- Exercise 7.12 d), the same statement for $\varphi\in\mathcal W(0,T)$ and $0\le t\le T$, isn't stated separately.
- The hypotheses can all be met: a real Brownian motion for a filtration exists, with continuous paths ([[Brownian-Motion-Existence]]); it stays one when the null sets are added to the filtration ([[Brownian-Motion-Augmented-Filtration]]); and statement 1 gives the version $M$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoIntegralWLocalMartingale`

**Lean:** `AnalysisBase.Stochastic.exists_continuous_itoIntegralW`, in `AnalysisBase.Stochastic.ItoIntegralWLocalMartingale`

```lean
AnalysisBase.Stochastic.exists_continuous_itoIntegralW.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω) {f : NNReal → Ω → ℝ}
  (hf : ∀ (T : NNReal), f ∈ AnalysisBase.Stochastic.itoClassW ℱ P 0 T) :
  ∃ M,
    (∀ (t : NNReal), Measurable (M t)) ∧
      (∀ (ω : Ω), Continuous fun t => M t ω) ∧
        ∀ (t : NNReal), M t =ᵐ[P] AnalysisBase.Stochastic.itoIntegralW B ℱ P 0 t f
```

**Proof record:** [[Ito-Integral-W-Local-Martingale.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
- [[Ito-Class-W]]
- [[Ito-Integral-W]]
<!-- generated:end -->

---
type: "theorem"
title: "Itô diffusions: existence, uniqueness, time-homogeneity and the Markov property"
summary: "For Lipschitz coefficients b and σ that do not depend on time, there is an Itô diffusion dX_t = b(X_t) dt + σ(X_t) dB_t, t ≥ s, X_s = x, for every s and x, unique up to a null set; seen from its starting time, h ↦ X_{s+h} is the diffusion from x at time 0 for the Brownian motion B_{s+h} - B_s, so its law does not depend on s; and E[f(X_{t+h}) | F_t] = E^y[f(X_h)] at y = X_t for all t, h ≥ 0 (Øksendal, Section 7.1)."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "diffusion", "markov-process", "oksendal"]
aliases: ["Oksendal (7.1.6)", "time-homogeneity of Ito diffusions", "existence of Ito diffusions"]
lean: ["AnalysisBase.Stochastic.exists_isItoDiffusion", "AnalysisBase.Stochastic.ae_eq_of_isItoDiffusion", "AnalysisBase.Stochastic.exists_isItoDiffusion_shift", "AnalysisBase.Stochastic.map_eq_map_of_isItoDiffusion", "AnalysisBase.Stochastic.condExp_comp_ae_eq_of_isItoDiffusion"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoDiffusion"
task: "OKSENDAL-ITO-DIFFUSION-HOMOGENEITY"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $b:\mathbb R^n\to\mathbb R^n$ and $\sigma:\mathbb R^n\to\mathbb R^{n\times m}$. Itô diffusions are those of [[Ito-Diffusion]], with coefficients $b$ and $\sigma$.

1. **Existence.** Let $b$ and $\sigma$ satisfy $|b(x)-b(y)|+|\sigma(x)-\sigma(y)|\le D|x-y|$ (7.1.5), and let $B$ be an $m$-dimensional Brownian motion for a filtration $(\mathcal F_t)$ ([[Filtered-Brownian-Motion-Multidim]]), jointly measurable with almost every path continuous. For every $s\ge0$ and $x\in\mathbb R^n$ there is an Itô diffusion $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$, $t\ge s$, $X_s=x$.
2. **Uniqueness.** If $X$ and $X'$ are Itô diffusions for the same $B$ and $(\mathcal F_t)$, both started at $x$ at time $s$, then almost surely $X_t=X'_t$ for all $t\ge s$.
3. **A diffusion seen from its starting time** (7.1.6). If $X$ is the diffusion started at $x$ at time $s$, then $v\mapsto X_{s+v}$ is the diffusion started at $x$ at time $0$, for the Brownian motion $v\mapsto B_{s+v}-B_s$ and the filtration $v\mapsto\mathcal F_{s+v}$.
4. **Time-homogeneity.** Let $X$ and $X'$ be diffusions started at the same $x$, at times $s$ and $s'$, possibly on different probability spaces. Then $\{X_{s+h}\}_{h\ge0}$ and $\{X'_{s'+h}\}_{h\ge0}$ have the same law on the space of all paths $[0,\infty)\to\mathbb R^n$ with the product $\sigma$-algebra, that is, the same finite-dimensional distributions.
5. **The Markov property** (7.1.8). Let $X$ be the diffusion started at $x$ at time $0$, and, for $y\in\mathbb R^n$, let $Y^y$ be a diffusion started at $y$ at time $0$, all on one probability space $(\Omega',P')$. For every bounded Borel function $f$ and all $t,h\ge0$, for almost every $\omega$,
$$E[f(X_{t+h})\mid\mathcal F_t](\omega)=E'[f(Y^y_h)]\Big|_{y=X_t(\omega)}.$$

## Why it matters

The book writes $X^{s,x}_t$ for the unique solution, and $E^x$ for the expectation with respect to the law $Q^x$ of $X^{0,x}$. Statements 1 and 2 are what the first needs, and 4 says that nothing is lost by starting at time $0$. Statement 5 is [[Ito-Diffusion-Markov-Property]] at all times, in the form that the rest of the book uses.

## Proof idea

1. For $s=0$, Theorem 5.2.1 ([[SDE-Existence-Uniqueness]]) gives a solution $X^N$ on $[0,N]$ for each $N$, since (7.1.5) implies the linear growth (5.2.1). By uniqueness, almost surely $X^N_t=X^M_t$ for all $N\le M$ and $t\le N$, so $X_t=X^{\lceil t\rceil}_t$ solves the equation on every $[0,T]$. For $s>0$, let $Y$ be the diffusion started at $x$ at time $0$ for $B_{s+v}-B_s$ and $\mathcal F_{s+v}$, and let $X_t=Y_{t-s}$ for $t\ge s$, and $X_t=x$ before $s$.
2. By 3 it is enough to treat $s=0$, where the uniqueness of Theorem 5.2.1 applies on each $[0,N]$.
3. As in the book, $\int_s^{s+v}b(X_u)\,du=\int_0^vb(X_{s+r})\,dr$ and $\int_s^{s+v}\sigma(X_u)\,dB_u=\int_0^v\sigma(X_{s+r})\,d(B_{s+r}-B_s)$. The second holds for elementary integrands, and passes to limits in probability.
4. By 3 both processes solve the same equation from $x$ at time $0$, so weak uniqueness ([[SDE-Weak-Uniqueness]]) gives the same finite-dimensional distributions, and these determine the law on the path space.
5. A diffusion started at time $0$ solves the equation on every $[0,T]$, so [[Ito-Diffusion-Markov-Property]] applies with $T=t+h$.

## Fidelity

Øksendal (6th edition), printed p. 116, after Definition 7.1.1: the solution of (7.1.4) is written $X_t=X_t^{s,x}$, $t\ge s$, and $X_t^x$ when $s=0$. Substituting $u=s+v$ gives $X^{s,x}_{s+h}=x+\int_s^{s+h}b(X_u^{s,x})du+\int_s^{s+h}\sigma(X_u^{s,x})dB_u=x+\int_0^hb(X^{s,x}_{s+v})dv+\int_0^h\sigma(X^{s,x}_{s+v})d\tilde B_v$ (7.1.6), where $\tilde B_v=B_{s+v}-B_s$, $v\ge0$ (Exercise 2.12). The processes $\{\tilde B_v\}_{v\ge0}$ and $\{B_v\}_{v\ge0}$ have one and the same law under $P^0$. So weak uniqueness (Lemma 5.3.1) for $dX_t=b(X_t)dt+\sigma(X_t)dB_t$, $X_0=x$, shows that $\{X^{s,x}_{s+h}\}_{h\ge0}$ and $\{X^{0,x}_h\}_{h\ge0}$ have equal laws under $P^0$, which is what the book means by time-homogeneous. Theorem 7.1.2 is quoted in [[Ito-Diffusion-Markov-Property]]. Differences, all deliberate and to be confirmed by the owner:

- The book states 1 and 2 in passing ("the (unique) solution") and refers to Theorem 5.2.1, which treats bounded time intervals only. Here the diffusion lives on $[s,\infty)$.
- In Lean, 3 reads `∃ 𝒢, (∀ v, 𝒢 v = ℱ (s + v)) ∧ IsItoDiffusion … 𝒢 P`. A filtration is determined by its $\sigma$-algebras, so this is the statement for $v\mapsto\mathcal F_{s+v}$. The existential is there only because a challenge has no name for that filtration.
- Statement 4 is for any two starting times and any two probability spaces. The book's case is $s'=0$ on the same space. "The same $P^0$-distributions" is read as the same finite-dimensional distributions, which is the same as one law on the path space with the product $\sigma$-algebra.
- Statement 5 is for any filtration for which $B$ is a Brownian motion, and $E^y[f(X_h)]$ is written out as in [[Ito-Diffusion-Markov-Property]], where the differences from the book are listed. That $y\mapsto E'[f(Y^y_h)]$ is Borel measurable is in that note.
- The notation $Q^x$ and $E^x$ of (7.1.7) is not introduced: the statements name the process that has the law.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoDiffusion`

**Lean:** `AnalysisBase.Stochastic.exists_isItoDiffusion`, in `AnalysisBase.Stochastic.ItoDiffusion`

```lean
AnalysisBase.Stochastic.exists_isItoDiffusion.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {D : ℝ}
  (hD :
    ∀ (x y : EuclideanSpace ℝ (Fin n)),
      ‖b x - b y‖ + √(∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ D * ‖x - y‖)
  {B : NNReal → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianMotion B ℱ P)
  (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω)
  (s : NNReal) (x : EuclideanSpace ℝ (Fin n)) :
  ∃ X, AnalysisBase.Stochastic.IsItoDiffusion X b σ s x B ℱ P
```

**Proof record:** [[Ito-Diffusion-Homogeneity.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion-Multidim]]
- [[Ito-Diffusion]]
<!-- generated:end -->

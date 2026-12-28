---
type: "theorem"
title: "Weak uniqueness of solutions of stochastic differential equations"
summary: "If b and σ satisfy the conditions of Theorem 5.2.1, two solutions (weak or strong) of dX_t = b(t, X_t) dt + σ(t, X_t) dB_t, 0 ≤ t ≤ T, possibly on different probability spaces with different Brownian motions and filtrations, whose initial values have the same law, have the same finite-dimensional distributions at times t ≤ T (Øksendal, Lemma 5.3.1)."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "oksendal"]
aliases: ["Oksendal Lemma 5.3.1", "weak uniqueness", "weak uniqueness of SDE solutions"]
lean: ["AnalysisBase.Stochastic.map_eq_map_of_isSDESolution"]
challenge: "Challenges.AnalysisBase.Stochastic.WeakUniqueness"
task: "OKSENDAL-SDE-WEAK-UNIQUENESS"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $T\ge0$, and let $b:[0,\infty)\times\mathbb R^n\to\mathbb R^n$ and $\sigma:[0,\infty)\times\mathbb R^n\to\mathbb R^{n\times m}$ be measurable, with constants $C$ and $D$ such that (5.2.1) and (5.2.2) of [[SDE-Existence-Uniqueness]] hold for $t\in[0,T]$. Let $B$ be an $m$-dimensional Brownian motion for a filtration $(\mathcal F_t)$ on $(\Omega,P)$ ([[Filtered-Brownian-Motion-Multidim]]), jointly measurable with almost every path continuous, let $Z$ be $\mathcal F_0$-measurable with $E|Z|^2<\infty$, and let $X$ be a solution of $dX_t=b(t,X_t)\,dt+\sigma(t,X_t)\,dB_t$, $0\le t\le T$, $X_0=Z$ ([[SDE-Solution]]). Let $B'$, $(\mathcal F'_t)$, $P'$, $Z'$, $X'$ be the same on another probability space $(\Omega',P')$, with $Z'$ $\mathcal F'_0$-measurable and $Z$, $Z'$ of the same law. Then for all $k$ and $t_1,\dots,t_k\in[0,T]$
$$\text{law}_P\bigl(X_{t_1},\dots,X_{t_k}\bigr)=\text{law}_{P'}\bigl(X'_{t_1},\dots,X'_{t_k}\bigr).$$

## Why it matters

Weak solutions are the natural notion for modelling, because they do not fix beforehand the explicit representation of the white noise, and for Chapter 7 onward, where the law of a solution, not its construction from a given Brownian motion, is what the properties of Itô diffusions use. Weak solutions can exist where strong ones do not: in Example 5.3.2, Tanaka's equation $dX_t=\operatorname{sign}(X_t)\,dB_t$, $X_0=0$, has a weak solution that is weakly unique but no strong solution.

## Proof idea

The book's sketch: by induction, the Picard iterates (5.2.12) built from $(Z,B)$ and from $(Z',B')$ have the same joint law with $Z$ and $B$, and in the limit the solutions have the same law. The Lean proof follows it in four steps, and uses no continuity of the solutions in time.

1. *The iterates converge to the given solution.* On each space, the Picard iterates $Y^{(k)}$ built from $Z$ and $B$ converge to $X_t$ in probability for each $t\le T$, by the estimate of the uniqueness proof (5.2.8) of [[SDE-Existence-Uniqueness]], which holds for any filtration for which $B$ is a Brownian motion. Limits in probability of random vectors with equal laws have equal laws, so it suffices to show that $(Y^{(k)}_{t_1},\dots,Y^{(k)}_{t_k})$ has the same law on both spaces for every $k$.
2. *The induction carries the law of a whole path.* The statement carried from $k$ to $k+1$ is that the process $t\mapsto(Z,Y^{(k)}_{t\wedge T},B_{t\wedge T})$, a random element of $(\mathbb R^n\times\mathbb R^n\times\mathbb R^m)^{[0,\infty)}$ with its product σ-algebra, has the same law on both spaces. Two finite measures on a product space that agree on every finite-dimensional projection are equal (uniqueness of projective limits), so the finite-dimensional laws are what is compared.
3. *The first iterate.* For $Y^{(0)}=Z$ this is the equality of the finite-dimensional laws of $(Z,B)$ on the two spaces, which holds since $Z$ is independent of $B$ and $B$ is a Brownian motion.
4. *The step.* At finitely many times $s_i\le T$, $Y^{(k+1)}_{s_i}=Z+\int_0^{s_i}b(r,Y^{(k)}_r)\,dr+\int_0^{s_i}\sigma(r,Y^{(k)}_r)\,dB_r$ almost surely. Each integral is a limit in probability of sums along shifted grids, Doob's argument for the density of simple processes: the integrand, truncated at a level $M_N$, is sampled at the points of the grid $\theta_N+\delta_N\mathbb Z$ and summed against the increments of $r$ or of $B$. These sums are one and the same measurable function of the path of $(Z,Y^{(k)},B)$ on both spaces, so by the induction hypothesis they have the same law on both. The levels, meshes and shifts are chosen once for both spaces: averaging over the shift, the mean square errors of the sampled integrands on the two spaces together tend to $0$ along one choice. So the limits have the same law on both spaces, and with them $Y^{(k+1)}$ at the times $s_i$, jointly with $Z$ and $B$.

## Fidelity

Øksendal (6th edition), Section 5.3, printed p. 74: a weak solution, for given functions $b(t,x)$ and $\sigma(t,x)$, is a process $X_t$, or rather a pair $(X_t,\tilde B_t)$, with σ-algebras $H_t$ on a probability space $(\Omega,H,P)$, for which (5.2.3) holds. The $H_t$ increase, $X_t$ is $H_t$-adapted, and $\tilde B_t$ is both a Brownian motion and an $H_t$-martingale. Also, weak uniqueness is equality of the finite-dimensional distributions of any two solutions, weak or strong. Lemma 5.3.1, pp. 74–75: under the conditions of Theorem 5.2.1 on $b$ and $\sigma$, every solution of (5.2.3), weak or strong, is weakly unique. Differences, all deliberate and to be confirmed by the owner:

- The book's "solution (weak or strong)" is read as `IsSDESolution` for some filtration for which $B$ is a Brownian motion; a strong solution is the case of the filtration of $Z$ and $B$.
- The book's $H_t$-Brownian motion is "a Brownian motion and a martingale w.r.t. $H_t$". The project's `IsFilteredPreBrownianMotion` asks that the increments after $t$ be independent of $\mathcal F_t$, the standard definition, which implies the martingale property and is what the Itô integral of Section 3.3 needs. For a Brownian motion with continuous paths, as here, the two agree: the cross-variations $\langle B_i,B_j\rangle_t=\delta_{ij}t$ are computed path by path, whatever the filtration, so a continuous $H_t$-martingale that is a Brownian motion is an $H_t$-Brownian motion in the project's sense, by Lévy's characterization taken with respect to $H_t$. The book states that characterization (Theorem 8.6.1) only for the process's own filtration.
- The two solutions may live on different probability spaces, so the initial condition is fixed by its law, `P.map Z = P'.map Z'`, with $Z$ $\mathcal F_0$-measurable and $E|Z|^2<\infty$ as in Theorem 5.2.1. $E|Z'|^2<\infty$ follows from the equality of laws, so it is not a hypothesis.
- The Brownian motions are jointly measurable with almost every path continuous, the book's convention from p. 15.
- "Identical in law" is read as the book's own gloss, equal finite-dimensional distributions, at times $t\le T$ only, since `IsSDESolution` says nothing about the solution after $T$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.WeakUniqueness`

**Lean:** `AnalysisBase.Stochastic.map_eq_map_of_isSDESolution`, in `AnalysisBase.Stochastic.WeakUniqueness`

```lean
AnalysisBase.Stochastic.map_eq_map_of_isSDESolution.{u_1, u_2} {Ω : Type u_1} {Ω' : Type u_2}
  {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {n m : ℕ} {T : NNReal}
  {b : NNReal → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : NNReal → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} (hb : Measurable (Function.uncurry b))
  (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
  (hC :
    ∀ t ≤ T, ∀ (x : EuclideanSpace ℝ (Fin n)), ‖b t x‖ + √(∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
  (hD :
    ∀ t ≤ T,
      ∀ (x y : EuclideanSpace ℝ (Fin n)),
        ‖b t x - b t y‖ + √(∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
  {B : NNReal → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianMotion B ℱ P)
  (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω)
  {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : Measurable Z) (hZ2 : ∫⁻ (ω : Ω), ‖Z ω‖ₑ ^ 2 ∂P < ⊤)
  {X : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  (hX : AnalysisBase.Stochastic.IsSDESolution X b σ Z B ℱ P T)
  {B' : NNReal → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : MeasureTheory.Filtration NNReal mΩ'}
  {P' : MeasureTheory.Measure Ω'}
  (hB' : AnalysisBase.Stochastic.IsFilteredPreBrownianMotion B' ℱ' P')
  (hBm' : Measurable (Function.uncurry B')) (hBc' : ∀ᵐ (ω : Ω') ∂P', Continuous fun t => B' t ω)
  {Z' : Ω' → EuclideanSpace ℝ (Fin n)} (hZ' : Measurable Z')
  (hZZ' : MeasureTheory.Measure.map Z P = MeasureTheory.Measure.map Z' P')
  {X' : NNReal → Ω' → EuclideanSpace ℝ (Fin n)}
  (hX' : AnalysisBase.Stochastic.IsSDESolution X' b σ Z' B' ℱ' P' T) {k : ℕ} (t : Fin k → NNReal)
  (ht : ∀ (i : Fin k), t i ≤ T) :
  MeasureTheory.Measure.map (fun ω i => X (t i) ω) P =
    MeasureTheory.Measure.map (fun ω i => X' (t i) ω) P'
```

**Proof record:** [[SDE-Weak-Uniqueness.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion-Multidim]]
- [[SDE-Solution]]
<!-- generated:end -->

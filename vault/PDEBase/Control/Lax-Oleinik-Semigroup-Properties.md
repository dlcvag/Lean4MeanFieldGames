---
type: "theorem"
title: "Properties of the Lax–Oleinik semigroup"
summary: "For a periodic Tonelli Lagrangian, the Lax–Oleinik semigroup maps continuous periodic functions to continuous periodic functions, satisfies T_{t+s} = T_t T_s, is monotone, commutes with constants, contracts the sup norm, converges uniformly to the identity as t -> 0+, and is uniformly continuous in time."
tags: ["calculus-of-variations", "optimal-control", "hamilton-jacobi", "weak-kam"]
aliases: []
lean: ["PDEBase.Control.laxOleinikSemigroup_add", "PDEBase.Control.laxOleinikSemigroup_mono", "PDEBase.Control.laxOleinikSemigroup_add_const", "PDEBase.Control.laxOleinikSemigroup_tendstoUniformly_zero", "PDEBase.Control.laxOleinikSemigroup_uniformContinuous_time", "PDEBase.Control.laxOleinikSemigroup_zero", "PDEBase.Control.laxOleinikSemigroup_isPeriodic", "PDEBase.Control.laxOleinikSemigroup_continuous", "PDEBase.Control.laxOleinikSemigroup_iSup_abs_sub_le"]
challenge: "Challenges.PDEBase.Control.LaxOleinikSemigroup"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, $\theta > 0$, and let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy the periodic Tonelli assumption of Appendix D ([[Periodic-Tonelli-Lagrangian]]): $L \in C^2$, $L(\cdot, v)$ is $\mathbb{Z}^n$-periodic for every $v$, and $\theta \lvert w \rvert^2 \le D^2_{vv} L(y, v)[w, w] \le \theta^{-1} \lvert w \rvert^2$. Let $T_t^-$ be the [[Lax-Oleinik-Semigroup]] of $L$. "Periodic" means $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]), and $v, w, u_0 : \mathbb{R}^n \to \mathbb{R}$ below are continuous and periodic.

0. (Basic facts.) $T_0^- u_0 = u_0$ for any $L$ and $u_0$. For every $t$, $T_t^- u_0$ is periodic, and for every $t \ge 0$ it is continuous.
1. (Semigroup.) For $t, s \ge 0$ and every $x$, $T_{t+s}^- v(x) = T_t^-\bigl(T_s^- v\bigr)(x)$.
2. (Monotonicity.) If $v \le w$ everywhere, then $T_t^- v \le T_t^- w$ for every $t \ge 0$.
3. (Constants.) For $c \in \mathbb{R}$ and $t \ge 0$, $T_t^-(v + c) = T_t^- v + c$.
4. (Contraction.) For $t \ge 0$, $\sup_x \lvert T_t^- v(x) - T_t^- w(x) \rvert \le \sup_y \lvert v(y) - w(y) \rvert$.
5. (Continuity at $0$.) $T_t^- v \to v$ uniformly on $\mathbb{R}^n$ as $t \to 0^+$ (for $t \ge 0$).
6. (Uniform continuity in time.) For every $\varepsilon > 0$ there is $\delta > 0$ such that for all $t_1, t_2 \ge 0$ with $\lvert t_1 - t_2 \rvert < \delta$, $\sup_x \lvert T_{t_1}^- v(x) - T_{t_2}^- v(x) \rvert \le \varepsilon$.

## Why it matters

These are the properties on which Fathi's proof of the weak KAM theorem rests (Theorem 7.5 of the book): $\{T_t^-\}$ is a semigroup of monotone, sup-norm nonexpansive maps of $C(\mathbb{T}^n)$ commuting with constants, continuous in time, and the weak KAM solutions are its fixed points up to the drift $ct$. Part 0 says that $T_t^-$ does act on $C(\mathbb{T}^n)$, so that part 1 composes maps of that space.

## Proof idea

The book states the lemma without proof, appealing to the theory of the Cauchy problem. The Lean proves each property from the definition. Part 0 and part 3 are direct (at $t = 0$ every admissible curve is the single point $x$, so the infimum is $u_0(x)$; constants pass through the infimum). Part 1 is the dynamic programming principle for the Cauchy value function (`cauchyValue_dpp`), applied to $T_s^- v$, which is bounded. Part 2 compares the two infima curve by curve, using that the infima are finite because $L$ and $v$ are bounded below. Part 4 follows from parts 2 and 3: $v \le w + \lVert v - w \rVert_\infty$. Part 5 approximates $v$ uniformly by a bounded Lipschitz $w$ (by mollification), for which $\lvert T_t^- w - w \rvert \le Ct$ by comparison with the constant curve and with a near-optimal curve whose speed is controlled by the quadratic bounds on $L$; part 4 transfers the estimate to $v$. Part 6 follows from parts 1, 4 and 5: $\lvert T_{t+h}^- v - T_t^- v \rvert \le \lVert T_h^- v - v \rVert_\infty$.

## Fidelity

Tran (2021), Lemma 7.4 (properties of the Lax–Oleinik semigroup), `chapter-weakkam.tex`, lines 178–192; the book gives no proof. Parts 1, 2, 3, 5 and 6 are its five bullets; parts 0 and 4 are added. Differences:

- **Assumption on $L$ instead of $H$**, as in [[Action-Minimizer-Speed-Bound]]: the book assumes `eq: H weak KAM` and derives `eq: L weak KAM`; the Lean assumes the periodic Tonelli condition on $L$ directly.
- **$\mathbb{R}^n$ and periodic functions in place of $\mathbb{T}^n$.** The book's $v, w \in C(\mathbb{T}^n)$ are continuous periodic functions on $\mathbb{R}^n$; the semigroup is the one of [[Lax-Oleinik-Semigroup]], with curves in $\mathbb{R}^n$.
- **"In $C(\mathbb{T}^n)$"** in the book's fourth bullet is the uniform convergence of part 5, expressed with Mathlib's `TendstoUniformly` along the filter of right neighbourhoods of $0$ (`𝓝[≥] 0`). "$t \mapsto T_t^- v$ is uniformly continuous" is part 6, stated with the sup norm and $\varepsilon$–$\delta$ on $[0, \infty)$.
- Part 2 assumes both $v$ and $w$ continuous and periodic, as the book does ($v, w \in C(\mathbb{T}^n)$); the proof uses only those of $v$.
- Part 0's periodicity holds for every real $t$, since the definition does; the book uses $t \ge 0$.

Vacuity check: the hypotheses are satisfiable ($L(y, v) = \tfrac12 \lvert v \rvert^2$ with $\theta = \tfrac12$, and $v = w = 0$ or $v(y) = \cos(2\pi y_1)$). The suprema in parts 4 and 6 are real suprema (`⨆`), which are Lean's $0$ for a family unbounded above; here every function involved is continuous and periodic (part 0), hence bounded, so the suprema are the true ones and the inequalities are not vacuous. The infima inside $T_t^-$ are finite under these hypotheses ([[Lax-Oleinik-Semigroup]]). The conclusions are not trivial: for $L = \tfrac12 \lvert v \rvert^2$ and $v(y) = \cos(2\pi y_1)$, $T_t^- v$ is the Hopf–Lax inf-convolution, which is not $v$ for $t > 0$, and part 2 fails for a nonmonotone operator such as $v \mapsto -v$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.LaxOleinikSemigroup`

**Lean:** `PDEBase.Control.laxOleinikSemigroup_add`, in `PDEBase.Control.LaxOleinikSemigroup`

```lean
PDEBase.Control.laxOleinikSemigroup_add {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {v : EuclideanSpace ℝ (Fin n) → ℝ}
  (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v) {t s : ℝ} (ht : 0 ≤ t)
  (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin n)) :
  PDEBase.Control.laxOleinikSemigroup L (t + s) v x =
    PDEBase.Control.laxOleinikSemigroup L t (PDEBase.Control.laxOleinikSemigroup L s v) x
```

**Proof record:** [[Lax-Oleinik-Semigroup-Properties.proof]]

## Lean dependencies

- [[Lax-Oleinik-Semigroup]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->

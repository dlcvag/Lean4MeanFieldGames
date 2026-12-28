---
type: "theorem"
title: "Lipschitz estimates in time and space for the Cauchy problem"
summary: "A bounded uniformly continuous solution trapped between the linear barriers u0 -/+ C0 t is Lipschitz in time with constant C0, and when the Hamiltonian is coercive it is also Lipschitz in space."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.cauchy_time_lipschitz_of_barriers", "PDEBase.HamiltonJacobi.cauchy_space_lipschitz_of_time_lipschitz", "PDEBase.HamiltonJacobi.cauchy_lipschitz_of_barriers_coercive"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CauchyLipschitz"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Throughout, $d \in \mathbb{N}$, the Hamiltonian is time-independent, written $H_0(p, x)$ with $p \in (\mathbb{R}^d)^*$ and $x \in \mathbb{R}^d$, and "viscosity solution" refers to $\partial_t u + H_0(D_x u, x) = 0$ (see [[Viscosity-Solution]], [[Viscosity-Subsolution]]). Two Lipschitz conditions on $H_0$ with a constant $C \ge 0$ are used: for all $p, q, x, y$,
$$
\lvert H_0(p, x) - H_0(q, x) \rvert \le C\,\|p - q\|, \qquad \lvert H_0(p, x) - H_0(p, y) \rvert \le C\,\|x - y\|\,(1 + \|p\|).
$$
A function $u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ is said here to be a *barrier solution* for data $u_0 : \mathbb{R}^d \to \mathbb{R}$ and $C_0 \in \mathbb{R}$ if for every $T > 0$ it is bounded and uniformly continuous on $[0, T] \times \mathbb{R}^d$ and a viscosity solution on $(0, T) \times \mathbb{R}^d$, and if $u(0, x) = u_0(x)$ and $u_0(x) - C_0 t \le u(t, x) \le u_0(x) + C_0 t$ for all $t \ge 0$ and $x \in \mathbb{R}^d$.

1. (Time Lipschitz, Steps 1 and 2.) If $H_0$ satisfies the two Lipschitz conditions and $u$ is a barrier solution, then $|u(t + s, x) - u(t, x)| \le C_0\, s$ for all $t \ge 0$, $s \ge 0$ and $x$.
2. (Space Lipschitz, Step 3.) Let $H_0$ be jointly continuous in $(p, x)$ and coercive uniformly in $x$: for every $M \in \mathbb{R}$ there is $R$ such that $H_0(p, x) \ge M$ whenever $\|p\| \ge R$ (for all $x$). Let $C_0 \ge 0$ and let $u$ be continuous on $[0, T] \times \mathbb{R}^d$ for every $T > 0$, a viscosity subsolution on $(0, T) \times \mathbb{R}^d$ for every $T > 0$, and satisfy $|u(t + s, x) - u(t, x)| \le C_0 s$ for all $t, s \ge 0$ and $x$. Then there is $L \ge 0$ such that $|u(t, x) - u(t, y)| \le L\,\|x - y\|$ for all $t \ge 0$ and all $x, y$.
3. (Both together.) If $H_0$ satisfies the two Lipschitz conditions and the coercivity condition of (2) and $u$ is a barrier solution, then both conclusions hold: $u$ is Lipschitz in time with constant $C_0$ and there is $L \ge 0$ with $u(t, \cdot)$ Lipschitz with constant $L$ for all $t \ge 0$.

## Why it matters

These are the a priori estimates that turn the Perron solution of [[Perron-Cauchy-Viscosity-Solution]] into a Lipschitz solution, as in Tran's Theorem 1.36: the barriers give the time estimate at $t = 0$, the comparison principle propagates it to all times by translation invariance ([[Viscosity-Solution-Translation-Invariance]]), and coercivity trades time regularity for space regularity.

## Proof idea

(1) Fix $s \ge 0$ and $T > 0$. The function $v(t, x) = u(t + s, x)$ is a viscosity solution on $(0, T) \times \mathbb{R}^d$ by [[Viscosity-Solution-Translation-Invariance]]. At $t = 0$ the barriers give $|u(s, x) - u_0(x)| \le C_0 s$, so $v(0, \cdot) - C_0 s \le u(0, \cdot) \le v(0, \cdot) + C_0 s$. Subtracting the constant (again by invariance) and applying the comparison principle for the Cauchy problem on $[0, T] \times \mathbb{R}^d$ twice gives $v - C_0 s \le u \le v + C_0 s$ on $[0, T] \times \mathbb{R}^d$, which is the claim. (2) For fixed $t_0 > 0$, a Lipschitz bound in $x$ is deduced from a bound on supergradients (the library's form of Tran's Lemma 1.33). If $p$ were a supergradient of $u(t_0, \cdot)$ at $x_0$ with $\|p\|$ large, one builds a $C^1$ function touching from above, smoothed to be $C^1$ in time, whose time derivative is at least $-(C_0 + \eta)$ by the time estimate and whose spatial gradient is close to $p$; the subsolution inequality then gives $H_0$ at that gradient at most $C_0 + \eta$, contradicting coercivity. The extension from $t > 0$ to $t = 0$ uses continuity in time. (3) combines (1) and (2).

## Fidelity

1. Tran (2021), Theorem 1.36 (a priori estimates without Bernstein's method), `chapter1-HJ.tex`: statement at lines 1798–1811, Steps 1 and 2 of the proof at lines 1814–1864, and Step 3, which the book leaves as an exercise (label `exe:step3`), at lines 1866–1868 and 1922–1924. The three Lean declarations correspond to the book as follows: (1) is Steps 1 and 2, as the book proves them; (2) is Step 3, the exercise, proved here with no printed proof to follow; (3) is the combination, Steps 1 to 3.
2. Differences from the book:
   - **What is assumed about $u$.** The book's $u$ is the Perron solution of Theorem 1.34 with the Cauchy data $u_0$, and the theorem concludes that the Cauchy problem has a unique viscosity solution that is Lipschitz in space and time, with $|u_t| + |Du| \le C$ almost everywhere. The Lean does not construct, nor prove uniqueness of, the solution: it takes any barrier solution as a hypothesis and proves the Lipschitz estimates for it. It does not state the almost-everywhere bound $|u_t| + |Du| \le C$ (it states the equivalent Lipschitz bounds: time constant $C_0$, space constant $L$). The book's Step 1 derives the barriers from Theorem 1.34; the Lean takes them as hypotheses.
   - **Assumptions on $H_0$.** (1) needs only the two Lipschitz conditions (the book's assumption on $H$, constant $C > 0$ there; $C \ge 0$ here) and not the coercivity or the boundedness on balls of the book's standing assumption; (2) needs only joint continuity and uniform-in-$x$ coercivity, which is the second line of the book's coercivity assumption, without its first line (boundedness and uniform continuity on slabs); (3) needs the union. The book assumes everything together. The Lean's hypotheses are therefore weaker than the book's.
   - **Regularity of $u$.** The Lean states bounded uniform continuity on every $[0, T] \times \mathbb{R}^d$ (which the comparison principle needs). The book's solution has this via its construction. In (2), only continuity on $[0, T] \times \mathbb{R}^d$ is assumed, and only the subsolution property.
   - **The viscosity solution notion.** The Lean requires a viscosity solution on $(0, T) \times \mathbb{R}^d$ for every $T > 0$; this amounts to the solution property on $(0, \infty) \times \mathbb{R}^d$, since the notion is local in time.
   - **The space constant.** The docstring of (2) says that $L$ depends only on $C_0$ and $H_0$. The formal statement is only that some $L$ exists after $u$ is fixed; it does not say that $L$ is independent of $u$. The book states no such dependence in its statement either, only that the solution is Lipschitz.
   - **Upper barrier.** The book prints the upper bound in Step 1 as $u_0 - C_0 t$ (misprint, row 26 of the register), meaning $u_0 + C_0 t$, as in Theorem 1.34. The Lean uses $u_0 + C_0 t$.
   - The Lean writes $(t, x)$ where the book writes $(x, t)$, and states $H_0(p, x)$ where the book writes $H(x, p)$.
3. Vacuity check: the hypotheses are satisfiable. For (1), $H_0 = 0$, $C = 0$, $u_0 = 0$, $u = 0$, $C_0 = 0$ (the barriers force $u = 0$). For (2) and (3), $H_0(p, x) = \|p\|$ with $C = 1$ satisfies both Lipschitz conditions, is continuous and is coercive, and $u = 0$, $u_0 = 0$, $C_0 = 0$ is a barrier solution (the zero function, whose differentials are $\{0\}$ and $0 + \|0\| = 0$). The conclusions use only absolute values and norms; there is no infimum, supremum, integral or division. Derivatives occur only through the viscosity notion, where test functions are $C^1$. The boundedness hypotheses are stated on image sets over $[0, T] \times \mathbb{R}^d$, and the constants $C_0$ in (1) and (3) are not assumed nonnegative, but the barrier inequalities at any $t > 0$ force $C_0 \ge 0$.
4. Misprints: row 26 of `paper_registry/misprints/Tran2021.md` (Theorem 1.36, Step 1, upper barrier printed as $u_0(x) - C_0 t$) affects this item; the Lean uses $u_0(x) + C_0 t$. Row 6 (a repeated label in Theorems 1.36 and 1.38) does not change any statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyLipschitz`

**Lean:** `PDEBase.HamiltonJacobi.cauchy_time_lipschitz_of_barriers`, in `PDEBase.HamiltonJacobi.CauchyLipschitz`

```lean
PDEBase.HamiltonJacobi.cauchy_time_lipschitz_of_barriers {d : ℕ} {C C₀ : ℝ} (hC : 0 ≤ C)
  {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hHp :
    ∀ (p q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
  (hHx :
    ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' Set.Icc 0 T ×ˢ Set.univ))
  (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
  (hu_sol :
    ∀ T > 0, PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T) (fun x x_1 p => H₀ p x_1) u)
  (hu_init : ∀ (x : EuclideanSpace ℝ (Fin d)), u (0, x) = u₀ x)
  (hu_lower : ∀ t ≥ 0, ∀ (x : EuclideanSpace ℝ (Fin d)), u₀ x - C₀ * t ≤ u (t, x))
  (hu_upper : ∀ t ≥ 0, ∀ (x : EuclideanSpace ℝ (Fin d)), u (t, x) ≤ u₀ x + C₀ * t) (t : ℝ) :
  t ≥ 0 → ∀ s ≥ 0, ∀ (x : EuclideanSpace ℝ (Fin d)), |u (t + s, x) - u (t, x)| ≤ C₀ * s
```

**Proof record:** [[Cauchy-Lipschitz-Estimates.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
- [[Viscosity-Subsolution]]
<!-- generated:end -->

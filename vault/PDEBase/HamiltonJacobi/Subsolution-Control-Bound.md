---
type: "theorem"
title: "Optimal-control upper bound for Hamilton–Jacobi subsolutions on the torus"
summary: "For γ > 1 and p > d + 1, a periodic C2 subsolution u ≥ 0 of -u_t + (1/γ)|Du|^γ + V ≤ 0 with u(T, ·) ≤ M_T satisfies u ≤ C + C‖V‖_p^{γ'p/(d+γ'p)} + C‖V‖_p on [0, T] × T^d, with C depending only on M_T, γ, p, T, d; the bound printed in GPV Proposition 3.12, without the linear term, is false. At p = ∞, u ≤ M_T + (T - t)‖V‖_∞."
tags: ["pde", "hamilton-jacobi", "optimal-control"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.subsolution_control_bound", "PDEBase.HamiltonJacobi.gpv_prop_3_12_printed_false", "PDEBase.HamiltonJacobi.subsolution_control_bound_top"]
challenge: "Challenges.PDEBase.HamiltonJacobi.SubsolutionControlBound"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Points of space-time are written $(t, x)$. Let $d \in \mathbb{N}$, $T > 0$, $\gamma > 1$, $p > d + 1$, $\gamma' = \frac{\gamma}{\gamma - 1}$ and $\theta = \frac{\gamma' p}{d + \gamma' p}$. Let $Q = (0, 1]^d$ ([[Torus-Measure]]) and, for $V : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$, put $N(V) = \bigl(\int_{(0, T]}\int_Q |V(s, y)|^p\,dy\,ds\bigr)^{1/p}$. Call $(u, V)$ admissible if $u$ is $C^2$ on $\mathbb{R} \times \mathbb{R}^d$, $V$ is continuous on $[0, T] \times \mathbb{R}^d$, both are $\mathbb{Z}^d$-periodic in $x$ ([[Smooth-Periodic-Function]]) for $t \in [0, T]$, $u \ge 0$ on $[0, T] \times \mathbb{R}^d$, and for all $t \in [0, T]$ and $x$
$$
-\partial_t u(t, x) + \tfrac1\gamma\|D_x u(t, x)\|^\gamma + V(t, x) \le 0.
$$

1. For every $M_T \ge 0$ there is $C > 0$ such that every admissible $(u, V)$ with $u(T, \cdot) \le M_T$ satisfies, for all $t \in [0, T]$ and $x$,
$$
u(t, x) \le C + C\,N(V)^\theta + C\,N(V).
$$
2. If $d \ge 1$, then for every $C \in \mathbb{R}$ there is an admissible $(u, V)$ with $V$ continuous and periodic for all $t$, $u$ periodic for all $t$, $u(T, \cdot) = 0$, and $C + C\,N(V)^\theta < u(0, 0)$.
3. (The endpoint $p = \infty$.) Let $\gamma > 1$, $M_T, M \in \mathbb{R}$, let $u$ be $C^2$ on $\mathbb{R} \times \mathbb{R}^d$ with $u(T, \cdot) \le M_T$ and the inequality above for all $t \in [0, T]$ and $x$, and let $|V| \le M$ on $[0, T] \times \mathbb{R}^d$. Then $u(t, x) \le M_T + (T - t)M$ for all $t \in [0, T]$ and $x$. For admissible $(u, V)$ the least such $M$ is $\|V\|_{L^\infty((0, T] \times Q)}$, so $u \le M_T + T\|V\|_{L^\infty}$.

## Why it matters

It is the optimal-control mechanism of integrability for Hamilton–Jacobi subsolutions: an upper bound on $u$ from an $L^p$ bound on the potential, with $p > d + 1$, obtained from the representation of $u$ by straight-line controls averaged against a Gaussian. Item 2 shows that on the torus a term linear in $\|V\|_{L^p}$ cannot be omitted, since $\theta < 1$ and constant potentials make $u$ grow linearly in $\|V\|_{L^p}$.

## Proof idea

Item 1: along the straight path from $x$ to $x + y$ on $[t, T]$, the subsolution inequality and Young's inequality give $u(t, x) \le u(T, x + y) + \frac{1}{\gamma'}(T - t)^{1 - \gamma'}|y|^{\gamma'} - \int_t^T V(s, x + \frac{s - t}{T - t}y)\,ds$. Average in $y$ against a Gaussian of variance $\sigma^2$: the terminal term is at most $M_T$, the kinetic term is $C\sigma^{\gamma'}(T - t)^{1-\gamma'}$, and the potential term is bounded, by Hölder's inequality against the periodized Gaussian, by $C(1 + \rho^{-d/p})\|V(\cdot, s)\|_{L^p(\mathbb{T}^d)}$ with $\rho$ the rescaled width. Optimizing over $\sigma$ gives the power $\theta$, and the $1$ in $1 + \rho^{-d/p}$ gives the linear term. Item 3: the inequality gives $\partial_t u \ge \frac1\gamma\|D_x u\|^\gamma + V \ge -M$, and integrating in time from $t$ to $T$ gives $u(t, x) \le u(T, x) + (T - t)M$. Item 2: $u(t, x) = K(T - t)$ and $V = -K$ solve the equation with equality, $u(T, \cdot) = 0$, $u(0, 0) = KT$ and $N(V) = KT^{1/p}$; since $\theta < 1$, $KT > C + C(KT^{1/p})^\theta$ for large $K$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §3.4, Proposition 3.12, (3.28)–(3.30), printed pp. 27–28.
2. Differences from the source:
   - **The printed bound is false, and the statement is corrected.** The book states $\|u\|_{L^\infty(\mathbb{T}^d \times [0, T])} \le C + C\|V\|_{L^p}^{\theta}$. Item 2 refutes it, and item 1 proves the bound with the additional term $C\|V\|_{L^p}$. In the proof, (3.30) bounds the $L^{p'}(\mathbb{T}^d)$ norm of the periodized Gaussian by $C\sigma^{-d/p}$, which is its norm on $\mathbb{R}^d$; on the torus it is at most $C(1 + \sigma^{-d/p})$, and the $1$ produces the linear term. This is the finding `GPV-3-12-TORUS` of `paper_registry/GomesPimentelVoskanyan2016.toml` and row 4 of `paper_registry/misprints/GomesPimentelVoskanyan2016.md`.
   - **The endpoint $p = \infty$.** The book takes $p > d + 1$ finite. At $p = \infty$ the estimate holds, and item 3 proves it with the explicit bound $M_T + (T - t)\|V\|_{L^\infty}$, linear in $\|V\|_{L^\infty}$ as item 2 shows it must be, with constant $\max(M_T, T)$ in the book's form $C + C\|V\|_{L^\infty}$. The $L^\infty$ norm enters as a pointwise bound $M$ for $|V|$ on $[0, T] \times \mathbb{R}^d$; for $V$ continuous on $[0, T] \times \mathbb{R}^d$ the least such $M$ is the essential supremum of $|V|$ over $(0, T] \times Q$ (for periodic $V$). Item 3 keeps only the hypotheses its proof uses ($u$ $C^2$, $u(T, \cdot) \le M_T$, the inequality, $|V| \le M$): periodicity, $u \ge 0$ and continuity of $V$ are not needed, so it is stronger than the endpoint case of item 1. This is `subsolution_control_bound_top`.
   - The book's constant depends on $\|u_T\|_{L^\infty}$; the Lean uses an upper bound $M_T$ for $u(T, \cdot)$ (with $u \ge 0$ this controls $\|u_T\|_{L^\infty}$), and $C$ is chosen before $u$ and $V$.
   - The book's $u$ is $C^2$ on $\mathbb{T}^d \times [0, T]$ and $V$ continuous; the Lean takes $u \in C^2(\mathbb{R} \times \mathbb{R}^d)$ and $V$ continuous on $[0, T] \times \mathbb{R}^d$, both periodic in $x$, with the inequality on the closed slab $[0, T] \times \mathbb{R}^d$; $\partial_t u$ is the ordinary derivative of the $C^2$ function $u$. $\|V\|_{L^p(\mathbb{T}^d \times [0, T])}$ is written as $N(V)$ over $(0, T] \times Q$. Points are ordered $(t, x)$.
3. Vacuity check: $u$ is $C^2$, so all derivatives are genuine; $|V|^p$ is continuous on $[0, T] \times \mathbb{R}^d$, so $N(V)$ is a genuine finite integral, not a junk value; the real powers are of nonnegative numbers. Item 1's hypotheses are satisfiable (the pairs $u = K(T - t)$, $V = -K$ of item 2 have $u(T, \cdot) = 0 \le M_T$), and its conclusion, with $C$ chosen before $(u, V)$, is a genuine uniform bound. Item 2 exhibits explicit functions. Item 3's hypotheses are satisfied by the same pairs with $M = K$, where its bound is attained at $t = 0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.SubsolutionControlBound`

**Lean:** `PDEBase.HamiltonJacobi.subsolution_control_bound`, in `PDEBase.HamiltonJacobi.SubsolutionControlBound.ControlBound`

```lean
PDEBase.HamiltonJacobi.subsolution_control_bound {d : ℕ} {T γ p M_T : ℝ} (hT : 0 < T) (hγ : 1 < γ)
  (hp : ↑d + 1 < p) (hMT : 0 ≤ M_T) :
  have γ' := γ / (γ - 1);
  ∃ C,
    0 < C ∧
      ∀ (u V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ 2 u →
          ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ) →
            (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => u (t, x)) →
              (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => V (t, x)) →
                (∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ u (t, x)) →
                  (∀ (x : EuclideanSpace ℝ (Fin d)), u (T, x) ≤ M_T) →
                    (∀ t ∈ Set.Icc 0 T,
                        ∀ (x : EuclideanSpace ℝ (Fin d)),
                          -deriv (fun s => u (s, x)) t +
                                1 / γ * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ +
                              V (t, x) ≤
                            0) →
                      ∀ t ∈ Set.Icc 0 T,
                        ∀ (x : EuclideanSpace ℝ (Fin d)),
                          have NV :=
                            (∫ (s : ℝ) in Set.Ioc 0 T,
                                ∫ (y : EuclideanSpace ℝ (Fin d)) in
                                  AnalysisBase.Domains.euclideanCell d, |V (s, y)| ^ p) ^
                              (1 / p);
                          u (t, x) ≤ C + C * NV ^ (γ' * p / (↑d + γ' * p)) + C * NV
```

**Proof record:** [[Subsolution-Control-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->

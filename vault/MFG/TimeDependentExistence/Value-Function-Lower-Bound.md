---
type: "theorem"
title: "Lower bound on the value function for a time-dependent mean-field game"
summary: "Under a nonnegative coupling, a smooth spatially periodic solution of the time-dependent Hamilton–Jacobi equation is bounded below by the terminal and potential suprema."
tags: ["mfg", "time-dependent-existence", "a-priori-estimates", "maximum-principle"]
aliases: []
lean: ["MFG.TimeDependentExistence.valueFunction_lower_bound"]
challenge: "Challenges.MFG.TimeDependentExistence.FirstOrderEnergy"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, let $\epsilon \ge 0$ and $T \in \mathbb{R}$, let $V$ and $u_T$ be [[Smooth-Periodic-Function|smooth $\mathbb{Z}^d$-periodic functions]] on $\mathbb{R}^d$, and let $F : \mathbb{R} \to \mathbb{R}$ satisfy $F(s) \ge 0$ for all $s > 0$. Let $u, m : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be functions such that $u$ is jointly $C^\infty$ on $\mathbb{R} \times \mathbb{R}^d$, $u(t, \cdot)$ is [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] and $m(t, x) > 0$ for all $t \in [0, T]$ and $x \in \mathbb{R}^d$, $u(T, x) = u_T(x)$ for all $x \in \mathbb{R}^d$, and the Hamilton–Jacobi equation
$$
-\partial_t u(t, x) - \epsilon \sum_{i=1}^d \partial_i \bigl(\partial_i u(t, \cdot)\bigr)(x) + \frac{1}{2} \sum_{i=1}^d \bigl(\partial_i u(t, \cdot)(x)\bigr)^2 + V(x) = F\bigl(m(t, x)\bigr)
$$
holds for all $t \in [0, T]$ and $x \in \mathbb{R}^d$, where $\partial_i$ denotes the [[Smooth-Periodic-Function|coordinate partial derivative]]. Then for every $t \in [0, T]$ and $x \in \mathbb{R}^d$,
$$
-\sup_{y \in \mathbb{R}^d} \lvert u_T(y) \rvert - (T - t) \sup_{y \in \mathbb{R}^d} \lvert V(y) \rvert \le u(t, x).
$$

## Why it matters

This is the basic pointwise lower bound on the value function in time-dependent mean-field games with nonnegative coupling. It depends only on the terminal data, the potential, and the horizon, independently of the viscosity $\epsilon \ge 0$ and the density $m$, and provides a uniform floor for compactness and a priori estimates.

## Proof idea

Suppose for contradiction that $u(t, x) < -M_{u_T} - (T - t) M_V$ at some $(t, x) \in [0, T] \times \mathbb{R}^d$, where $M_{u_T} = \sup \lvert u_T \rvert$ and $M_V = \sup \lvert V \rvert$. Then $t < T$, and for a small $\delta > 0$ the perturbed auxiliary function
$$
w(s, y) = u(s, y) + M_{u_T} + (T - s) M_V + \delta (T - s)
$$
is negative at $(t, x)$ and nonnegative at $s = T$. By spatial $\mathbb{Z}^d$-periodicity and compactness of $[0, T] \times [0, 1]^d$, $w$ attains a global minimum over $[0, T] \times \mathbb{R}^d$ at some $(t_0, x_0)$ with $t_0 < T$. At $(t_0, x_0)$, spatial minimality gives $\partial_i u(t_0, x_0) = 0$ and $\partial_i^2 u(t_0, x_0) \ge 0$, while right-sided minimality in time gives $\partial_t w(t_0, x_0) \ge 0$, i.e. $-\partial_t u(t_0, x_0) \le -M_V - \delta$. Substituting into the Hamilton–Jacobi equation and using $\epsilon \ge 0$ and $V(x_0) \le M_V$ forces $F(m(t_0, x_0)) \le -\delta < 0$, contradicting $F \ge 0$ on $(0, \infty)$.

## Fidelity

This is Gomes, Pimentel, and Voskanyan (`GPV`, 2016), Section 6.1, Proposition 6.2, printed p. 62.

Differences from the source:
- Functions on $\mathbb{T}^d$ are represented as smooth $\mathbb{Z}^d$-periodic lifts (`SmoothPeriodic d`) and spatially periodic functions on Euclidean $\mathbb{R}^d$, with `sSup (Set.range fun y => |uT y|)` and `sSup (Set.range fun y => |V y|)` representing $\|u_T\|_{L^\infty(\mathbb{T}^d)}$ and $\|V\|_{L^\infty(\mathbb{T}^d)}$.
- Only the Hamilton–Jacobi equation, terminal condition, and positivity $m > 0$ enter the maximum-principle argument, so the Fokker–Planck equation and smoothness/periodicity of $m$ are omitted from the hypotheses; the theorem applies directly to every classical solution of `(6.2)`–`(6.3)`.
- The dimension $d \ge 0$ includes $d = 0$, and $T \in \mathbb{R}$ is unconstrained (when $T < 0$, the interval $[0, T]$ is empty).

Vacuity checks:
- Joint smoothness `ContDiff ℝ ∞ (Function.uncurry u)` guarantees that `deriv (fun s => u s x) t` and the first- and second-order `partialDeriv` expressions are genuine classical derivatives everywhere on $\mathbb{R} \times \mathbb{R}^d$.
- Because $u_T$ and $V$ are continuous and $\mathbb{Z}^d$-periodic on the nonempty space $\mathbb{R}^d$, both `Set.range fun y => |uT y|` and `Set.range fun y => |V y|` are nonempty and bounded above, so neither `sSup` can take a junk value.
- The hypotheses are satisfiable for every $d \ge 0$, $\epsilon \ge 0$, and $T \ge 0$ (for example, $u = 0$, $m = 1$, $V = 0$, $u_T = 0$, $F = 0$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.TimeDependentExistence.FirstOrderEnergy`

**Lean:** `MFG.TimeDependentExistence.valueFunction_lower_bound`, in `MFG.TimeDependentExistence.FirstOrderEnergy`

```lean
MFG.TimeDependentExistence.valueFunction_lower_bound {d : ℕ}
  (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (V uT : AnalysisBase.Domains.SmoothPeriodic d)
  (F : ℝ → ℝ) (ε T : ℝ) (hε : 0 ≤ ε) (hu_smooth : ContDiff ℝ (↑⊤) (Function.uncurry u))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u t))
  (hm_pos : ∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m t x)
  (hF_nonneg : ∀ s > 0, 0 ≤ F s) (hu_term : ∀ (x : EuclideanSpace ℝ (Fin d)), u T x = uT.toFun x)
  (hHJ :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => u s x) t -
                ε *
                  ∑ i,
                    AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i (u t))
                      x +
              (∑ i, AnalysisBase.Domains.partialDeriv i (u t) x ^ 2) / 2 +
            V.toFun x =
          F (m t x))
  {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
  -sSup (Set.range fun y => |uT.toFun y|) - (T - t) * sSup (Set.range fun y => |V.toFun y|) ≤ u t x
```

**Proof record:** [[Value-Function-Lower-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->

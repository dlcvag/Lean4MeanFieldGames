---
type: "definition"
title: "Admissible velocities and their paths"
summary: "A velocity is admissible from time t if it lies in L^r(t, T); its path is s mapsto x + the integral of the velocity from t to s."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.Euc", "PDEBase.Control.Admissible", "PDEBase.Control.path"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Write $\mathbb{R}^d$ for the Euclidean space of dimension $d$. For $r, T, t \in \mathbb{R}$, a function $\omega : \mathbb{R} \to \mathbb{R}^d$ is an **admissible velocity** (exponent $r$, from time $t$ to the horizon $T$) if it belongs to $L^r((t, T]; \mathbb{R}^d)$. (For $r \le 0$ Mathlib reads the exponent as $0$, and the condition asks only measurability; every theorem here takes $r = 2$.) Its **path** from $x \in \mathbb{R}^d$ at time $t$ is
$$
\gamma(s) = x + \int_t^s \omega(\sigma)\, d\sigma \qquad (s \in \mathbb{R}),
$$
the interval integral, so that $\gamma(t) = x$.

## Why it matters

Paths with $L^2$ velocity are the absolutely continuous paths with finite action for a Tonelli Lagrangian, and Appendix D and the action of [[Periodic-Lagrangian-Action]] are stated in these terms.

## Behaviour

Only the values of $\omega$ almost everywhere on $(t, T]$ matter for admissibility. For admissible $\omega$ with $r \ge 1$, $\gamma$ is absolutely continuous on $[t, T]$ with $\gamma' = \omega$ almost everywhere. If $\omega$ is not integrable on the interval between $t$ and $s$, the interval integral is Mathlib's junk value $0$, so $\gamma(s) = x$; every theorem that uses paths assumes admissibility, which excludes this on $[t, T]$ when $r \ge 1$.

## Fidelity

The setting of Appendix D of Tran (2021), `appendix-minimizers.tex`, lines 15–43, where paths are absolutely continuous curves $\gamma \in \mathrm{AC}([0, T])$. The definitions were moved unchanged from `PDEBase.Control.ActionValueBasics` to `PDEBase.Spec.Control.Action` on 11 December 2026 (`docs/SPEC_CHANGES.md`). `Euc d` is `EuclideanSpace ℝ (Fin d)`; admissibility is `MemLp ω (ENNReal.ofReal r) (volume.restrict (Ioc t T))`.

Difference: the book's paths are absolutely continuous curves in the torus; here a path is given by its starting point and an $L^r$ velocity, in $\mathbb{R}^d$. Under the Tonelli condition every absolutely continuous path of finite action has $L^2$ velocity (the coercivity estimate, book lines 169–171), so for $r = 2$ the two classes give the same infima; the torus is handled by lifting (see [[Periodic-Tonelli-Lagrangian]]).

Vacuity check: satisfiable (the zero velocity) and not always true (a velocity not in $L^r$). The junk value of the integral is discussed above.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.Euc`, in `PDEBase.Spec.Control.Path`

```lean
PDEBase.Control.Euc (d : ℕ) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "definition"
title: "The three growth assumptions, in the exact form"
summary: "Simple power growth, congestion growth and weak growth, with Euclidean norms."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGExact.PowerGrowth", "StationaryMFGExact.PowerGrowth.mk", "StationaryMFGExact.CongestionGrowth", "StationaryMFGExact.CongestionGrowth.mk", "StationaryMFGExact.WeakGrowth", "StationaryMFGExact.WeakGrowth.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $H$ and $D_pH$ be functions as in [[FGU-Exact-Monotone-Hamiltonian]]. The constants are real numbers with $C > 0$, $\alpha > 1$ and $\beta > 0$. All bounds hold for almost every $x$ in the [[FGU-Exact-Torus|unit cube]], every $p \in \mathbb{R}^d$ and every $m > 0$, and $\lvert\cdot\rvert$ is the [[FGU-Exact-Torus|Euclidean norm]].

**Simple power growth** with constants $C,\alpha,\beta$:
$$
\begin{aligned}
H(x,0,m) &\le -\tfrac1C m^\beta + C, \\
\lvert D_pH(x,p,m)\rvert &\le C\bigl(\lvert p\rvert ^{\alpha-1} + m^{\beta-\beta/\alpha} + 1\bigr), \\
H(x,p,m) &\ge \tfrac1C\lvert p\rvert ^\alpha - C(m^\beta+1).
\end{aligned}
$$

**Congestion growth** with constants $C,\alpha,\beta,\tau$, where $\tau \in [0,1]$: $D_pH$ satisfies [[FGU-Exact-Zero-Density|(H3)]], and
$$
\begin{aligned}
H(x,0,m) &\le -\tfrac1C m^\beta + C, \\
\lvert D_pH(x,p,m)\rvert &\le C\Bigl(\tfrac1m + \tfrac1{m^\tau}\Bigr)\lvert p\rvert ^{\alpha(1+\tau/\beta)-1} + C\Bigl(m^{\beta-\beta/\alpha} + \tfrac1m\Bigr), \\
H(x,p,m) &\ge \tfrac1C\,\tfrac1{m^\tau+1}\,\lvert p\rvert ^{\alpha(1+\tau/\beta)} - C(m^\beta+1).
\end{aligned}
$$

**Weak growth** with constants $C,\alpha,\beta$: there is a function $f$, continuous on $\mathbb{R}^d\times(0,\infty)$ and independent of $x$, such that
$$
H(x,0,m) \le -\tfrac1C m^\beta + C, \qquad \lvert D_pH(x,p,m)\rvert \le f(p,m), \qquad H(x,p,m) \ge \tfrac1C\lvert p\rvert ^\alpha - C(m^\beta+1).
$$

## Why it matters

Each is the growth hypothesis of one of the paper's three main theorems.

## Fidelity

These are `onH.powergrowth`, `onH.congestiongrowth` and `onH.weakgrowth`.

- **Norms.** They are Euclidean, as in the paper. [[FGU-Power-Growth-Assumption]], [[FGU-Congestion-Growth-Assumption]] and [[FGU-Weak-Growth-Assumption]] use the maximum norm.
- **(H1).** The paper's assumptions repeat it. Here it is assumed once, in [[FGU-Exact-Monotone-Hamiltonian]].
- **The bound $f$.** The paper's sentence could be read as letting $f$ depend on $x$, which would make the bound empty. An author confirmed on 16 December 2026 that $f$ is uniform in $x$ (finding `FGU-UNIFORM-BOUND`).
- **Finite expressions.** The powers and quotients are taken at $m > 0$, so none is a value that Lean assigns by convention.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGExact.PowerGrowth`, in `Papers.FerreiraGomesUcer2025.Spec.Exact`

```lean
StationaryMFGExact.PowerGrowth {d : ℕ} (C α β : ℝ)
  (H : StationaryMFGExact.Point d → StationaryMFGExact.Point d → ℝ → ℝ)
  (DpH : StationaryMFGExact.Point d → StationaryMFGExact.Point d → ℝ → StationaryMFGExact.Point d) :
  Prop
```

## Lean dependencies

- [[FGU-Exact-Torus]]
- [[FGU-Exact-Zero-Density]]
<!-- generated:end -->

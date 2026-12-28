---
type: "definition"
title: "Assumption 2: basic power growth"
summary: "Polynomial bounds on the Hamiltonian and its momentum gradient, with constants C, alpha, beta and an integrable potential V."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth", "TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth.mk", "TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth.C", "TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth.α", "TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth.β", "TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth.V"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $H$ and $D_pH$ be as in [[GU-Problem-Setting]]. They have **basic power growth with constants $C,\alpha,\beta$ and potential $V$** if $C,\alpha,\beta$ are real numbers and $V$ is a [[GU-Cylinder|space-time field]] such that $C>0$, $\alpha>1$, $\beta>1$, and, with $\beta' = \beta/(\beta-1)$ ([[GU-Conjugate-Exponent]]),
- $V \in L^{\beta'}(Q)$ for the [[GU-Cylinder|cylinder]] over the [[GU-Unit-Cube|unit cube]] $Q$, $V \ge 1$ almost everywhere on $Q$, and $\int_Q V^{\beta'}\,dz \le C$;
- for almost every $z=(t,x)\in Q$, all $p\in\mathbb{R}^d$ and all $m\ge0$:
$$
H(z,0,m) \le -\frac{m^{\beta-1}}{C} + C\,V(z),
$$
$$
\Vert D_pH(z,p,m)\Vert_\infty \le C\Bigl(\Vert p\Vert_\infty^{\alpha-1} + m^{\frac{\alpha-1}{\alpha}(\beta-1)} + V(z)^{\frac{\alpha-1}{\alpha}}\Bigr),
$$
$$
H(z,p,m) \ge \frac{\Vert p\Vert_\infty^{\alpha}}{C} - C\bigl(m^{\beta-1} + V(z)\bigr).
$$

The constants and $V$ are part of the data: a theorem that assumes such a structure holds for every admissible choice.

## Why it matters

It is the growth hypothesis of all four main theorems, and the $C$, $V$, $\alpha$, $\beta$ it carries are the ones the higher-order assumptions [[GU-No-Density-High-Order]], [[GU-No-Time-Space-High-Order]], [[GU-Highest-Order-Free]] and [[GU-Joint-High-Order-Free]] refer to.

## Fidelity

This is Assumption 2 (`onH.powergrowth`) with `eq:alpha.beta` (l. 604–607), `main.tex`, l. 610–624. Differences:

- **Normalization built in.** The paper says that by adding a constant to $V$ and enlarging $C$ one may assume $V\ge1$ and $\int_QV^{\beta'}\le C$ (l. 618–623). The Lean takes these two as fields. Since the later assumptions use the same $C$, $V$ ("as in Assumption 2"), this reading makes them use the normalized ones.
- **$V$ in $L^{\beta'}$.** The paper has $V\in L^{\beta'}(Q;\mathbb{R}_0^+)$; the Lean has `MemLp` for the exponent $\beta'$, plus $V\ge1$ a.e., so it is nonnegative a.e. The integral $\int V^{\beta'}$ is an honest integral because $V^{\beta'}$ is integrable by `MemLp`; the convention that integrals of non-integrable functions are $0$ does not make the bound vacuous.
- **Density exponent.** The power of $m$ is $m^{\beta-1}$ (not $m^\beta$ as in the stationary paper), and $\beta>1$.
- **Sup norm.** $\Vert\cdot\Vert_\infty$ replaces the paper's Euclidean $|\cdot|$. Because $V\ge1$ and each bound stays true when $C$ is enlarged, the two versions define the same class of Hamiltonians, with a different $C$. This is argued in the design note, not proved in Lean.
- **Real powers.** All bases are $\ge0$; the exponents $\alpha-1$, $\beta-1$, $\frac{\alpha-1}{\alpha}(\beta-1)$ and $\frac{\alpha-1}{\alpha}$ are positive, so $0^{\text{positive}}=0$ and no convention is used.
- **Almost everywhere in $(t,x)$ first.** The bounds hold for all $(p,m)$ at almost every $z$, not almost everywhere in $(z,p,m)$.

**Point for the author.** Are $V\ge1$ and $\int_QV^{\beta'}\le C$ part of the assumption, so that Assumptions 3–6 use this normalized $C$ and $V$ (l. 618–623)? The Lean says yes.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Hamiltonian.HypothesisPowerGrowth {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d) :
  Type
```

## Lean dependencies

- [[GU-Conjugate-Exponent]]
- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->

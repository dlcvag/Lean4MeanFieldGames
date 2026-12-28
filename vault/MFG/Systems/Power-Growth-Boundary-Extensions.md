---
type: "definition"
title: "Extensions of the Hamiltonian and the flux to zero density"
summary: "The flux m DpH extended by zero at nonpositive density, and the Hamiltonian extended to nonpositive density by its supremum over positive densities."
tags: ["mfg", "power-growth", "hamiltonian"]
aliases: []
lean: ["MFG.Systems.PowerGrowth.simpleFlux", "MFG.Systems.PowerGrowth.Hfin"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ and $D_pH : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$, in the [[Power-Growth-Coordinate-Setting|coordinate setting]]. The flux is
$$
F(x, p, m) = \begin{cases} m\, D_pH(x, p, m) & \text{if } m > 0, \\ 0 & \text{if } m \le 0, \end{cases}
$$
and the extended Hamiltonian is
$$
H^{\mathrm{fin}}(x, p, m) = \begin{cases} H(x, p, m) & \text{if } m > 0, \\ \sup\{H(x, p, m') : m' > 0\} & \text{if } m \le 0. \end{cases}
$$
The supremum is the real supremum, which by convention is $0$ when the set is not bounded above; the definitions themselves assume nothing about $H$ or $D_pH$.

## Why it matters

Densities in [[Power-Growth-Product-Space]] may vanish on sets of positive measure, so the mean-field game operator ([[Power-Growth-MFG-Operator]]) evaluates $H$ and $m D_pH$ at $m = 0$. These are the values the paper assigns there.

## Behaviour

Under [[Power-Growth-Monotone-Hypothesis]] and [[Power-Growth-Hypothesis]], for almost every $x$ the set $\{H(x, p, m') : m' > 0\}$ is bounded above (`hamiltonian_bddAbove`), so the convention for unbounded sets is not used, and $H(x, p, m) \to H^{\mathrm{fin}}(x, p, 0)$ and $m D_pH(x, p, m) \to 0$ as $m \to 0^+$ (`tendsto_hamiltonian_zero`, `tendsto_flux_zero`). `continuousOn_Hfin` and `continuousOn_simpleFlux` give joint continuity on nonnegative densities. All are in `MFG.Systems.PowerGrowthBoundary`; `Hfin_of_pos` and `Hfin_of_nonpos` record the two cases.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), hypotheses (H2) and (H3) (labels `a:Hat0`, `a:mDpHat0`, lines 383–415 of the revised source), which define $H(x, p, 0)$ and $m D_pH$ at $m = 0$ as limits as $m \to 0^+$, and Remark `rmk:cxty`, which identifies the first limit with $\sup_{m > 0} H(x, p, m)$ under monotonicity.
- The paper's extensions are defined at $m = 0$ only, and its $H(x, p, 0)$ may be $+\infty$; here both are total functions of a real $m$, constant for $m \le 0$, and real valued. Under the power-growth hypotheses the supremum is finite and the flux limit is $0$, so they agree with the paper's for almost every $x$.
- The definitions are in `MFG.Spec.Systems.PowerGrowth`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Systems.PowerGrowth.simpleFlux`, in `MFG.Spec.Systems.PowerGrowth`

```lean
MFG.Systems.PowerGrowth.simpleFlux {d : ℕ}
  (DpH :
    MFG.Systems.PowerGrowth.Point d →
      MFG.Systems.PowerGrowth.Point d → ℝ → MFG.Systems.PowerGrowth.Point d)
  (x p : MFG.Systems.PowerGrowth.Point d) (m : ℝ) : MFG.Systems.PowerGrowth.Point d
```

## Lean dependencies

- [[Power-Growth-Coordinate-Setting]]
<!-- generated:end -->

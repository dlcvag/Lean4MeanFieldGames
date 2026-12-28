---
type: "definition"
title: "Setting of the time-dependent mean-field game"
summary: "Horizon, periodic Carathéodory Hamiltonian with continuous momentum derivative, and continuous initial density and C^1 terminal cost."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Hamiltonian.ProblemSetting", "TimeDependentMFGChallenge.Hamiltonian.ProblemSetting.mk", "TimeDependentMFGChallenge.Hamiltonian.dotFunctional"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

For $q \in \mathbb{R}^d$, the **dot functional** $\langle q,\cdot\rangle$ is the continuous linear map $w \mapsto \sum_i q_i w_i$ on [[GU-Unit-Cube|coordinate space]].

Let $T \in \mathbb{R}$, $H : (\mathbb{R}\times\mathbb{R}^d)\times\mathbb{R}^d\times\mathbb{R} \to \mathbb{R}$ and $D_pH : (\mathbb{R}\times\mathbb{R}^d)\times\mathbb{R}^d\times\mathbb{R} \to \mathbb{R}^d$ (arguments $(t,x,p,m)$), $m_0, u_T : \mathbb{R}^d \to \mathbb{R}$. The data form a **setting of Problem 1** if:
- $T > 0$;
- for every $p$ and every $m \ge 0$, $(t,x) \mapsto H(t,x,p,m)$ is [[GU-Cylinder|periodic in space]];
- for every $p$ and every $m \ge 0$, $(t,x) \mapsto H(t,x,p,m)$ is Lebesgue measurable on the [[GU-Cylinder|cylinder]] $Q$, that is, almost-everywhere measurable for Lebesgue measure on $Q$;
- for almost every $(t,x)$ in the [[GU-Cylinder|cylinder]] $Q$: $(p,m)\mapsto H(t,x,p,m)$ and $(p,m)\mapsto D_pH(t,x,p,m)$ are continuous on $\mathbb{R}^d\times[0,\infty)$, and for every $p$ and every $m \ge 0$, $H(t,x,\cdot,m)$ is Fréchet differentiable at $p$ with derivative $\langle D_pH(t,x,p,m),\cdot\rangle$;
- $m_0$ is continuous, periodic and $\ge 0$ everywhere;
- $u_T$ is $C^1$ and [[GU-Unit-Cube|periodic]].

## Why it matters

It is the standing hypothesis of all four main theorems, [[GU-Theorem-Weak-Exists]], [[GU-Theorem-Weak-Is-Strong]], [[GU-Theorem-Maximal-U-Exists]] and [[GU-Theorem-Strong-Exists]].

## Fidelity

This is Problem 1 (`prob.mfg`), `main.tex`, l. 204–219. Differences and conventions:

- **Measurability.** The paper says $H$ is measurable (l. 206), read as Lebesgue measurable on $Q$. The Lean asks that each section $(t,x)\mapsto H(t,x,p,m)$, $m\ge0$, be Lebesgue measurable on $Q$; with the continuity in $(p,m)$ for almost every $(t,x)$, this makes $H$ a Carathéodory function. The hypothesis covers both readings of the paper's word. If $H$ is a Carathéodory function, it is the hypothesis itself. If $H$ is jointly Lebesgue measurable on $Q\times\mathbb{R}^d\times[0,\infty)$, that is, almost-everywhere measurable for the product of Lebesgue measures, and continuous in $(p,m)$ for almost every $(t,x)$, then every section is Lebesgue measurable: this is `Papers.GomesUcer2026.aemeasurable_H_of_aemeasurable_prod` in the paper's package, through the library's [[Caratheodory-AE-Sections-Of-Product]]. Measurability is asked only on $Q$. Until 30 November 2026 the Lean asked for joint Borel measurability on all of $\mathbb{R}\times\mathbb{R}^d\times\mathbb{R}^d\times[0,\infty)$, a stronger hypothesis (finding `GU-BOREL-H`, now resolved; `docs/SPEC_CHANGES.md`).
- **Periodicity outside $Q$.** Periodicity in $x$ is required for all $t$, not only $t\in(0,T)$. The paper's $H$ lives on $Q$; the Lean extension outside $Q$ is a constraint on data that never enter, so it is harmless in hypotheses, but it means a theorem's hypothesis is slightly stronger than the paper's.
- **Momentum derivative.** The paper says "its $p$-gradient $D_pH$", continuous. The Lean makes $D_pH$ a separate function and requires that it be the Fréchet derivative of $H$ in $p$ at every $p$ and every $m \ge 0$, including $m = 0$ (the stationary paper has $m>0$), for almost every $(t,x)$.
- **$m_0$, $u_T$.** $m_0\in C(\mathbb{T}^d;\mathbb{R}_0^+)$ and $u_T \in C^1(\mathbb{T}^d)$ become periodic functions on $\mathbb{R}^d$ with the same regularity.
- **$T>0$ and $d \ge 1$.** $T>0$ is a field here, as the paper implicitly assumes. $d\ge1$ is not in this structure: each theorem assumes `[Fact (0 < d)]`; the paper takes $d \in \mathbb{N}$.
- **Values outside the cylinder** and at $m<0$ do not matter, except through the extension conditions above.


**Point for the author.**
- Differentiability in $p$ at $m = 0$ (l. 206): is $H(t,x,\cdot,0)$ differentiable with gradient $D_pH(t,x,\cdot,0)$, or is $D_pH(\cdot,0)$ only the continuous extension?
- $T>0$ and $d\ge1$ are implicit in the paper; is that right?

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Hamiltonian.ProblemSetting`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Hamiltonian.ProblemSetting {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d)
  (m₀ uT : TimeDependentMFGChallenge.Field d) : Prop
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->

---
type: "theorem"
title: "Uniqueness for first-order HJB equations on the cylinder"
summary: "Two periodic C1 solutions of a first-order terminal-value HJB equation on the torus cylinder with matching terminal data coincide on the entire interval."
tags: ["mfg", "uniqueness", "hjb", "time-dependent"]
aliases: []
lean: ["MFG.Uniqueness.cylinder_firstOrder_hjb_unique"]
challenge: "Challenges.MFG.Uniqueness.TimeDependentComparison"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $T \in \mathbb{R}$ with $T > 0$, let $H : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R}^d \to \mathbb{R}$, and let $u_1, u_2$ be [[Cylinder-Test-Function|periodic $C^1$ cylinder test functions]]. Assume that:
- for every $t \in [0, T]$, $x \in \mathbb{T}^d$, and $k \in \{1, 2\}$,
$$
-\partial_t u_k(t, x) + H\bigl((t, x), D u_k(t, x)\bigr) = 0,
$$
where $\partial_t u_k$ and $D u_k = (\partial_1 u_k, \dots, \partial_d u_k)$ are the cylinder time and spatial derivatives of $u_k$;
- for every $x \in \mathbb{T}^d$, $u_1(T, x) = u_2(T, x)$ on the cylinder.

Then $u_1(t, x) = u_2(t, x)$ for every $t \in [0, T]$ and $x \in \mathbb{T}^d$.

## Why it matters

It gives classical uniqueness of the value function for first-order terminal-value Hamilton–Jacobi–Bellman equations on the periodic torus cylinder once the running cost is fixed.

## Proof idea

Apply [[Cylinder-First-Order-HJB-Comparison]] twice, once to $(u_1, u_2)$ and once to $(u_2, u_1)$, and conclude by antisymmetry.

## Fidelity

Evans (2010), §10.2, printed pp. 586 to 587, is the nearest source, and this note does not formalize its printed theorem. Evans's uniqueness theorem is on p. 587: for bounded uniformly continuous viscosity solutions on $\mathbb{R}^n\times[0,T]$ with the same initial datum, under the Lipschitz conditions $|H(p,x)-H(q,x)|\le C|p-q|$ and $|H(p,x)-H(p,y)|\le C|x-y|(1+|p|)$, there is at most one solution. The lemma on p. 586, which is the one the earlier version of this note pointed to, only extends the viscosity inequalities to the endpoint $t=T$ by an extremum argument. What is proved here is a classical periodic case: two globally $C^1$ periodic solutions of a terminal-value problem on the torus cylinder, with $H$ arbitrary and time dependent, for which uniqueness follows from a maximum comparison ([[Cylinder-First-Order-HJB-Comparison]]) with no Lipschitz condition on $H$. This is a restricted case of the viscosity theorem in the sense of section 7 of `plan.md`: it does not cover a viscosity solution that is not $C^1$, such as $u(t,x)=|\sin(2\pi x)|$ for $H=0$, and the periodic setting is the project's concrete model, not Evans's. It does not count as Evans's theorem.

Vacuity check: `C1PeriodicTest d` carries `ContDiff ℝ 1`, so all derivatives are genuine; no integrals or divisions appear; the hypotheses are satisfiable (e.g. $u_1 = u_2 = 0$, $H = 0$, $T = 1$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.TimeDependentComparison`

**Lean:** `MFG.Uniqueness.cylinder_firstOrder_hjb_unique`, in `MFG.Uniqueness.TimeDependentComparison`

```lean
MFG.Uniqueness.cylinder_firstOrder_hjb_unique {d : ℕ} {T : ℝ} (hT : 0 < T)
  (H : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
  (u₁ u₂ : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d)
  (heq₁ :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (x : UnitAddTorus (Fin d)),
        (-u₁.timeDeriv (t, x) + H (t, x) fun i => u₁.spaceDeriv i (t, x)) = 0)
  (heq₂ :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (x : UnitAddTorus (Fin d)),
        (-u₂.timeDeriv (t, x) + H (t, x) fun i => u₂.spaceDeriv i (t, x)) = 0)
  (hT_eq : ∀ (x : UnitAddTorus (Fin d)), u₁.toCylinder (T, x) = u₂.toCylinder (T, x)) (t : ℝ) :
  t ∈ Set.Icc 0 T → ∀ (x : UnitAddTorus (Fin d)), u₁.toCylinder (t, x) = u₂.toCylinder (t, x)
```

**Proof record:** [[Cylinder-First-Order-HJB-Unique.proof]]

## Lean dependencies

- [[Cylinder-Test-Function]]
<!-- generated:end -->

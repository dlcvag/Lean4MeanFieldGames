---
type: "definition"
title: "Weak growth"
summary: "Coercive bounds on the Hamiltonian, with only a continuous bound on its momentum gradient."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Hamiltonian.HypothesisWeakGrowth", "StationaryMFGChallenge.Hamiltonian.HypothesisWeakGrowth.mk", "StationaryMFGChallenge.Hamiltonian.HypothesisWeakGrowth.C", "StationaryMFGChallenge.Hamiltonian.HypothesisWeakGrowth.α", "StationaryMFGChallenge.Hamiltonian.HypothesisWeakGrowth.β", "StationaryMFGChallenge.Hamiltonian.HypothesisWeakGrowth.f"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude", "codex"]
---

## Statement

Let $H$ and $D_pH$ be functions as in [[FGU-Regularity-H]]. They have **weak growth with constants $C, \alpha, \beta$ and bound $f$** if $C, \alpha, \beta$ are real numbers with $C > 0$, $\alpha > 1$ and $\beta > 0$, $f : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ is a function that is continuous on $\mathbb{R}^d \times (0,\infty)$ and doesn't depend on $x$, and for almost every $x$ in the [[FGU-Unit-Cube|unit cube]], all $p \in \mathbb{R}^d$ and all $m > 0$,
$$
H(x,0,m) \le -\frac{m^\beta}{C} + C, \qquad \Vert D_pH(x,p,m) \Vert_\infty \le f(p,m), \qquad H(x,p,m) \ge \frac{\Vert p \Vert_\infty^\alpha}{C} - C (m^\beta + 1),
$$
where $\Vert \cdot \Vert_\infty$ is the sup norm on $\mathbb{R}^d$. The constants and $f$ are part of the assumption. (H1) is not.

## Why it matters

It's the growth assumption of the third main theorem, the weakest of the three.

## Fidelity

This is `onH.weakgrowth`, with bounds `eq:assH.upper.weak`, `eq:assH.DpH.upper.weak` and `eq:assH.lower.weak`. Differences:

- **The bound $f$.** The paper says "$|D_pH(x,p,m)| \le f(p,m)$ for some continuous $f$", inside a sentence quantified over $x$, so the placement of the existential is ambiguous. Here there is one continuous $f$, uniform in $x$, as in the previous version. The earlier note recorded that the proof of `thm:main-weak.power.growth` uses this bound to conclude that $D_pH(x,D\upsilon(x),\mu(x))$ is in $L^\infty$ for every bounded test pair with positive lower bound, which a uniform $f$ gives and a separate $f_x$ for each $x$ doesn't. The fibrewise reading would make the bound automatic from (H1), by taking $f_x = |D_pH(x,\cdot,\cdot)|$.
- **Sup norm.** As in [[FGU-Power-Growth-Assumption]]. A continuous bound in one norm is one in the other, up to a dimensional factor. This is argued here, not proved in Lean.
- **Constants and $f$ as fields,** as in that note. The previous version had $f$ as an existential inside a proposition. Now it's a data field of the structure. A theorem that assumes the structure holds for every admissible $f$, so the meaning is the same.
- **No (H1),** as in that note. The theorem assumes it through [[FGU-Monotonicity-Assumption]].

**Owner's ruling.** The owner, an author of the paper, confirmed on 16 December 2026 that one continuous $f$ is chosen once, before the almost-everywhere quantifier in $x$, so the bound is uniform in $x$ (the reading the formal statement uses). The 3 November comparison's example $H(x,p,m)=a(x)p^2-m$, with $a\ge1$ essentially unbounded, distinguishes the two readings: it has fibrewise majorants but no uniform one.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Hamiltonian.HypothesisWeakGrowth`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Hamiltonian.HypothesisWeakGrowth {d : ℕ}
  (H : StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d) :
  Type
```

## Lean dependencies

- [[FGU-Unit-Cube]]
<!-- generated:end -->

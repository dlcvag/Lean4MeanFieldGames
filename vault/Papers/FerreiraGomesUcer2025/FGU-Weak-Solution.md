---
type: "definition"
title: "Weak solution"
summary: "For every test pair, an integrable integrand with nonnegative integral; regularity is stated separately."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Solutions.Weak.IsWeakSolution"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude", "codex"]
---

## Statement

Let $V, m, u : \mathbb{R}^d \to \mathbb{R}$ be [[FGU-Unit-Cube|fields]], let $Du$ be a [[FGU-Partial-Derivative|gradient field]], and let $H, D_pH$ be supplied Hamiltonian data. Write $Q$ for the [[FGU-Unit-Cube|unit cube]]. The triple $(m, u, Du)$ is a **weak solution for $V$, $H$ and $D_pH$** if, for every [[FGU-Weak-Test-Pair|test pair]] $(\mu, \upsilon)$ with gradient $D\upsilon$, the function
$$
\begin{aligned}
F(x)={}&\bigl(-\upsilon-H(x,D\upsilon,\mu)+V\bigr)(\mu-m)\\
&+\mu \, D_pH(x,D\upsilon,\mu)\cdot(D\upsilon-Du)+(\mu-1)(\upsilon-u)
\end{aligned}
$$
is integrable on $Q$ and satisfies
$$
0\leq\int_Q F(x)\,dx.
$$
The dot is the standard dot product. Integrability of $F$ for every test pair is part of this definition, so the inequality never holds through the convention that the integral of a non-integrable function is $0$.

No regularity of $m$ or $u$, no sign of $m$, and no relation between $Du$ and $u$ is part of this definition. The theorem states those separately, as [[FGU-Solution-Regularity]].

## Why it matters

It's the first half of the conclusion of the third main theorem.

## Fidelity

This is the inequality of `def:weak` and `def:weak-solution-concept`, with the integrand and its signs unchanged from the previous version here.

**Integrability of the integrand is required.** For every test pair the definition asks that $F \in L^1(Q)$, together with the inequality. The first version of the challenge submitted to the Palomar registry stated the inequality alone; the submission's commit `580ce02`, of 11 November 2026, restored the clause, and this is that version. So the audit's example of 4 November is excluded again: in dimension one, with $H = D_pH = m = u = Du = 0$ and the periodic potential $V(x) = -1/x$ on $0 < x < 1$, every $F$ is $V\mu - \upsilon$, which isn't integrable, so the predicate fails.

**Weaker than the version here before 11 November in one way: the candidate conditions are gone.** That version contained $m, u \in L^1(Q)$, $m \ge 0$ almost everywhere, and that each component of $Du$ is the weak derivative of $u$. This version contains none of them. The theorem that concludes a weak solution also concludes [[FGU-Solution-Regularity]], which restores them with the stronger exponents.

**Owner's ruling.** The paper's general definition assumes only measurable $V$ and doesn't say whether its integral must be finite or may be an extended integral. Those data alone don't guarantee finiteness, as the example shows. The owner, an author of the paper, confirmed on 16 December 2026 that the integrand must be integrable for every test pair, as the Lean requires (the reading the formal statement uses).

Test densities are bounded below everywhere, not almost everywhere: see [[FGU-Weak-Test-Pair]] for why this tests the same inequalities. The integral depends only on the almost-everywhere classes of $m$, $u$ and $Du$ on $Q$.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Solutions.Weak.IsWeakSolution`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Solutions.Weak.IsWeakSolution {d : ℕ} (V : StationaryMFGChallenge.Field d)
  (H : StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d)
  (Du : StationaryMFGChallenge.Gradient d) (m u : StationaryMFGChallenge.Field d) : Prop
```

## Lean dependencies

- [[FGU-Partial-Derivative]]
- [[FGU-Unit-Cube]]
<!-- generated:end -->

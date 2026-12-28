---
type: "theorem"
title: "Pointwise Hamiltonian-flux defect vanishing characterization"
summary: "For a convex Hamiltonian differentiable at p with gradient g, finite perspective and vanishing Hamiltonian-flux defect hold if and only if w = -m g."
tags: ["mfg", "potential-mfg", "convexity"]
aliases: []
lean: ["MFG.Potential.hamiltonian_flux_defect_eq_zero_iff"]
challenge: "Challenges.MFG.Potential.Defect"
sources: ["gomesTimeDependentFirstOrder2024", "Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real inner product space, and let $H : E \to \mathbb{R}$ be convex on $E$ and Fréchet differentiable at $p \in E$ with derivative $q \mapsto \langle g, q \rangle$ for some $g \in E$. Let $L : E \to [-\infty, +\infty]$ be the [[Fenchel-Conjugate|Fenchel conjugate]] [[Hamiltonian-Lagrangian|Lagrangian]] $L(v) = \sup_{q \in E} (\langle v, q \rangle - H(q))$, and let $\Phi(m, w)$ be the density-flux [[Potential-Perspective-Functional|perspective functional]] defined by $\Phi(m, w) = m \, L(-m^{-1} w)$ for $m > 0$, $\Phi(0, 0) = 0$, and $\Phi(m, w) = +\infty$ otherwise. For every $m \ge 0$ and $w \in E$:

1. One has $\Phi(m, w) < +\infty$ and $m H(p) + \Phi(m, w)_{\mathbb{R}} + \langle w, p \rangle = 0$ if and only if $w = -m g$.
2. $\Phi(m, -m g)_{\mathbb{R}} = m (\langle g, p \rangle - H(p))$.

## Why it matters

This identifies the optimal momentum flux $w = -m \nabla_p H(p)$ in potential mean-field games, including the vacuum case $m = 0$ where finiteness of the perspective forces $w = 0$. It supplies the exact equality condition needed for zero primal–dual gap and saddle-point optimality.

## Proof idea

Convexity of $H$ and Fréchet differentiability at $p$ give the supporting inequality $H(p) + \langle g, q - p \rangle \le H(q)$ for all $q \in E$, which evaluates $L(g) = \langle g, p \rangle - H(p)$ and hence $\Phi(m, -m g) = m(\langle g, p \rangle - H(p))$ for all $m \ge 0$ (including $m = 0$). This immediately yields the second conclusion and the reverse implication. For the forward implication, if $m = 0$ then $\Phi(0, w) < +\infty$ forces $w = 0 = -0 \cdot g$. If $m > 0$, vanishing of the defect shows that $p$ maximizes $q \mapsto \langle v, q \rangle - H(q)$ over $E$ for $v = -m^{-1} w$; taking the Fréchet derivative at $p$ yields $\langle v - g, \cdot \rangle = 0$, hence $v = g$ and $w = -m g$.

## Fidelity

Sources: Gomes and Ricciardi (`gomesTimeDependentFirstOrder2024`, ESAIM: COCV **32** (2026), Paper No. 20), §2.2, Definition 2.4, p. 7, §3.1, Proposition 3.2, pp. 9–10, and §6, proof of Theorem 2.6, pp. 26–27; Ekeland and Témam (`Ekeland`, SIAM 1999), Ch. I, §5, Proposition 5.1 and Corollary 5.2, pp. 21–22.

Differences from the sources: generalized from $\mathbb{R}^d$ to any real inner product space $E$, requiring convexity of $H$ on $E$ and Fréchet differentiability only at the single point $p$ (no global $C^1$ regularity or superlinearity assumption).

Vacuity check: bundling $\Phi(m, w) < +\infty$ inside the equivalence prevents spurious zeroes from `EReal.toReal ⊤ = 0` (such as $m = 0$, $w \ne 0$, $\langle w, p \rangle = 0$). For the second conjunct, $\Phi(m, -m g)$ is proved equal to the finite real $(m(\langle g, p \rangle - H(p)) : \mathrm{EReal})$ for every $m \ge 0$, so `.toReal` is genuine. Differentiability is supplied by explicit `HasFDerivAt` rather than `fderiv`. All hypotheses are satisfied by e.g. $E = \mathbb{R}$, $H(p) = p^2 / 2$, $p = 1$, $g = 1$, $m = 1$, $w = -1$.

Blocking note: this declaration is not in a challenge file because its signature references `MFG.Potential.perspective` and `MFG.Potential.hamiltonianLagrangian`, both defined in `lean/MFG/Potential/Defect.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.Defect`

**Lean:** `MFG.Potential.hamiltonian_flux_defect_eq_zero_iff`, in `MFG.Potential.Defect`

```lean
MFG.Potential.hamiltonian_flux_defect_eq_zero_iff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {H : E → ℝ} (hH_conv : ConvexOn ℝ Set.univ H) {p g : E}
  (hH_diff : HasFDerivAt H ((innerSL ℝ) g) p) {m : ℝ} (hm : 0 ≤ m) (w : E) :
  (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian H) m w < ⊤ ∧
        m * H p + (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian H) m w).toReal +
            inner ℝ w p =
          0 ↔
      w = -m • g) ∧
    (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian H) m (-m • g)).toReal =
      m * (inner ℝ g p - H p)
```

**Proof record:** [[Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization.proof]]

## Lean dependencies

- [[Hamiltonian-Lagrangian]]
- [[Potential-Perspective-Functional]]
<!-- generated:end -->

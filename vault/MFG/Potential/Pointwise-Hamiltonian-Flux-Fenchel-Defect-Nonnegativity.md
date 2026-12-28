---
type: "theorem"
title: "Pointwise Hamiltonian-flux Fenchel defect nonnegativity"
summary: "The Hamiltonian-flux Fenchel-Young defect m H(p) + Phi(m, w) + <w, p> is nonnegative whenever m >= 0 and the perspective functional Phi(m, w) is finite."
tags: ["mfg", "potential-mfg", "convexity"]
aliases: []
lean: ["MFG.Potential.hamiltonian_flux_defect_nonneg"]
challenge: "Challenges.MFG.Potential.Defect"
sources: ["gomesTimeDependentFirstOrder2024", "Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real inner product space and let $H : E \to \mathbb{R}$. Let $L : E \to [-\infty, +\infty]$ be the [[Hamiltonian-Lagrangian|Lagrangian]] given by the [[Fenchel-Conjugate|Fenchel conjugate]] of $H$ via the Riesz pairing, $L(v) = \sup_{q \in E} (\langle v, q \rangle - H(q))$, and let $\Phi : \mathbb{R} \times E \to [-\infty, +\infty]$ be the density-flux [[Potential-Perspective-Functional|perspective functional]] defined by $\Phi(m, w) = m \, L(-m^{-1} w)$ for $m > 0$, $\Phi(0, 0) = 0$, and $\Phi(m, w) = +\infty$ otherwise. For every $m \ge 0$ and $w, p \in E$ such that $\Phi(m, w) < +\infty$, letting $\Phi(m, w)_{\mathbb{R}}$ denote the real value of $\Phi(m, w)$, one has
$$
0 \le m H(p) + \Phi(m, w)_{\mathbb{R}} + \langle w, p \rangle.
$$

## Why it matters

This is the momentum-flux half of the pointwise Fenchel–Young inequality in the Benamou–Brenier / potential-MFG formulation. Integrating it together with the coupling Fenchel defect yields primal–dual weak duality for both time-dependent and stationary potential mean-field games.

## Proof idea

If $m = 0$, finiteness of $\Phi(0, w)$ forces $w = 0$ and $\Phi(0, 0) = 0$, making all terms zero. If $m > 0$, then $L(-m^{-1} w) \ge \langle -m^{-1} w, p \rangle - H(p) > -\infty$, and finiteness of $m L(-m^{-1} w)$ forces $L(-m^{-1} w)$ to be a finite real number $r$. Multiplying $\langle -m^{-1} w, p \rangle - H(p) \le r$ by $m > 0$ gives $0 \le m H(p) + m r + \langle w, p \rangle$.

## Fidelity

Sources: Gomes and Ricciardi (`gomesTimeDependentFirstOrder2024`, ESAIM: COCV **32** (2026), Paper No. 20), §2.2, Definition 2.4, p. 7, §3.1, Proposition 3.2, pp. 9–10, and §6, proof of Theorem 2.6, pp. 26–27; Ekeland and Témam (`Ekeland`, SIAM 1999), Ch. I, §4, Proposition 4.1, p. 18.

Differences from the sources: generalized from $\mathbb{R}^d$ to an arbitrary real inner product space $E$ (not required to be finite-dimensional or complete), with no convexity, differentiability, or growth assumptions on $H$.

Vacuity check: in `perspective`, the division $-m^{-1} \cdot w$ is only evaluated on the branch $0 < m$, never at $m = 0$. When $m = 0$, `hpersp` rules out $w \ne 0$ (where `perspective = ⊤`), giving `perspective = 0`; when $m > 0$, `hamiltonianLagrangian H (-m⁻¹ • w)` is bounded below by the finite real $\langle -m^{-1} w, p \rangle - H(p)$ and bounded above by `hpersp`, so `.toReal` is always evaluated on a finite real value. All hypotheses are satisfied by e.g. $E = \mathbb{R}$, $H(p) = p^2 / 2$, $m = 1$, $w = -1$, $p = 1$.

Blocking note: this declaration is not in a challenge file because its signature references `MFG.Potential.perspective` and `MFG.Potential.hamiltonianLagrangian`, both defined in `lean/MFG/Potential/Defect.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.Defect`

**Lean:** `MFG.Potential.hamiltonian_flux_defect_nonneg`, in `MFG.Potential.Defect`

```lean
MFG.Potential.hamiltonian_flux_defect_nonneg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (H : E → ℝ) {m : ℝ} (hm : 0 ≤ m) {w p : E}
  (hpersp : MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian H) m w < ⊤) :
  0 ≤
    m * H p + (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian H) m w).toReal +
      inner ℝ w p
```

**Proof record:** [[Pointwise-Hamiltonian-Flux-Fenchel-Defect-Nonnegativity.proof]]

## Lean dependencies

- [[Hamiltonian-Lagrangian]]
- [[Potential-Perspective-Functional]]
<!-- generated:end -->

---
type: "theorem"
title: "The sup-convolution of a viscosity subsolution"
summary: "If a bounded upper semicontinuous u is a viscosity subsolution of H(x, Du) <= 0, its sup-convolution u^eps is a Lipschitz viscosity subsolution of H(x + eps Du, Du) <= 0, of |Du| <= delta/eps, and of min over |z| <= delta of H(x + z, Du) <= 0, with delta = 2 sqrt(M eps)."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "sup-convolution"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.quadraticSupConvolution_isStaticViscositySubsolution_shift", "PDEBase.HamiltonJacobi.quadraticSupConvolution_isStaticViscositySubsolution_norm_le", "PDEBase.HamiltonJacobi.lipschitzWith_quadraticSupConvolution", "PDEBase.HamiltonJacobi.quadraticSupConvolution_isStaticViscositySubsolution_min"]
challenge: "Challenges.PDEBase.HamiltonJacobi.SupConvolutionSubsolution"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $\varepsilon > 0$, $M \in \mathbb{R}$, $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and let $u : \mathbb{R}^n \to \mathbb{R}$ be upper semicontinuous with $|u(y)| \le M$ for every $y$. Let $u^\varepsilon$ be its [[Quadratic-Sup-Convolution]] and $\delta = 2\sqrt{M\varepsilon}$.

1. If $u$ is a [[Static-Viscosity-Subsolution]] of $H(x, Du) \le 0$ in $\mathbb{R}^n$, then $u^\varepsilon$ is a static viscosity subsolution of $H(x + \varepsilon Du^\varepsilon, Du^\varepsilon) \le 0$ in $\mathbb{R}^n$.
2. $u^\varepsilon$ is a static viscosity subsolution of $|Du^\varepsilon| - \delta/\varepsilon \le 0$ in $\mathbb{R}^n$.
3. $u^\varepsilon$ is Lipschitz on $\mathbb{R}^n$ with constant $\delta/\varepsilon$.
4. If $H$ is continuous and $u$ is a static viscosity subsolution of $H(x, Du) \le 0$ in $\mathbb{R}^n$, then $u^\varepsilon$ is a static viscosity subsolution of $\widetilde H(x, Du^\varepsilon) \le 0$ in $\mathbb{R}^n$, where $\widetilde H(x, p) = \min_{|z| \le \delta} H(x + z, p)$.

## Why it matters

It replaces a merely upper semicontinuous subsolution by a Lipschitz and semiconvex one, at the price of a small perturbation of the Hamiltonian. This is the prototype of the regularization used in comparison proofs and in the later chapters of Tran's book.

## Proof idea

Every supergradient $p$ of $u^\varepsilon$ at $x$ is a supergradient of $u$ at $x + \varepsilon p$, with $|p| \le 2\sqrt{M/\varepsilon} = \delta/\varepsilon$ ([[Quadratic-Sup-Convolution-Properties]], part 3). The subsolution inequality of $u$ at $x + \varepsilon p$ gives (1), and the bound on $|p|$ gives (2). A function whose superdifferential is everywhere bounded by $\delta/\varepsilon$ and which is semiconvex is Lipschitz with that constant, which gives (3). For (4), $|\varepsilon p| \le \delta$, so $\widetilde H(x, p) \le H(x + \varepsilon p, p) \le 0$.

## Fidelity

Tran (2021), Example F.3, `appendix-sup-convolution.tex`, lines 115–144: (1) is `eq: HJ sup-conv 2` (lines 128–130), (2) lines 132–134, (3) line 135, (4) lines 136–143.

Differences:

- The subsolution notion is the static one of Definition 1.9 through Fréchet superdifferentials on all of $\mathbb{R}^n$, [[Static-Viscosity-Subsolution]], written for the equation $F(x, r, p) = H(x, p)$ with no dependence on $r$, as the book's $H(x, Du) \le 0$. The book applies it to an upper semicontinuous $u$; the Lean predicate does not ask continuity of $u$, which is a hypothesis.
- Parts 1 to 3 do not assume $H$ continuous, which the book assumes throughout; only part 4 uses it, for the minimum over the ball to be attained. The Lean writes $\widetilde H$ as the infimum (`sInf`) of the values $H(x + z, p)$ over the closed ball $|z| \le \delta$, which is the book's minimum when $H$ is continuous.
- The book takes $M > 0$ with $\|u\|_{L^\infty} \le M$; the Lean takes the bound at every point (see [[Quadratic-Sup-Convolution-Properties]]).
- The Lipschitz constant is the nonnegative real $2\sqrt{M\varepsilon}/\varepsilon = \delta/\varepsilon$.

Vacuity check: the hypotheses are satisfiable ($u = 0$, $M = 0$, $H(x, p) = |p|$: then $u$ is a subsolution, and $u^\varepsilon = 0$). The infimum in part 4 is of a nonempty compact image under a continuous function, so it is attained and not junk; $\varepsilon > 0$, so no division by zero. No integral appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.SupConvolutionSubsolution`

**Lean:** `PDEBase.HamiltonJacobi.quadraticSupConvolution_isStaticViscositySubsolution_shift`, in `PDEBase.HamiltonJacobi.SupConvolutionSubsolution`

```lean
PDEBase.HamiltonJacobi.quadraticSupConvolution_isStaticViscositySubsolution_shift {n : ℕ} {ε M : ℝ}
  (hε : 0 < ε) {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ} (husc : UpperSemicontinuous u)
  (hbound : ∀ (y : EuclideanSpace ℝ (Fin n)), |u y| ≤ M)
  (hsub : PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ (fun x x_1 p => H x p) u) :
  PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ (fun x x_1 p => H (x + ε • p) p)
    (AnalysisBase.Convex.quadraticSupConvolution ε u)
```

**Proof record:** [[Sup-Convolution-Of-Viscosity-Subsolution.proof]]

## Lean dependencies

- [[Quadratic-Sup-Convolution]]
- [[Static-Viscosity-Subsolution]]
<!-- generated:end -->

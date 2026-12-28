---
type: "theorem"
title: "Comparison for the static Hamilton–Jacobi equation under a modulus condition"
summary: "The comparison principle for u + H(x, Du) = 0 holds when the Lipschitz structure of H is replaced by a modulus condition |H(x,p) - H(y,p)| <= w((1+|p|)|x-y|), |H(x,p) - H(x,q)| <= w(|p-q|) with w(r) -> 0 as r -> 0+, and then bounded uniformly continuous solutions are unique."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.staticViscosity_comparison_of_modulus", "PDEBase.HamiltonJacobi.staticViscosity_unique_of_modulus"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticComparisonModulus"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $\omega : \mathbb{R} \to \mathbb{R}$ satisfy $\omega(r) \to 0$ as $r \to 0^+$ (limit along $r \ge 0$). Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy, for all $x, y, p, q$,
$$
\lvert H(x, p) - H(y, p)\rvert  \le \omega\big((1 + \Vert p\Vert )\,\Vert x - y\Vert \big), \qquad \lvert H(x, p) - H(x, q)\rvert  \le \omega(\Vert p - q\Vert ).
$$

1. (Comparison.) Let $u, v : \mathbb{R}^n \to \mathbb{R}$ be bounded and uniformly continuous, $u$ a [[Static-Viscosity-Subsolution]] and $v$ a [[Static-Viscosity-Supersolution]] of $u + H(x, Du) = 0$ on $\mathbb{R}^n$. Then $u \le v$ on $\mathbb{R}^n$.
2. (Uniqueness.) Two bounded uniformly continuous [[Static-Viscosity-Solution]]s of $u + H(x, Du) = 0$ on $\mathbb{R}^n$ coincide.

## Why it matters

It is the first item of Tran's Remark 1.21: the Lipschitz structure $C(1 + \|p\|)\|x - y\|$, $C\|p - q\|$ of [[Static-Viscosity-Comparison]] is not needed, only a modulus of continuity of that shape. It covers Hamiltonians that are merely uniformly continuous in the stated scaled sense, and it is the form of the structure condition used in Remark 1.37 for the truncated Hamiltonian.

## Proof idea

The doubling of variables of [[Static-Viscosity-Comparison]] with the penalised function $u(x) - v(y) - \|x - y\|^2/\varepsilon^2 - \varepsilon(\|x\|^2 + \|y\|^2)$. Suppose $\sigma = u(x_1) - v(x_1) > 0$ at some point. Choose $\rho > 0$ with $\omega < \sigma/8$ on $[0, \rho)$ and then $\varepsilon$ so small that the three arguments of $\omega$ that occur, namely the distance between the two test momenta, which is of order $\varepsilon\|x_\varepsilon\|$, and the products $(1 + \|p\|)\|x_\varepsilon - y_\varepsilon\|$, are below $\rho$ (using $\|x_\varepsilon - y_\varepsilon\|^2/\varepsilon^2 \to 0$ and $\varepsilon\|x_\varepsilon\| \to 0$). The sub- and supersolution inequalities at the maximum point then bound $\sigma$ by a sum of terms each below $\sigma/8$, a contradiction. Uniqueness is two applications of comparison.

## Fidelity

1. Tran (2021), Remark 1.21, first item (label `rem:2-comment`), `chapter1-HJ.tex`, lines 966–978, with the condition `con:H-modulus` at lines 970–973; the proof is that of Theorem 1.18 (lines 840–941), as the book says. Uniqueness is Corollary 1.20 (lines 957–964) under the modulus condition.
2. Differences from the book:
   - The book takes $\omega : [0, \infty) \to [0, \infty)$ with $\lim_{r \to 0}\omega(r) = 0$ and states the conclusion as "the comparison principle holds", for solutions in $\mathrm{BUC}(\mathbb{R}^n)$ and the equation $u + H(x, Du) = 0$. The Lean takes any $\omega : \mathbb{R} \to \mathbb{R}$ with $\omega \to 0$ along $r \ge 0$; monotonicity and nonnegativity are not assumed (nonnegativity on the range used follows from the two inequalities), so the statement is slightly more general.
   - The book says only that the proof is the same as for Theorem 1.18. The Lean carries it out; the choice of $\varepsilon$ in terms of $\rho$ is the one point that differs from the Lipschitz case.
   - Sub- and supersolutions are in the one-sided sense of [[Static-Viscosity-Subsolution]] and [[Static-Viscosity-Supersolution]] (via Fréchet super- and subdifferentials), with boundedness and uniform continuity kept as separate hypotheses.
   - Item 2 of Remark 1.21 (the mismatch discussed in the notes on misprints 4 and 5) and item 3 (one of the two functions Lipschitz, [[Static-Viscosity-Comparison-Lipschitz]]) are separate.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \|p\|$ with $\omega(r) = r$, $u = -1$, $v = 1$ (constants, so bounded and uniformly continuous, with $D^+u = D^-v = \{0\}$ at every point and $u + H(x, 0) = -1 \le 0$, $v + H(x, 0) = 1 \ge 0$). No derivative, integral, supremum or division is used with a junk value: the differentials are inequality-defined sets. The conclusion is not trivial: it fails if $u$ is not a subsolution.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the first item of Remark 1.21; rows 4 and 5 concern the numbering and a letter in its second item. The first item is read as printed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticComparisonModulus`

**Lean:** `PDEBase.HamiltonJacobi.staticViscosity_comparison_of_modulus`, in `PDEBase.HamiltonJacobi.StaticComparisonModulus`

```lean
PDEBase.HamiltonJacobi.staticViscosity_comparison_of_modulus {n : ℕ} {ω : ℝ → ℝ}
  (hω : Filter.Tendsto ω (nhdsWithin 0 (Set.Ici 0)) (nhds 0))
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hHx : ∀ (x y p : EuclideanSpace ℝ (Fin n)), |H x p - H y p| ≤ ω ((1 + ‖p‖) * ‖x - y‖))
  (hHp : ∀ (x p q : EuclideanSpace ℝ (Fin n)), |H x p - H x q| ≤ ω ‖p - q‖)
  {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu_bdd : Bornology.IsBounded (Set.range u))
  (hu_uc : UniformContinuous u) (hv_bdd : Bornology.IsBounded (Set.range v))
  (hv_uc : UniformContinuous v)
  (hu_sub : PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)
  (hv_sup :
    PDEBase.HamiltonJacobi.IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v)
  (x : EuclideanSpace ℝ (Fin n)) : u x ≤ v x
```

**Proof record:** [[Static-Viscosity-Comparison-Modulus.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->

---
type: "theorem"
title: "Conserved quantities of the adjoint method for first-order Hamilton–Jacobi equations"
summary: "If u solves -u_t + H(x, Du) = 0 and ρ solves ρ_t - div(D_pH(x, Du) ρ) = 0, periodic in x, and F Poisson-commutes with H, then t ↦ ∫ F(x, Du) ρ is constant; in particular ∫ H(x, Du) ρ is conserved (GPV Proposition 5.5)."
tags: ["pde", "hamilton-jacobi", "adjoint-method"]
aliases: []
lean: ["PDEBase.FokkerPlanck.adjoint_conserved_quantity", "PDEBase.FokkerPlanck.adjoint_hamiltonian_conserved"]
challenge: "Challenges.PDEBase.FokkerPlanck.AdjointEstimates"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$. Let $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ be $C^2$ and $F : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ be $C^1$, both $\mathbb{Z}^d$-periodic in $x$ for each $p$ ([[Smooth-Periodic-Function]]). Let $u$ be $C^2$ and $\rho$ be $C^1$ on $\mathbb{R}^d \times [0, T]$, both periodic in $x$ for each $t \in [0, T]$, and suppose that on $\mathbb{R}^d \times [0, T]$, with the time derivative within $[0, T]$ and classical coordinate derivatives,
$$
-\partial_t u + H(x, Du) = 0, \qquad \partial_t\rho - \sum_{i=1}^d\partial_{x_i}\bigl(\partial_{p_i}H(x, Du)\,\rho\bigr) = 0.
$$
Suppose the Poisson bracket vanishes: $\{H, F\}(x, p) = \sum_{i=1}^d\bigl(\partial_{x_i}H\,\partial_{p_i}F - \partial_{p_i}H\,\partial_{x_i}F\bigr)(x, p) = 0$ for all $x, p$. Let $Q = (0, 1]^d$ ([[Torus-Measure]]). Then for every $t \in (0, T)$
$$
\frac{d}{dt}\int_Q F\bigl(x, Du(x, t)\bigr)\,\rho(x, t)\,dx = 0.
$$
In particular, without the hypothesis on $F$, $\frac{d}{dt}\int_Q H(x, Du(x, t))\,\rho(x, t)\,dx = 0$ for every $t \in (0, T)$.

## Why it matters

Quantities conserved by the Hamiltonian flow $\dot x = -D_pH$, $\dot p = D_xH$ remain conserved when averaged against the adjoint density. In mean-field games this gives conserved quantities, such as the energy $\int H(x, Du)\,m$, used in the study of long-time behaviour.

## Proof idea

$\frac{d}{dt}\int_Q F(x, Du)\rho = \int_Q F\rho_t + \int_Q D_pF(x, Du)\cdot D(u_t)\,\rho$. Substitute $\rho_t = \operatorname{div}(D_pH\,\rho)$ and $u_t = H(x, Du)$, and integrate the first term by parts over the cell (all functions are periodic): $\int_Q F\operatorname{div}(D_pH\rho) = -\int_Q D_x[F(x, Du)]\cdot D_pH\,\rho$. Expanding $D_x[F(x, Du)]$ and $D_x[H(x, Du)]$ by the chain rule, the terms with $D^2u$ cancel by symmetry of $D^2u$, leaving $\int_Q\{H, F\}(x, Du)\,\rho = 0$. The second statement is $F = H$, since $\{H, H\} = 0$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 5, §5.2, (5.5), the Poisson bracket, and Proposition 5.5, printed pp. 52–53.
2. Differences from the source:
   - The book integrates over $\mathbb{R}^d$ in the statement and the proof of Proposition 5.5, while $u \in C^2(\mathbb{T}^d \times [0, T])$; the integral is over the torus, as the Lean has it (row 2 of `paper_registry/misprints/GomesPimentelVoskanyan2016.md`).
   - The book takes $H$ and $F$ of class $C^1$ and asks nothing of $\rho$. The Lean asks $H \in C^2$ (needed to differentiate $D_pH(x, Du)$ in the adjoint equation), $F \in C^1$, periodicity in $x$, $u \in C^2$ and $\rho \in C^1$ on $\mathbb{R}^d \times [0, T]$; the conclusion is the derivative at interior times $t \in (0, T)$.
   - The torus is modelled by periodic functions on $\mathbb{R}^d$ and integrals over the unit cell; $Du$ is the vector of classical partial derivatives, and $\partial_{x_i}H$, $\partial_{p_i}H$ are Fréchet derivatives of $H$ in the coordinate directions.
3. Vacuity check: all derivatives are genuine by the regularity assumptions ($H \in C^2$, $Du$ of class $C^1$, $\rho \in C^1$); the integrand is continuous and the cell bounded, so the integral is finite; the conclusion is a `HasDerivAt` statement, which asserts differentiability, so it cannot hold by a junk value. Satisfiable: $H(x, p) = \frac12|p|^2 + c$, $u = ct$, $\rho$ any periodic function of $x$ alone, $F$ any $C^1$ function of $p$ alone; and short-time smooth solutions of nontrivial Hamilton–Jacobi equations give nonconstant examples.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.AdjointEstimates`

**Lean:** `PDEBase.FokkerPlanck.adjoint_conserved_quantity`, in `PDEBase.FokkerPlanck.AdjointEstimates.ConservedQuantities`

```lean
PDEBase.FokkerPlanck.adjoint_conserved_quantity {d : ℕ} {T : ℝ} (hT : 0 < T)
  {u ρ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {H F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  (hu : ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => u (x, t))
  (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
  (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => ρ (x, t))
  (hH : ContDiff ℝ 2 H)
  (hH_per : ∀ (p : EuclideanSpace ℝ (Fin d)), AnalysisBase.Domains.IsPeriodic fun x => H (x, p))
  (hF : ContDiff ℝ 1 F)
  (hF_per : ∀ (p : EuclideanSpace ℝ (Fin d)), AnalysisBase.Domains.IsPeriodic fun x => F (x, p))
  (h_hj :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
            H
              (x,
                WithLp.toLp 2 fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) =
          0)
  (h_adj :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
            ∑ i,
              AnalysisBase.Domains.partialDeriv i
                (fun y =>
                  (fderiv ℝ H
                        (y,
                          WithLp.toLp 2 fun j =>
                            AnalysisBase.Domains.partialDeriv j (fun z => u (z, t)) y))
                      (0, EuclideanSpace.single i 1) *
                    ρ (y, t))
                x =
          0)
  (hpoisson :
    ∀ (x p : EuclideanSpace ℝ (Fin d)),
      ∑ i,
          ((fderiv ℝ H (x, p)) (EuclideanSpace.single i 1, 0) *
              (fderiv ℝ F (x, p)) (0, EuclideanSpace.single i 1) -
            (fderiv ℝ H (x, p)) (0, EuclideanSpace.single i 1) *
              (fderiv ℝ F (x, p)) (EuclideanSpace.single i 1, 0)) =
        0)
  (t : ℝ) :
  t ∈ Set.Ioo 0 T →
    HasDerivAt
      (fun s =>
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          F (x, WithLp.toLp 2 fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) *
            ρ (x, s))
      0 t
```

**Proof record:** [[Adjoint-Conserved-Quantities.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->

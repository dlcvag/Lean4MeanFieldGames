---
type: "theorem"
title: "Gibbs–Boltzmann stationary Fokker–Planck identity"
summary: "For any C² potential on ℝᵈ and positive viscosity, the Gibbs–Boltzmann density satisfies the zero-flux identity and the stationary Fokker–Planck equation."
tags: ["mfg", "linear-quadratic", "fokker-planck"]
aliases: []
lean: ["MFG.LinearQuadratic.gaussian_boltzmann_stationary_fp"]
challenge: "Challenges.MFG.LinearQuadratic.StationaryIsotropic"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, let $\nu > 0$ and $c \in \mathbb{R}$, and let $u \in C^2(\mathbb{R}^d, \mathbb{R})$ on Euclidean space $\mathbb{R}^d$. Define the Gibbs–Boltzmann function $m : \mathbb{R}^d \to \mathbb{R}$ by $m(x) = c \exp(-u(x) / \nu)$. Then $m \in C^2(\mathbb{R}^d, \mathbb{R})$, the zero-flux identity
$$
\nu \nabla m(x) + m(x) \nabla u(x) = 0
$$
holds for every $x \in \mathbb{R}^d$, and $m$ satisfies the stationary Fokker–Planck equation
$$
-\nu \Delta m(x) - \operatorname{div}(m \nabla u)(x) = 0
$$
pointwise for every $x \in \mathbb{R}^d$, where the Laplacian and divergence are the traces of the Fréchet derivatives of $\nabla m$ and $m \nabla u$.

## Why it matters

This pointwise reversibility identity decouples the stationary Fokker–Planck equation from the Hamilton–Jacobi equation whenever the drift is a gradient. It immediately verifies the Fokker–Planck equation in [[Stationary-Gaussian-Quadratic-MFG-Exists]], [[Ergodic-LQG-MFG-Isotropic-Exists]], and [[Torus-Second-Order-Quadratic-Gibbs-Exists]].

## Proof idea

Regularity $m \in C^2(\mathbb{R}^d)$ follows from smoothness of the exponential and composition with $u$. Differentiating $m(x) = c \exp(-u(x)/\nu)$ by the chain rule gives $\nabla m(x) = -(m(x)/\nu)\nabla u(x)$, which rearranges to the zero-flux identity $\nu \nabla m + m \nabla u = 0$. Therefore $m \nabla u = -\nu \nabla m$ globally as $C^1$ vector fields; taking the Fréchet derivative and the trace cancels $-\nu \Delta m$ and $-\operatorname{div}(m \nabla u)$ pointwise.

## Fidelity

Source: Gomes, Pimentel, and Voskanyan (2016) (`GPV`), §2.3, printed p. 16. The source uses the Gibbs–Boltzmann ansatz $m = c e^{-u}$ (with $\nu = 1$) in the context of the Gaussian-quadratic example; the Lean theorem states the general $C^2(\mathbb{R}^d)$ pointwise identity for arbitrary viscosity $\nu > 0$, real constant $c \in \mathbb{R}$, and dimension $d \ge 0$.

Vacuity checks: $\nu > 0$ prevents division by zero in $-u(x)/\nu$. The hypothesis `ContDiff ℝ 2 u` ensures $u$ is $C^2$ and the proof establishes `ContDiff ℝ 2 m`, so $\nabla u$, $\nabla m$, and $m \nabla u$ are $C^1$ and no `gradient` or `fderiv` term falls back to its junk value $0$. No integrals appear. When $d = 0$ or $c = 0$ the identities hold trivially without contradiction.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.StationaryIsotropic`

**Lean:** `MFG.LinearQuadratic.gaussian_boltzmann_stationary_fp`, in `MFG.LinearQuadratic.StationaryIsotropic`

```lean
MFG.LinearQuadratic.gaussian_boltzmann_stationary_fp {d : ℕ} {ν : ℝ} (hν : 0 < ν) (c : ℝ)
  {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
  have m := fun x => c * Real.exp (-u x / ν);
  ContDiff ℝ 2 m ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)), ν • gradient m x + m x • gradient u x = 0) ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient m) x) -
            (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)))
              ↑(fderiv ℝ (fun y => m y • gradient u y) x) =
          0
```

**Proof record:** [[Gibbs-Boltzmann-Stationary-Fokker-Planck.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "theorem"
title: "Uniqueness for the heat equation on bounded domains"
summary: "Classical solutions of the inhomogeneous heat equation on a bounded parabolic cylinder are uniquely determined by their right-hand side and parabolic boundary values."
tags: ["pde", "parabolic", "heat-equation"]
aliases: []
lean: ["PDEBase.Parabolic.heat_uniqueness_bounded"]
challenge: "Challenges.PDEBase.Parabolic.HeatUniqueness"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 1$ be an integer, let $U \subseteq \mathbb{R}^n$ be a bounded, nonempty open set, and let $T > 0$. Set $U_T := U \times (0, T]$ and let
$$
\Gamma_T := (\overline{U} \times \{0\}) \cup (\partial U \times [0, T])
$$
be the parabolic boundary of $U_T$. Let $f, g : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ be functions such that $f$ is continuous on $U_T$ and $g$ is continuous on $\Gamma_T$.

Suppose $u_1, u_2 : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ are continuous on $\overline{U_T}$ and belong to $C^2_1(U_T)$ in the sense that, for each $k \in \{1, 2\}$, $x \mapsto u_k(x, t)$ is twice continuously differentiable on $U$ for every $t \in (0, T]$, $t \mapsto u_k(x, t)$ is once continuously differentiable on $(0, T]$ for every $x \in U$, and the spatial first-order partials $\partial_{x_i} u_k$, spatial second-order partials $\partial_{x_i}\partial_{x_j} u_k$ ($1 \le i, j \le n$), and within-$(0, T]$ time derivative $\partial_t u_k$ are jointly continuous on $U_T$. If both $u_1$ and $u_2$ solve
$$
\partial_t u_k(x, t) - \sum_{i=1}^n \partial_{x_i}^2 u_k(x, t) = f(x, t) \quad \text{for all } (x, t) \in U_T,
$$
and satisfy
$$
u_k(x, t) = g(x, t) \quad \text{for all } (x, t) \in \Gamma_T,
$$
then $u_1(x, t) = u_2(x, t)$ for every $(x, t) \in \overline{U_T}$.

## Why it matters

This is the fundamental classical uniqueness theorem for the initial/boundary-value problem of the heat equation on bounded space-time cylinders. It ensures that a classical solution is completely determined by its forcing term and parabolic boundary data, and it serves as a template for uniqueness of linear parabolic equations via maximum and comparison principles.

## Proof idea

Apply the parabolic classical comparison principle to the heat operator $\partial_t - \Delta$ (a uniformly parabolic operator with constant identity diffusion matrix $a^{ij} = \delta_{ij}$ and vanishing drift and zeroth-order terms $b^i = 0$, $c = 0$). Comparing $u_1$ against $u_2$ gives $u_1 \le u_2$ on $\overline{U_T}$, and reversing the roles of $u_1$ and $u_2$ gives $u_2 \le u_1$ on $\overline{U_T}$.

## Fidelity

This formalizes L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.3, Theorem 5 (Uniqueness on bounded domains), printed p. 57. Evans phrases the conclusion as "there exists at most one solution $u \in C^2_1(U_T) \cap C(\overline{U}_T)$"; Lean expresses this directly by taking two solutions $u_1, u_2$ and concluding $u_1 = u_2$ on $\overline{U_T}$. Positive dimension $n \ge 1$ and nonemptiness of $U$ are explicit hypotheses in Lean (implicit in Evans). The data $f, g$ and solutions $u_1, u_2$ are total functions on $\mathbb{R}^n \times \mathbb{R}$, with regularity and equations imposed only on $U_T$, $\Gamma_T$, and $\overline{U_T}$, which is equivalent to functions defined on those subsets. The continuity hypotheses `hf_cont` and `hg_cont` match Evans's $f \in C(U_T)$, $g \in C(\Gamma_T)$ and remain part of the contract even though the proof does not need them. The statement uses only Mathlib primitives, so no project definition-note links are required.

Vacuity check: the hypotheses are satisfiable (for instance, $u_1 = u_2 = 0$, $f = 0$, $g = 0$ on any nonempty bounded open $U$ and $T > 0$). Because $U$ is open and $x \mapsto u_k(x, t)$ is `ContDiffOn ℝ 2` on $U$, the spatial first and second `fderiv ℝ` values at every $(x, t) \in U_T$ are genuine two-sided Fréchet derivatives. Because $T > 0$ makes `(0, T]` satisfy `UniqueDiffOn` and $t \mapsto u_k(x, t)$ is `ContDiffOn ℝ 1` on `(0, T]`, `derivWithin · (Ioc 0 T)` is the genuine within-interval time derivative throughout $(0, T]$ (two-sided on $(0, T)$ and left-hand at $t = T$), avoiding junk values at the top face $t = T$. No `sSup`, integral, or division appears in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.HeatUniqueness`

**Lean:** `PDEBase.Parabolic.heat_uniqueness_bounded`, in `PDEBase.Parabolic.HeatUniqueness`

```lean
PDEBase.Parabolic.heat_uniqueness_bounded {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
  (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) {T : ℝ} (hT : 0 < T)
  {f g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf_cont : ContinuousOn f (U ×ˢ Set.Ioc 0 T))
  (hg_cont : ContinuousOn g (closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T))
  {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
  (hu₁x : ∀ t ∈ Set.Ioc 0 T, ContDiffOn ℝ 2 (fun x => u₁ (x, t)) U)
  (hu₁t : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u₁ (x, t)) (Set.Ioc 0 T))
  (hu₁x_cont :
    ∀ (i : Fin n),
      ContinuousOn (fun p => (fderiv ℝ (fun y => u₁ (y, p.2)) p.1) (EuclideanSpace.single i 1))
        (U ×ˢ Set.Ioc 0 T))
  (hu₁xx_cont :
    ∀ (i j : Fin n),
      ContinuousOn
        (fun p =>
          ((fderiv ℝ (fderiv ℝ fun y => u₁ (y, p.2)) p.1) (EuclideanSpace.single i 1))
            (EuclideanSpace.single j 1))
        (U ×ˢ Set.Ioc 0 T))
  (hu₁t_cont :
    ContinuousOn (fun p => derivWithin (fun s => u₁ (p.1, s)) (Set.Ioc 0 T) p.2) (U ×ˢ Set.Ioc 0 T))
  (hu₁c : ContinuousOn u₁ (closure (U ×ˢ Set.Ioc 0 T)))
  (hu₂x : ∀ t ∈ Set.Ioc 0 T, ContDiffOn ℝ 2 (fun x => u₂ (x, t)) U)
  (hu₂t : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u₂ (x, t)) (Set.Ioc 0 T))
  (hu₂x_cont :
    ∀ (i : Fin n),
      ContinuousOn (fun p => (fderiv ℝ (fun y => u₂ (y, p.2)) p.1) (EuclideanSpace.single i 1))
        (U ×ˢ Set.Ioc 0 T))
  (hu₂xx_cont :
    ∀ (i j : Fin n),
      ContinuousOn
        (fun p =>
          ((fderiv ℝ (fderiv ℝ fun y => u₂ (y, p.2)) p.1) (EuclideanSpace.single i 1))
            (EuclideanSpace.single j 1))
        (U ×ˢ Set.Ioc 0 T))
  (hu₂t_cont :
    ContinuousOn (fun p => derivWithin (fun s => u₂ (p.1, s)) (Set.Ioc 0 T) p.2) (U ×ˢ Set.Ioc 0 T))
  (hu₂c : ContinuousOn u₂ (closure (U ×ˢ Set.Ioc 0 T)))
  (hpde₁ :
    ∀ p ∈ U ×ˢ Set.Ioc 0 T,
      derivWithin (fun s => u₁ (p.1, s)) (Set.Ioc 0 T) p.2 -
          ∑ i,
            ((fderiv ℝ (fderiv ℝ fun y => u₁ (y, p.2)) p.1) (EuclideanSpace.single i 1))
              (EuclideanSpace.single i 1) =
        f p)
  (hpde₂ :
    ∀ p ∈ U ×ˢ Set.Ioc 0 T,
      derivWithin (fun s => u₂ (p.1, s)) (Set.Ioc 0 T) p.2 -
          ∑ i,
            ((fderiv ℝ (fderiv ℝ fun y => u₂ (y, p.2)) p.1) (EuclideanSpace.single i 1))
              (EuclideanSpace.single i 1) =
        f p)
  (hbd₁ : ∀ p ∈ closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T, u₁ p = g p)
  (hbd₂ : ∀ p ∈ closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T, u₂ p = g p)
  (p : EuclideanSpace ℝ (Fin n) × ℝ) : p ∈ closure (U ×ˢ Set.Ioc 0 T) → u₁ p = u₂ p
```

**Proof record:** [[Heat-Uniqueness-Bounded-Domain.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "theorem"
title: "Lasry–Lions uniqueness for classical periodic MFG solutions"
summary: "For nonnegative viscosity, convex Hamiltonian, and strictly monotone coupling, classical C2 spatially periodic solutions of the time-dependent MFG system are unique."
tags: ["mfg", "uniqueness", "time-dependent", "lasry-lions"]
aliases: []
lean: ["MFG.Uniqueness.periodic_mfg_unique_classical"]
challenge: "Challenges.MFG.Uniqueness.TimeDependent"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $T, \nu \in \mathbb{R}$ with $T > 0$ and $\nu \ge 0$, let $H_0 : \mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, let $D_p H_0 : \mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$, let $F : \mathbb{R} \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, and let $u_1, u_2, m_1, m_2 : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$. Assume that:
- for every $t \in [0, T]$, the spatial slices $u_1(t, \cdot), u_2(t, \cdot), m_1(t, \cdot), m_2(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]];
- $u_1, u_2, m_1, m_2 \in C^2(\mathbb{R} \times \mathbb{R}^d)$, with $m_1(t, x) \ge 0$ and $m_2(t, x) \ge 0$ for all $t \in [0, T]$ and $x \in \mathbb{R}^d$;
- $m_1(0, x) = m_2(0, x)$ and $u_1(T, x) = u_2(T, x)$ for every $x \in \mathbb{R}^d$;
- $H_0$ and $F$ are jointly continuous, $D_p H_0 \in C^1(\mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d)$, and for every $t \in (0, T)$ and $p \in \mathbb{R}^d$, $x \mapsto D_p H_0(t, x, p)$ is [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]];
- for every $t \in (0, T)$ and all $x, p, q \in \mathbb{R}^d$, $0 \le H_0(t, x, q) - H_0(t, x, p) - \sum_{i=1}^d (D_p H_0(t, x, p))_i (q_i - p_i)$;
- if $m_1(t, x) \ne m_2(t, x)$ for some $t \in [0, T]$ and $x \in \mathbb{R}^d$, then, integrating over the [[Torus-Measure|unit cell]] $(0, 1]^d$,
$$
0 < \int_0^T \int_{(0,1]^d} \bigl(F(t, x, m_1(t, x)) - F(t, x, m_2(t, x))\bigr)\bigl(m_1(t, x) - m_2(t, x)\bigr)\, dx\, dt;
$$
- for every $t \in [0, T)$, $x \in \mathbb{R}^d$, and $k \in \{1, 2\}$,
$$
-\partial_t u_k(t, x) - \nu \Delta u_k(t, x) + H_0(t, x, D u_k(t, x)) = F(t, x, m_k(t, x)),
$$
where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]] and $D$ is the [[Euclidean-Spatial-Gradient|spatial gradient]];
- for every $t \in (0, T)$, $x \in \mathbb{R}^d$, and $k \in \{1, 2\}$,
$$
\partial_t m_k(t, x) - \nu \Delta m_k(t, x) - \sum_{i=1}^d \partial_i \bigl(y \mapsto m_k(t, y)(D_p H_0(t, y, D u_k(t, y)))_i\bigr)(x) = 0,
$$
where $\partial_i$ is the $i$-th [[Smooth-Periodic-Function|coordinate partial derivative]].

Then $u_1(t, x) = u_2(t, x)$ and $m_1(t, x) = m_2(t, x)$ for every $t \in [0, T]$ and $x \in \mathbb{R}^d$.

## Why it matters

This is the flagship classical uniqueness theorem for time-dependent periodic mean-field game systems, covering both first-order ($\nu = 0$) and second-order ($\nu > 0$) systems with general convex Hamiltonians.

## Proof idea

First convert both classical Fokker–Planck equations to weak spacetime form via [[Periodic-Weak-Fokker-Planck-Of-Classical]], and apply [[Periodic-Second-Order-Lasry-Lions-Pairing]]. Split the resulting zero spacetime integral into the coupling integral and the Hamiltonian Bregman integral; the latter is nonnegative by [[Bregman-Lasry-Lions-Nonnegativity]], so strict coupling monotonicity forces $m_1 = m_2$ on $[0, T] \times \mathbb{R}^d$. With $F(t, x, m_1) = F(t, x, m_2)$ now identical on $[0, T) \times \mathbb{R}^d$, apply [[Periodic-Second-Order-HJB-Unique]] to conclude $u_1 = u_2$ on $[0, T] \times \mathbb{R}^d$.

## Fidelity

Source: Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.5, Theorem 1.3, printed p. 13 (PDF offset 0), for the quadratic Hamiltonian $H_0(p) = \frac{1}{2}|p|^2$. The source already allows $\nu \ge 0$ (printed p. 9, with the case $\nu = 0$ called first order on p. 10), so $\nu \ge 0$ is not a generalization here. The generalization is from the quadratic Hamiltonian to a general time- and space-dependent $H_0(t, x, p)$ with a supporting-hyperplane convexity inequality and a supplied $D_p H_0$.

**Restricted case.** This note proves less than the source in three ways. First, the source works with classical solutions, described as $C^\infty$ or at least sufficiently regular (preface, p. 3), and its first-order solutions need not be $C^2$; here all four of $u_1, u_2, m_1, m_2$ must be $C^2$ on all of $\mathbb{R} \times \mathbb{R}^d$ (a global ambient regularity, stronger than being classical on the cylinder $[0, T] \times \mathbb{T}^d$), and the densities need this even when $\nu = 0$. Second, the source also treats nonlocal couplings, which are not covered here: $F(t, x, r)$ sees only the value $m(t, x)$. Third, the coupling's strict monotonicity is assumed for the given pair $(m_1, m_2)$ rather than for all pairs of admissible densities. The $C^2$ regime is what the pairing and comparison arguments of the proof use. This note does not count as the source's result.

Notice that the HJB equations are assumed on $[0, T)$ (including $t = 0$, matching Proposition 3.1 on p. 19 used for value uniqueness) while the Fokker–Planck equations are assumed on $(0, T)$. The strict coupling monotonicity hypothesis is stated specifically for the given pair $(m_1, m_2)$ (and can be discharged from local strict monotonicity via [[Spacetime-Coupling-Pos-Of-StrictMono]]). Vacuity check: `ContDiff ℝ 2` on $u_1, u_2, m_1, m_2$ and `ContDiff ℝ 1` on $D_p H_0$ ensure all time and spatial derivatives are genuine, and joint continuity of $H_0, D_p H_0, F$ ensures all integrals on $(0, T) \times (0, 1]^d$ are genuine Bochner integrals; the hypotheses are satisfied by constant equilibria such as $u_1 = u_2 = 0$, $m_1 = m_2 = 1$, $H_0(t, x, p) = \frac{1}{2}|p|^2$, $D_p H_0(t, x, p) = p$, $F(t, x, r) = r - 1$, $T = 1$, $\nu \ge 0$. Its challenge is `Challenges.MFG.Uniqueness.TimeDependent`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.TimeDependent`

**Lean:** `MFG.Uniqueness.periodic_mfg_unique_classical`, in `MFG.Uniqueness.TimeDependent`

```lean
MFG.Uniqueness.periodic_mfg_unique_classical {d : ℕ} {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
  (H₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (DpH₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u₁ u₂ m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (hu₁_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u₁ t))
  (hu₂_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u₂ t))
  (hm₁_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (m₁ t))
  (hm₂_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (m₂ t))
  (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁)) (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
  (hm₁_reg : ContDiff ℝ 2 (Function.uncurry m₁)) (hm₂_reg : ContDiff ℝ 2 (Function.uncurry m₂))
  (hm₁_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m₁ t x)
  (hm₂_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m₂ t x)
  (hm₀_eq : ∀ (x : EuclideanSpace ℝ (Fin d)), m₁ 0 x = m₂ 0 x)
  (huT_eq : ∀ (x : EuclideanSpace ℝ (Fin d)), u₁ T x = u₂ T x)
  (hH₀_cont : Continuous fun q => H₀ q.1 q.2.1 q.2.2)
  (hDpH₀_c1 : ContDiff ℝ 1 fun q => DpH₀ q.1 q.2.1 q.2.2)
  (hDpH₀_per :
    ∀ t ∈ Set.Ioo 0 T,
      ∀ (p : EuclideanSpace ℝ (Fin d)), AnalysisBase.Domains.IsPeriodic fun x => DpH₀ t x p)
  (hF_cont : Continuous fun q => F q.1 q.2.1 q.2.2)
  (hH₀_conv :
    ∀ t ∈ Set.Ioo 0 T,
      ∀ (x p q : EuclideanSpace ℝ (Fin d)),
        0 ≤ H₀ t x q - H₀ t x p - ∑ i, (DpH₀ t x p).ofLp i * (q.ofLp i - p.ofLp i))
  (hF_strict :
    (∃ t ∈ Set.Icc 0 T, ∃ x, m₁ t x ≠ m₂ t x) →
      0 <
        ∫ (t : ℝ) in Set.Ioo 0 T,
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
            (F t x (m₁ t x) - F t x (m₂ t x)) * (m₁ t x - m₂ t x))
  (hHJB₁ :
    ∀ t ∈ Set.Ico 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => u₁ s x) t - ν * MFG.Uniqueness.spatialLaplacian (u₁ t) x +
            H₀ t x (MFG.Uniqueness.spatialGrad (u₁ t) x) =
          F t x (m₁ t x))
  (hHJB₂ :
    ∀ t ∈ Set.Ico 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => u₂ s x) t - ν * MFG.Uniqueness.spatialLaplacian (u₂ t) x +
            H₀ t x (MFG.Uniqueness.spatialGrad (u₂ t) x) =
          F t x (m₂ t x))
  (hFP₁ :
    ∀ t ∈ Set.Ioo 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        deriv (fun s => m₁ s x) t - ν * MFG.Uniqueness.spatialLaplacian (m₁ t) x -
            ∑ i,
              AnalysisBase.Domains.partialDeriv i
                (fun y => m₁ t y * (DpH₀ t y (MFG.Uniqueness.spatialGrad (u₁ t) y)).ofLp i) x =
          0)
  (hFP₂ :
    ∀ t ∈ Set.Ioo 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        deriv (fun s => m₂ s x) t - ν * MFG.Uniqueness.spatialLaplacian (m₂ t) x -
            ∑ i,
              AnalysisBase.Domains.partialDeriv i
                (fun y => m₂ t y * (DpH₀ t y (MFG.Uniqueness.spatialGrad (u₂ t) y)).ofLp i) x =
          0) :
  (∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)), u₁ t x = u₂ t x) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)), m₁ t x = m₂ t x
```

**Proof record:** [[Periodic-MFG-Unique-Classical.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->

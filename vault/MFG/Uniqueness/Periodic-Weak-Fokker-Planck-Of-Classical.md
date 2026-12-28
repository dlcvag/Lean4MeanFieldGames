---
type: "theorem"
title: "Classical periodic Fokker–Planck implies weak spacetime formulation"
summary: "A C2 spatially periodic classical solution of the time-dependent Fokker–Planck equation satisfies the weak spacetime identity against C2 periodic test functions."
tags: ["mfg", "uniqueness", "fokker-planck", "time-dependent", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.periodic_weakFP_of_classical"]
challenge: "Challenges.MFG.Uniqueness.TimeDependent"
sources: ["GPV", "gomesExistenceStructureFirstOrder2026"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $T, \nu \in \mathbb{R}$ with $T \ge 0$, let $D_p H_0 : \mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$, and let $u, m : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$. Assume that:
- for every $t \in [0, T]$, the spatial slices $u(t, \cdot)$ and $m(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]];
- $u, m \in C^2(\mathbb{R} \times \mathbb{R}^d)$ and $D_p H_0 \in C^1(\mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d)$;
- for every $t \in (0, T)$ and $p \in \mathbb{R}^d$, the map $x \mapsto D_p H_0(t, x, p)$ is [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]];
- for every $t \in (0, T)$ and $x \in \mathbb{R}^d$,
$$
\partial_t m(t, x) - \nu \Delta m(t, x) - \sum_{i=1}^d \partial_i \bigl(y \mapsto m(t, y) (D_p H_0(t, y, D u(t, y)))_i\bigr)(x) = 0,
$$
where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]], $D$ is the [[Euclidean-Spatial-Gradient|spatial gradient]], and $\partial_i$ is the $i$-th [[Smooth-Periodic-Function|coordinate partial derivative]].

Then for every $\varphi \in C^2(\mathbb{R} \times \mathbb{R}^d)$ whose spatial slices $\varphi(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] for all $t \in [0, T]$, integrating over the [[Torus-Measure|unit cell]] $(0, 1]^d$,
$$
\begin{aligned}
&\int_{(0,1]^d} m(T, x)\,\varphi(T, x)\, dx - \int_{(0,1]^d} m(0, x)\,\varphi(0, x)\, dx \\
&\quad = \int_0^T \int_{(0,1]^d} m(t, x)\Bigl(\partial_t \varphi(t, x) + \nu \Delta \varphi(t, x) - \sum_{i=1}^d (D_p H_0(t, x, D u(t, x)))_i\,\partial_i \varphi(t, x)\Bigr)\, dx\, dt.
\end{aligned}
$$

## Why it matters

It converts pointwise classical solutions of the time-dependent periodic Fokker–Planck equation into the weak spacetime formulation required by [[Periodic-Second-Order-Lasry-Lions-Pairing]] and [[Periodic-MFG-Unique-Classical]].

## Proof idea

Apply the fundamental theorem of calculus in time to $t \mapsto m(t, x)\varphi(t, x)$ on $[0, T]$, exchange the time and space integrals by Fubini's theorem, substitute $\partial_t m$ from the classical Fokker–Planck equation, and integrate by parts in space on each time slice $t \in (0, T)$ using [[Periodic-Cell-Laplacian-IBP-C2]] and periodic $C^1$ cell integration by parts.

## Fidelity

Project lemma: no source prints this statement. It is the elementary integration-by-parts identity for a classical periodic solution of the Fokker–Planck equation with an arbitrary drift $D_pH_0(t,x,Du)$ and real viscosity $\nu$, and it assumes no sign of $m$. Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.5, Theorem 1.3, printed p. 13, is uniqueness of classical MFG solutions under Lasry–Lions monotonicity, and Gomes–Üçer (2026), Lemma 2.2, shows that a solution of the MFG system solves the variational inequality under a monotonicity assumption on the Hamiltonian; neither states this identity, and both are cited as context only. The computation is the same one these arguments use.

Vacuity check: `ContDiff ℝ 2` on $u, m, \varphi$ and `ContDiff ℝ 1` on $D_p H_0$ ensure that all time derivatives, spatial gradients, spatial Laplacians, and flux divergences are genuine and continuous, so all boundary and spacetime integrals on $(0, T) \times (0, 1]^d$ are genuine Bochner integrals; the hypotheses are satisfiable (e.g. $u = 0$, $m = 1$, $D_p H_0 = 0$, $T = 1$, $\nu = 0$). Its challenge is `Challenges.MFG.Uniqueness.TimeDependent`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.TimeDependent`

**Lean:** `MFG.Uniqueness.periodic_weakFP_of_classical`, in `MFG.Uniqueness.TimeDependent`

```lean
MFG.Uniqueness.periodic_weakFP_of_classical {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (ν : ℝ)
  (DpH₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u t))
  (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (m t))
  (hu_reg : ContDiff ℝ 2 (Function.uncurry u)) (hm_reg : ContDiff ℝ 2 (Function.uncurry m))
  (hDpH₀_c1 : ContDiff ℝ 1 fun q => DpH₀ q.1 q.2.1 q.2.2)
  (hDpH₀_per :
    ∀ t ∈ Set.Ioo 0 T,
      ∀ (p : EuclideanSpace ℝ (Fin d)), AnalysisBase.Domains.IsPeriodic fun x => DpH₀ t x p)
  (hFP_classical :
    ∀ t ∈ Set.Ioo 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        deriv (fun s => m s x) t - ν * MFG.Uniqueness.spatialLaplacian (m t) x -
            ∑ i,
              AnalysisBase.Domains.partialDeriv i
                (fun y => m t y * (DpH₀ t y (MFG.Uniqueness.spatialGrad (u t) y)).ofLp i) x =
          0)
  (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (hφ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (φ t))
  (hφ_reg : ContDiff ℝ 2 (Function.uncurry φ)) :
  (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m T x * φ T x) -
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m 0 x * φ 0 x =
    ∫ (t : ℝ) in Set.Ioo 0 T,
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        m t x *
          (deriv (fun s => φ s x) t + ν * MFG.Uniqueness.spatialLaplacian (φ t) x -
            ∑ i,
              (DpH₀ t x (MFG.Uniqueness.spatialGrad (u t) x)).ofLp i *
                AnalysisBase.Domains.partialDeriv i (φ t) x)
```

**Proof record:** [[Periodic-Weak-Fokker-Planck-Of-Classical.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->

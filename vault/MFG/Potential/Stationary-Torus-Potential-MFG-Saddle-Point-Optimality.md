---
type: "theorem"
title: "Stationary torus potential-MFG saddle-point optimality"
summary: "On the flat torus for any viscosity nu, a smooth potential, ergodic constant, and unit-mass density satisfying stationary Hamilton-Jacobi complementarity and weak Fokker-Planck achieve zero duality gap and minimize both stationary functionals."
tags: ["mfg", "potential-mfg", "stationary", "duality", "optimality", "project-lemma"]
aliases: []
lean: ["MFG.Potential.torus_stationary_potential_mfg_saddle_point"]
challenge: "Challenges.MFG.Potential.ClassicalOptimality"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $\nu \in \mathbb{R}$, and equip $\mathbb{T}^d$ with the [[Torus-Measure|normalized torus measure]] $\mu_d$. Let $f, F : \mathbb{T}^d \times \mathbb{R} \to \mathbb{R}$, $H : \mathbb{T}^d \times \mathbb{R}^d \to \mathbb{R}$, and $dH : \mathbb{T}^d \times \mathbb{R}^d \to \mathbb{R}^d$ satisfy: for every $x \in \mathbb{T}^d$, $f(x, \cdot)$ is strictly increasing on $[0, \infty)$, $F(x, \cdot)$ has right derivative $f(x, s)$ within $[0, \infty)$ at every $s \ge 0$, $H(x, \cdot)$ is convex on $\mathbb{R}^d$, and $H(x, \cdot)$ is Fréchet differentiable at every $p \in \mathbb{R}^d$ with gradient $dH(x, p)$. For each $x \in \mathbb{T}^d$, let $\tilde{F}_x^*$ denote the [[Fenchel-Conjugate|Fenchel conjugate]] of the [[Half-Line-Extension|half-line extension]] of $F(x, \cdot)$ (set to $+\infty$ on $(-\infty, 0)$), and let $\Phi_x$ denote the density-flux [[Potential-Perspective-Functional|perspective functional]] of the [[Fenchel-Conjugate|Fenchel conjugate]] [[Hamiltonian-Lagrangian|Lagrangian]] of $H(x, \cdot)$.

Let $u$ be a [[Smooth-Periodic-Function|smooth periodic function]] on $\mathbb{T}^d$ with [[Smooth-Torus-Test-Gradient-And-Laplacian|gradient]] $\nabla u$ and [[Smooth-Torus-Test-Gradient-And-Laplacian|Laplacian]] $\Delta u$, let $\lambda \in \mathbb{R}$, let $m : \mathbb{T}^d \to \mathbb{R}$, and set $w(x) = -m(x) \, dH(x, \nabla u(x))$. Assume:

1. $m \ge 0$ $\mu_d$-a.e. and $\int m(x) \, d\mu_d(x) = 1$.
2. Stationary Hamilton–Jacobi vacuum complementarity: for $\mu_d$-a.e. $x$, $-\nu \Delta u(x) + H(x, \nabla u(x)) + \lambda \le f(x, m(x))$, and if $m(x) > 0$ then $-\nu \Delta u(x) + H(x, \nabla u(x)) + \lambda = f(x, m(x))$.
3. $\tilde{F}_x^*(-\nu \Delta u(x) + H(x, \nabla u(x)) + \lambda) < +\infty$ for $\mu_d$-a.e. $x$.
4. Weak stationary Fokker–Planck equation: for every [[Smooth-Periodic-Function|smooth periodic function]] $v$ on $\mathbb{T}^d$,
$$
\int \bigl(\nu m(x) \Delta v(x) + \langle w(x), \nabla v(x) \rangle\bigr) \, d\mu_d(x) = 0.
$$
5. The functions $m$, $w$, $x \mapsto F(x, m(x))$, $x \mapsto \Phi_x(m(x), w(x))_{\mathbb{R}}$, and $x \mapsto \tilde{F}_x^*(-\nu \Delta u(x) + H(x, \nabla u(x)) + \lambda)_{\mathbb{R}}$ are $\mu_d$-integrable.

Write the stationary primal and dual functionals as
$$
J_{\mathrm{primal}}(v, \mu) = \int \tilde{F}_x^*\bigl(-\nu \Delta v(x) + H(x, \nabla v(x)) + \mu\bigr)_{\mathbb{R}} \, d\mu_d(x) - \mu,
$$
$$
J_{\mathrm{dual}}(m', w') = \int \bigl(\Phi_x(m'(x), w'(x))_{\mathbb{R}} + F(x, m'(x))\bigr) \, d\mu_d(x).
$$
Then:

1. Zero duality gap: $J_{\mathrm{primal}}(u, \lambda) + J_{\mathrm{dual}}(m, w) = 0$.
2. Primal optimality: $J_{\mathrm{primal}}(u, \lambda) \le J_{\mathrm{primal}}(v, \mu)$ for every [[Smooth-Periodic-Function|smooth periodic function]] $v$ and $\mu \in \mathbb{R}$ such that $\tilde{F}_x^*(-\nu \Delta v(x) + H(x, \nabla v(x)) + \mu)$ is finite $\mu_d$-a.e. and its real value is $\mu_d$-integrable.
3. Dual optimality: $J_{\mathrm{dual}}(m, w) \le J_{\mathrm{dual}}(m', w')$ for every $(m', w')$ with $m' \ge 0$ $\mu_d$-a.e., $\int m' \, d\mu_d = 1$, $\Phi_x(m'(x), w'(x)) < +\infty$ $\mu_d$-a.e., satisfying the weak Fokker–Planck identity $\int (\nu m' \Delta u + \langle w', \nabla u \rangle) \, d\mu_d = 0$ against $u$, and such that $m'$, $w'$, $x \mapsto F(x, m'(x))$, and $x \mapsto \Phi_x(m'(x), w'(x))_{\mathbb{R}}$ are $\mu_d$-integrable.

## Why it matters

This establishes the variational saddle-point characterization for stationary (ergodic) potential mean-field games on $\mathbb{T}^d$, unifying both first-order ($\nu = 0$) and second-order viscous ($\nu > 0$) systems in one theorem and accommodating vacuum regions where $m = 0$.

## Proof idea

For any $(v, \mu)$ and unit-mass $(m', w')$ satisfying the weak Fokker–Planck identity against $v$, summing [[Coupling-Fenchel-Defect-and-Vacuum-Complementarity]] and [[Pointwise-Hamiltonian-Flux-Fenchel-Defect-Nonnegativity]] pointwise cancels $m' H(x, \nabla v)$, and integrating over $\mathbb{T}^d$ cancels the viscous and flux terms via Fokker–Planck and replaces $\int \mu m'$ with $\mu$, yielding weak duality $-J_{\mathrm{dual}}(m', w') \le J_{\mathrm{primal}}(v, \mu)$. At $(u, \lambda, m, w)$, [[Coupling-Fenchel-Defect-and-Vacuum-Complementarity]] and [[Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization]] make both pointwise defects vanish $\mu_d$-a.e., giving zero duality gap $J_{\mathrm{primal}}(u, \lambda) + J_{\mathrm{dual}}(m, w) = 0$. Primal and dual optimality follow immediately from weak duality.

## Fidelity

Project lemma: no source prints this statement. Gomes, Pimentel, and Voskanyan (`GPV`, Springer 2016), Chapter 1, equation (1.3), pp. 9–13, is cited as context only for the stationary system on the unit torus; it does not print this primal–dual saddle-point theorem, and the section numbers given in earlier versions of this note do not exist in that book. The result is a sufficient-condition optimality argument of the project: it needs the local primitive $F$ with $F_s = f$, strictly increasing $f$ and a convex differentiable Hamiltonian, which GPV does not assume (GPV allows nonlocal couplings, and zero coupling violates the strict increase of $f$), and it proves neither existence of a solution nor a converse.

Differences from GPV's setting: formulated for an arbitrary viscosity parameter $\nu \in \mathbb{R}$ (covering first-order $\nu = 0$ and viscous $\nu > 0$ simultaneously, with no sign restriction needed because $\nu m \Delta v$ cancels identically upon integration); allows vacuum regions via complementarity ($-\nu \Delta u + H(x, \nabla u) + \lambda \le f(x, m)$ with equality where $m > 0$) rather than assuming $m > 0$ everywhere; tests the weak Fokker–Planck equation against `SmoothPeriodic d`; and in dual optimality requires competitors $(m', w')$ to satisfy the weak Fokker–Planck identity only against the fixed $u$.

Vacuity check: all integrals for $(u, \lambda, m, w)$ and for competitors $(v, \mu)$ and $(m', w')$ carry explicit Bochner integrability hypotheses, and `SmoothPeriodic d` gives $L^\infty$ bounds on $\nabla v$ and $\Delta v$, ensuring every integral is genuine. Explicit a.e. finiteness hypotheses (`hconj_u_fin` and competitor analogues) and automatic finiteness of $\Phi_x(m, w)$ at $w = -m \, dH(\cdot, \nabla u)$ ensure `.toReal` is never evaluated at $\top$ or $\bot$. All hypotheses are satisfied by e.g. $d = 1$, $\nu = 1$ (or $\nu = 0$), $f(x, s) = s$, $F(x, s) = s^2 / 2$, $H(x, p) = \lVert p \rVert^2 / 2$, $dH(x, p) = p$, $u \equiv 0$, $\lambda = 1$, $m \equiv 1$.

Blocking note: this declaration is not in a challenge file because its signature references `MFG.Potential.halfLineExtend`, `MFG.Potential.perspective`, `MFG.Potential.hamiltonianLagrangian` (in `lean/MFG/Potential/Defect.lean`), and `MFG.Potential.smoothTorusGrad`, `MFG.Potential.smoothTorusLaplacian` (in `lean/MFG/Potential/ClassicalOptimality.lean`), all outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.ClassicalOptimality`

**Lean:** `MFG.Potential.torus_stationary_potential_mfg_saddle_point`, in `MFG.Potential.ClassicalOptimality`

```lean
MFG.Potential.torus_stationary_potential_mfg_saddle_point {d : ℕ} (ν : ℝ)
  {f F : UnitAddTorus (Fin d) → ℝ → ℝ} {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {dH : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {m : UnitAddTorus (Fin d) → ℝ} (u : AnalysisBase.Domains.SmoothPeriodic d) (lam : ℝ)
  (hf_mono : ∀ (x : UnitAddTorus (Fin d)), StrictMonoOn (f x) (Set.Ici 0))
  (hF_deriv :
    ∀ (x : UnitAddTorus (Fin d)) (s : ℝ), 0 ≤ s → HasDerivWithinAt (F x) (f x s) (Set.Ici 0) s)
  (hH_conv : ∀ (x : UnitAddTorus (Fin d)), ConvexOn ℝ Set.univ (H x))
  (hH_diff :
    ∀ (x : UnitAddTorus (Fin d)) (p : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (H x) ((innerSL ℝ) (dH x p)) p)
  (hm_nonneg : ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d, 0 ≤ m x)
  (hm_mass : ∫ (x : UnitAddTorus (Fin d)), m x ∂AnalysisBase.Domains.torusMeasure d = 1)
  (hHJ_comp :
    ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
      -ν * MFG.Potential.smoothTorusLaplacian u x + H x (MFG.Potential.smoothTorusGrad u x) + lam ≤
          f x (m x) ∧
        (0 < m x →
          -ν * MFG.Potential.smoothTorusLaplacian u x + H x (MFG.Potential.smoothTorusGrad u x) +
              lam =
            f x (m x)))
  (hconj_u_fin :
    ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
      AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F x))
          ((-ν * MFG.Potential.smoothTorusLaplacian u x + H x (MFG.Potential.smoothTorusGrad u x) +
              lam) •
            ContinuousLinearMap.id ℝ ℝ) <
        ⊤)
  (hfp :
    ∀ (v : AnalysisBase.Domains.SmoothPeriodic d),
      ∫ (x : UnitAddTorus (Fin d)),
          ν * m x * MFG.Potential.smoothTorusLaplacian v x +
            inner ℝ (-m x • dH x (MFG.Potential.smoothTorusGrad u x))
              (MFG.Potential.smoothTorusGrad v x) ∂AnalysisBase.Domains.torusMeasure d =
        0)
  (hm_int : MeasureTheory.Integrable m (AnalysisBase.Domains.torusMeasure d))
  (hw_int :
    MeasureTheory.Integrable (fun x => -m x • dH x (MFG.Potential.smoothTorusGrad u x))
      (AnalysisBase.Domains.torusMeasure d))
  (hF_int : MeasureTheory.Integrable (fun x => F x (m x)) (AnalysisBase.Domains.torusMeasure d))
  (hpersp_int :
    MeasureTheory.Integrable
      (fun x =>
        (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H x)) (m x)
            (-m x • dH x (MFG.Potential.smoothTorusGrad u x))).toReal)
      (AnalysisBase.Domains.torusMeasure d))
  (hconj_u_int :
    MeasureTheory.Integrable
      (fun x =>
        (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F x))
            ((-ν * MFG.Potential.smoothTorusLaplacian u x +
                  H x (MFG.Potential.smoothTorusGrad u x) +
                lam) •
              ContinuousLinearMap.id ℝ ℝ)).toReal)
      (AnalysisBase.Domains.torusMeasure d)) :
  ∫ (x : UnitAddTorus (Fin d)),
            (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F x))
                ((-ν * MFG.Potential.smoothTorusLaplacian u x +
                      H x (MFG.Potential.smoothTorusGrad u x) +
                    lam) •
                  ContinuousLinearMap.id ℝ ℝ)).toReal ∂AnalysisBase.Domains.torusMeasure d -
          lam +
        ∫ (x : UnitAddTorus (Fin d)),
          (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H x)) (m x)
                (-m x • dH x (MFG.Potential.smoothTorusGrad u x))).toReal +
            F x (m x) ∂AnalysisBase.Domains.torusMeasure d =
      0 ∧
    (∀ (v : AnalysisBase.Domains.SmoothPeriodic d) (μ : ℝ),
        (∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
            AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F x))
                ((-ν * MFG.Potential.smoothTorusLaplacian v x +
                      H x (MFG.Potential.smoothTorusGrad v x) +
                    μ) •
                  ContinuousLinearMap.id ℝ ℝ) <
              ⊤) →
          MeasureTheory.Integrable
              (fun x =>
                (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F x))
                    ((-ν * MFG.Potential.smoothTorusLaplacian v x +
                          H x (MFG.Potential.smoothTorusGrad v x) +
                        μ) •
                      ContinuousLinearMap.id ℝ ℝ)).toReal)
              (AnalysisBase.Domains.torusMeasure d) →
            ∫ (x : UnitAddTorus (Fin d)),
                  (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F x))
                      ((-ν * MFG.Potential.smoothTorusLaplacian u x +
                            H x (MFG.Potential.smoothTorusGrad u x) +
                          lam) •
                        ContinuousLinearMap.id ℝ ℝ)).toReal ∂AnalysisBase.Domains.torusMeasure d -
                lam ≤
              ∫ (x : UnitAddTorus (Fin d)),
                  (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F x))
                      ((-ν * MFG.Potential.smoothTorusLaplacian v x +
                            H x (MFG.Potential.smoothTorusGrad v x) +
                          μ) •
                        ContinuousLinearMap.id ℝ ℝ)).toReal ∂AnalysisBase.Domains.torusMeasure d -
                μ) ∧
      ∀ (m' : UnitAddTorus (Fin d) → ℝ) (w' : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)),
        (∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d, 0 ≤ m' x) →
          ∫ (x : UnitAddTorus (Fin d)), m' x ∂AnalysisBase.Domains.torusMeasure d = 1 →
            (∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
                MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H x)) (m' x)
                    (w' x) <
                  ⊤) →
              ∫ (x : UnitAddTorus (Fin d)),
                    ν * m' x * MFG.Potential.smoothTorusLaplacian u x +
                      inner ℝ (w' x)
                        (MFG.Potential.smoothTorusGrad u x) ∂AnalysisBase.Domains.torusMeasure d =
                  0 →
                MeasureTheory.Integrable m' (AnalysisBase.Domains.torusMeasure d) →
                  MeasureTheory.Integrable w' (AnalysisBase.Domains.torusMeasure d) →
                    MeasureTheory.Integrable (fun x => F x (m' x))
                        (AnalysisBase.Domains.torusMeasure d) →
                      MeasureTheory.Integrable
                          (fun x =>
                            (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H x))
                                (m' x) (w' x)).toReal)
                          (AnalysisBase.Domains.torusMeasure d) →
                        ∫ (x : UnitAddTorus (Fin d)),
                            (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H x))
                                  (m x) (-m x • dH x (MFG.Potential.smoothTorusGrad u x))).toReal +
                              F x (m x) ∂AnalysisBase.Domains.torusMeasure d ≤
                          ∫ (x : UnitAddTorus (Fin d)),
                            (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H x))
                                  (m' x) (w' x)).toReal +
                              F x (m' x) ∂AnalysisBase.Domains.torusMeasure d
```

**Proof record:** [[Stationary-Torus-Potential-MFG-Saddle-Point-Optimality.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Half-Line-Extension]]
- [[Hamiltonian-Lagrangian]]
- [[Potential-Perspective-Functional]]
- [[Smooth-Periodic-Function]]
- [[Smooth-Torus-Test-Gradient-And-Laplacian]]
- [[Torus-Measure]]
<!-- generated:end -->

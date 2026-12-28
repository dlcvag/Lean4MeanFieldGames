---
type: "theorem"
title: "Classical potential-MFG solution minimizes primal and dual functionals"
summary: "A C1 periodic potential and nonnegative density satisfying Hamilton-Jacobi and terminal vacuum complementarity and the weak continuity equation achieve zero duality gap and minimize both primal and dual functionals."
tags: ["mfg", "potential-mfg", "duality", "optimality"]
aliases: []
lean: ["MFG.Potential.cylinder_classical_solution_minimizes_primal_and_dual"]
challenge: "Challenges.MFG.Potential.ClassicalOptimality"
sources: ["gomesTimeDependentFirstOrder2024", "GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $T \in \mathbb{R}$, with [[Cylinder-Measure|cylinder measure]] $\mu_{d,T}$ on $\mathbb{R} \times \mathbb{T}^d$ and [[Torus-Measure|normalized torus measure]] $\mu_d$ on $\mathbb{T}^d$. Let $f, F : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R} \to \mathbb{R}$, $H : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R}^d \to \mathbb{R}$, and $dH : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R}^d \to \mathbb{R}^d$ satisfy: for every $z$, $f(z, \cdot)$ is strictly increasing on $[0, \infty)$, $F(z, \cdot)$ has right derivative $f(z, s)$ within $[0, \infty)$ at every $s \ge 0$, $H(z, \cdot)$ is convex on $\mathbb{R}^d$, and $H(z, \cdot)$ is Fréchet differentiable at every $p \in \mathbb{R}^d$ with gradient $dH(z, p)$. Let $\tilde{F}_z^*$ be the [[Fenchel-Conjugate|Fenchel conjugate]] of the [[Half-Line-Extension|half-line extension]] of $F(z, \cdot)$, and let $\Phi_z$ be the density-flux [[Potential-Perspective-Functional|perspective functional]] of the [[Fenchel-Conjugate|Fenchel conjugate]] [[Hamiltonian-Lagrangian|Lagrangian]] of $H(z, \cdot)$.

Let $u$ be a [[Cylinder-Test-Function|periodic $C^1$ cylinder test]], let $m_0, m_T, u_T : \mathbb{T}^d \to \mathbb{R}$, let $m : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$, and set $w(z) = -m(z) \, dH(z, \nabla_x u(z))$. Assume:

1. $m \ge 0$ $\mu_{d,T}$-a.e. and $m_T \ge 0$ $\mu_d$-a.e.
2. Terminal complementarity: for $\mu_d$-a.e. $x$, $u(T, x) \le u_T(x)$ and if $m_T(x) > 0$ then $u(T, x) = u_T(x)$.
3. Hamilton–Jacobi vacuum complementarity: for $\mu_{d,T}$-a.e. $z$, $-\partial_t u(z) + H(z, \nabla_x u(z)) \le f(z, m(z))$ and if $m(z) > 0$ then $-\partial_t u(z) + H(z, \nabla_x u(z)) = f(z, m(z))$.
4. $\tilde{F}_z^*(-\partial_t u(z) + H(z, \nabla_x u(z))) < +\infty$ for $\mu_{d,T}$-a.e. $z$.
5. For every [[Cylinder-Test-Function|periodic $C^1$ cylinder test]] $v$,
$$
\int \bigl(m(z) \partial_t v(z) + \langle w(z), \nabla_x v(z) \rangle\bigr) \, d\mu_{d,T}(z) = \int m_T(x) v(T, x) \, d\mu_d(x) - \int m_0(x) v(0, x) \, d\mu_d(x).
$$
6. The functions $m$, $w$, $z \mapsto F(z, m(z))$, $z \mapsto \Phi_z(m(z), w(z))_{\mathbb{R}}$, and $z \mapsto \tilde{F}_z^*(-\partial_t u(z) + H(z, \nabla_x u(z)))_{\mathbb{R}}$ are $\mu_{d,T}$-integrable, and $m_0$, $m_T$, and $u_T m_T$ are $\mu_d$-integrable.

Write the primal and dual functionals as
$$
J_{\mathrm{primal}}(v) = \int \tilde{F}_z^*\bigl(-\partial_t v(z) + H(z, \nabla_x v(z))\bigr)_{\mathbb{R}} \, d\mu_{d,T}(z) - \int m_0(x) v(0, x) \, d\mu_d(x),
$$
$$
J_{\mathrm{dual}}(m', w', m_T') = \int \bigl(\Phi_z(m'(z), w'(z))_{\mathbb{R}} + F(z, m'(z))\bigr) \, d\mu_{d,T}(z) + \int u_T(x) m_T'(x) \, d\mu_d(x).
$$
Then:

1. Zero duality gap: $J_{\mathrm{primal}}(u) + J_{\mathrm{dual}}(m, w, m_T) = 0$.
2. Primal optimality: $J_{\mathrm{primal}}(u) \le J_{\mathrm{primal}}(v)$ for every [[Cylinder-Test-Function|periodic $C^1$ cylinder test]] $v$ with $v(T, \cdot) \le u_T$ $\mu_d$-a.e. such that $\tilde{F}_z^*(-\partial_t v(z) + H(z, \nabla_x v(z)))$ is finite $\mu_{d,T}$-a.e. and its real value is $\mu_{d,T}$-integrable.
3. Dual optimality: $J_{\mathrm{dual}}(m, w, m_T) \le J_{\mathrm{dual}}(m', w', m_T')$ for every $(m', w', m_T')$ with $m' \ge 0$ $\mu_{d,T}$-a.e., $m_T' \ge 0$ $\mu_d$-a.e., $\Phi_z(m'(z), w'(z)) < +\infty$ $\mu_{d,T}$-a.e., satisfying the weak continuity identity against $u$, and such that $m'$, $w'$, $z \mapsto F(z, m'(z))$, $z \mapsto \Phi_z(m'(z), w'(z))_{\mathbb{R}}$ are $\mu_{d,T}$-integrable and $m_T'$, $u_T m_T'$ are $\mu_d$-integrable.

Here $\nabla_x$ of a periodic $C^1$ cylinder test is its [[Cylinder-Test-Spatial-Gradient|spatial gradient]].

## Why it matters

This is the converse verification theorem for time-dependent potential mean-field games: any classical solution (even with vacuum regions where $m = 0$ or $m_T = 0$) is simultaneously a global minimizer of the primal potential problem and the dual transport problem, with zero primal–dual gap.

## Proof idea

By [[Coupling-Fenchel-Defect-and-Vacuum-Complementarity]] and [[Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization]], both pointwise Fenchel defects vanish $\mu_{d,T}$-a.e. at $(u, m, w)$, and $\Phi_z(m, w) < +\infty$ $\mu_{d,T}$-a.e. Integrating the sum of the two zero defects, substituting the continuity equation for $v = u$, and using terminal complementarity $\int m_T u(T, \cdot) = \int u_T m_T$ gives $J_{\mathrm{primal}}(u) + J_{\mathrm{dual}}(m, w, m_T) = 0$. Primal and dual optimality then follow immediately from [[Classical-Cylinder-Potential-MFG-Weak-Duality]] applied to $(v, (m, w, m_T))$ and $(u, (m', w', m_T'))$, respectively.

## Fidelity

Sources: Gomes and Ricciardi (`gomesTimeDependentFirstOrder2024`, ESAIM: COCV **32** (2026), Paper No. 20), §3.1, Propositions 3.1 and 3.2, pp. 9–10, and §6, proof of Theorem 2.6, pp. 26–28; Gomes, Pimentel, and Voskanyan (`GPV`, Springer 2016), §1.2.4, pp. 10–11.

Differences from the sources: stated on the periodic cylinder $(0, T) \times \mathbb{T}^d$ with `C1PeriodicTest d`, allowing relaxed terminal complementarity $u(T, \cdot) \le u_T$ (equality on $\{m_T > 0\}$) in addition to classical terminal equality $u(T, \cdot) = u_T$. In dual optimality, competitors $(m', w', m_T')$ only need to satisfy the weak continuity identity against the fixed $u$ (a slightly larger competitor class). As in weak duality, $T \in \mathbb{R}$ is unrestricted.

Vacuity check: all integrals for $(u, m, w, m_T)$ and for competitors $v$ and $(m', w', m_T')$ carry explicit Bochner integrability hypotheses, and all extended-real conjugates and perspectives carry finiteness hypotheses (with $\Phi_z(m, w) < +\infty$ a.e. proved automatically from $w = -m \, dH(\cdot, \nabla_x u)$). Differentiability of $H$ and $F$ is supplied by explicit `HasFDerivAt` and `HasDerivWithinAt`. All hypotheses are satisfied by e.g. $d = 1$, $T = 1$, $f(z, s) = s$, $F(z, s) = s^2 / 2$, $H(z, p) = \lVert p \rVert^2 / 2$, $dH(z, p) = p$, $u(t, x) = 1 - t$, $u_T \equiv 0$, $m \equiv 1$, $m_0 \equiv 1$, $m_T \equiv 1$.

Blocking note: this declaration is not in a challenge file because its signature references `MFG.Potential.halfLineExtend`, `MFG.Potential.perspective`, `MFG.Potential.hamiltonianLagrangian` (in `lean/MFG/Potential/Defect.lean`), and `MFG.Potential.c1SpaceGrad` (in `lean/MFG/Potential/ClassicalOptimality.lean`), all outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.ClassicalOptimality`

**Lean:** `MFG.Potential.cylinder_classical_solution_minimizes_primal_and_dual`, in `MFG.Potential.ClassicalOptimality`

```lean
MFG.Potential.cylinder_classical_solution_minimizes_primal_and_dual {d : ℕ} {T : ℝ}
  {f F : ℝ × UnitAddTorus (Fin d) → ℝ → ℝ}
  {H : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {dH : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {m0 mT uT : UnitAddTorus (Fin d) → ℝ} {m : ℝ × UnitAddTorus (Fin d) → ℝ}
  (u : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d)
  (hf_mono : ∀ (z : ℝ × UnitAddTorus (Fin d)), StrictMonoOn (f z) (Set.Ici 0))
  (hF_deriv :
    ∀ (z : ℝ × UnitAddTorus (Fin d)) (s : ℝ), 0 ≤ s → HasDerivWithinAt (F z) (f z s) (Set.Ici 0) s)
  (hH_conv : ∀ (z : ℝ × UnitAddTorus (Fin d)), ConvexOn ℝ Set.univ (H z))
  (hH_diff :
    ∀ (z : ℝ × UnitAddTorus (Fin d)) (p : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (H z) ((innerSL ℝ) (dH z p)) p)
  (hm_nonneg :
    ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T, 0 ≤ m z)
  (hmT_nonneg : ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d, 0 ≤ mT x)
  (huT_comp :
    ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
      u.toCylinder (T, x) ≤ uT x ∧ (0 < mT x → u.toCylinder (T, x) = uT x))
  (hHJ_comp :
    ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
      -u.timeDeriv z + H z (MFG.Potential.c1SpaceGrad u z) ≤ f z (m z) ∧
        (0 < m z → -u.timeDeriv z + H z (MFG.Potential.c1SpaceGrad u z) = f z (m z)))
  (hconj_u_fin :
    ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
      AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
          ((-u.timeDeriv z + H z (MFG.Potential.c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ) <
        ⊤)
  (hcont :
    ∀ (v : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d),
      ∫ (z : ℝ × UnitAddTorus (Fin d)),
          m z * v.timeDeriv z +
            inner ℝ (-m z • dH z (MFG.Potential.c1SpaceGrad u z))
              (MFG.Potential.c1SpaceGrad v z) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T =
        ∫ (x : UnitAddTorus (Fin d)),
            mT x * v.toCylinder (T, x) ∂AnalysisBase.Domains.torusMeasure d -
          ∫ (x : UnitAddTorus (Fin d)),
            m0 x * v.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d)
  (hm_int : MeasureTheory.Integrable m (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hw_int :
    MeasureTheory.Integrable (fun z => -m z • dH z (MFG.Potential.c1SpaceGrad u z))
      (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hF_int :
    MeasureTheory.Integrable (fun z => F z (m z))
      (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hpersp_int :
    MeasureTheory.Integrable
      (fun z =>
        (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H z)) (m z)
            (-m z • dH z (MFG.Potential.c1SpaceGrad u z))).toReal)
      (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hconj_u_int :
    MeasureTheory.Integrable
      (fun z =>
        (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
            ((-u.timeDeriv z + H z (MFG.Potential.c1SpaceGrad u z)) •
              ContinuousLinearMap.id ℝ ℝ)).toReal)
      (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hm0_int : MeasureTheory.Integrable m0 (AnalysisBase.Domains.torusMeasure d))
  (hmT_int : MeasureTheory.Integrable mT (AnalysisBase.Domains.torusMeasure d))
  (huTmT_int :
    MeasureTheory.Integrable (fun x => uT x * mT x) (AnalysisBase.Domains.torusMeasure d)) :
  ∫ (z : ℝ × UnitAddTorus (Fin d)),
            (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
                ((-u.timeDeriv z + H z (MFG.Potential.c1SpaceGrad u z)) •
                  ContinuousLinearMap.id ℝ
                    ℝ)).toReal ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T -
          ∫ (x : UnitAddTorus (Fin d)),
            m0 x * u.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d +
        (∫ (z : ℝ × UnitAddTorus (Fin d)),
            (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H z)) (m z)
                  (-m z • dH z (MFG.Potential.c1SpaceGrad u z))).toReal +
              F z (m z) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T +
          ∫ (x : UnitAddTorus (Fin d)), uT x * mT x ∂AnalysisBase.Domains.torusMeasure d) =
      0 ∧
    (∀ (v : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d),
        (∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
            v.toCylinder (T, x) ≤ uT x) →
          (∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
              AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
                  ((-v.timeDeriv z + H z (MFG.Potential.c1SpaceGrad v z)) •
                    ContinuousLinearMap.id ℝ ℝ) <
                ⊤) →
            MeasureTheory.Integrable
                (fun z =>
                  (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
                      ((-v.timeDeriv z + H z (MFG.Potential.c1SpaceGrad v z)) •
                        ContinuousLinearMap.id ℝ ℝ)).toReal)
                (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) →
              ∫ (z : ℝ × UnitAddTorus (Fin d)),
                    (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
                        ((-u.timeDeriv z + H z (MFG.Potential.c1SpaceGrad u z)) •
                          ContinuousLinearMap.id ℝ
                            ℝ)).toReal ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T -
                  ∫ (x : UnitAddTorus (Fin d)),
                    m0 x * u.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d ≤
                ∫ (z : ℝ × UnitAddTorus (Fin d)),
                    (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
                        ((-v.timeDeriv z + H z (MFG.Potential.c1SpaceGrad v z)) •
                          ContinuousLinearMap.id ℝ
                            ℝ)).toReal ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T -
                  ∫ (x : UnitAddTorus (Fin d)),
                    m0 x * v.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d) ∧
      ∀ (m' : ℝ × UnitAddTorus (Fin d) → ℝ)
        (w' : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (mT' : UnitAddTorus (Fin d) → ℝ),
        (∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
            0 ≤ m' z) →
          (∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d, 0 ≤ mT' x) →
            (∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
                MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H z)) (m' z)
                    (w' z) <
                  ⊤) →
              ∫ (z : ℝ × UnitAddTorus (Fin d)),
                    m' z * u.timeDeriv z +
                      inner ℝ (w' z)
                        (MFG.Potential.c1SpaceGrad u
                          z) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T =
                  ∫ (x : UnitAddTorus (Fin d)),
                      mT' x * u.toCylinder (T, x) ∂AnalysisBase.Domains.torusMeasure d -
                    ∫ (x : UnitAddTorus (Fin d)),
                      m0 x * u.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d →
                MeasureTheory.Integrable m' (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) →
                  MeasureTheory.Integrable w' (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) →
                    MeasureTheory.Integrable (fun z => F z (m' z))
                        (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) →
                      MeasureTheory.Integrable
                          (fun z =>
                            (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H z))
                                (m' z) (w' z)).toReal)
                          (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) →
                        MeasureTheory.Integrable mT' (AnalysisBase.Domains.torusMeasure d) →
                          MeasureTheory.Integrable (fun x => uT x * mT' x)
                              (AnalysisBase.Domains.torusMeasure d) →
                            ∫ (z : ℝ × UnitAddTorus (Fin d)),
                                  (MFG.Potential.perspective
                                        (MFG.Potential.hamiltonianLagrangian (H z)) (m z)
                                        (-m z • dH z (MFG.Potential.c1SpaceGrad u z))).toReal +
                                    F z (m z) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T +
                                ∫ (x : UnitAddTorus (Fin d)),
                                  uT x * mT x ∂AnalysisBase.Domains.torusMeasure d ≤
                              ∫ (z : ℝ × UnitAddTorus (Fin d)),
                                  (MFG.Potential.perspective
                                        (MFG.Potential.hamiltonianLagrangian (H z)) (m' z)
                                        (w' z)).toReal +
                                    F z (m' z) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T +
                                ∫ (x : UnitAddTorus (Fin d)),
                                  uT x * mT' x ∂AnalysisBase.Domains.torusMeasure d
```

**Proof record:** [[Classical-Potential-MFG-Solution-Minimizes-Primal-and-Dual-Functionals.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Test-Function]]
- [[Cylinder-Test-Spatial-Gradient]]
- [[Fenchel-Conjugate]]
- [[Half-Line-Extension]]
- [[Hamiltonian-Lagrangian]]
- [[Potential-Perspective-Functional]]
- [[Torus-Measure]]
<!-- generated:end -->

---
type: "theorem"
title: "Classical cylinder potential-MFG weak duality"
summary: "On the periodic space-time cylinder, the negative dual transport cost is bounded above by the primal potential-MFG functional for any C1 subterminal test and admissible density-flux-terminal triple."
tags: ["mfg", "potential-mfg", "duality"]
aliases: []
lean: ["MFG.Potential.cylinder_primal_dual_weak_duality_c1"]
challenge: "Challenges.MFG.Potential.ClassicalOptimality"
sources: ["gomesTimeDependentFirstOrder2024", "GPV", "Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $T \in \mathbb{R}$, and equip $\mathbb{R} \times \mathbb{T}^d$ with the [[Cylinder-Measure|cylinder measure]] $\mu_{d,T}$ and $\mathbb{T}^d$ with the [[Torus-Measure|normalized torus measure]] $\mu_d$. Let $f, F : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R} \to \mathbb{R}$ and $H : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R}^d \to \mathbb{R}$ be such that for every $z$, $s \mapsto f(z, s)$ is strictly increasing on $[0, \infty)$ and $s \mapsto F(z, s)$ has right derivative $f(z, s)$ within $[0, \infty)$ at every $s \ge 0$. For each $z$, let $\tilde{F}_z^*$ be the [[Fenchel-Conjugate|Fenchel conjugate]] of the [[Half-Line-Extension|half-line extension]] of $F(z, \cdot)$ (set to $+\infty$ on $(-\infty, 0)$), and let $\Phi_z(s, \xi)$ be the density-flux [[Potential-Perspective-Functional|perspective functional]] of the [[Fenchel-Conjugate|Fenchel conjugate]] [[Hamiltonian-Lagrangian|Lagrangian]] $L_z(\zeta) = \sup_{q \in \mathbb{R}^d} (\langle \zeta, q \rangle - H(z, q))$ ($\Phi_z(s, \xi) = s L_z(-s^{-1} \xi)$ for $s > 0$, $0$ at $(0, 0)$, and $+\infty$ otherwise).

Let $v$ be a [[Cylinder-Test-Function|periodic $C^1$ cylinder test]] with time derivative $\partial_t v$ and [[Cylinder-Test-Spatial-Gradient|spatial gradient]] $\nabla_x v$, let $m_0, m_T, u_T : \mathbb{T}^d \to \mathbb{R}$, and let $m : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$ and $w : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}^d$. Assume:

1. $m \ge 0$ $\mu_{d,T}$-a.e., $m_T \ge 0$ $\mu_d$-a.e., and $v(T, x) \le u_T(x)$ for $\mu_d$-a.e. $x \in \mathbb{T}^d$.
2. $\tilde{F}_z^*(-\partial_t v(z) + H(z, \nabla_x v(z))) < +\infty$ and $\Phi_z(m(z), w(z)) < +\infty$ for $\mu_{d,T}$-a.e. $z$.
3. The weak continuity identity holds against $v$:
$$
\int \bigl(m(z) \partial_t v(z) + \langle w(z), \nabla_x v(z) \rangle\bigr) \, d\mu_{d,T}(z) = \int m_T(x) v(T, x) \, d\mu_d(x) - \int m_0(x) v(0, x) \, d\mu_d(x).
$$
4. The functions $m$, $w$, $z \mapsto F(z, m(z))$, $z \mapsto \Phi_z(m(z), w(z))_{\mathbb{R}}$, and $z \mapsto \tilde{F}_z^*(-\partial_t v(z) + H(z, \nabla_x v(z)))_{\mathbb{R}}$ are $\mu_{d,T}$-integrable, and $m_0$, $m_T$, and $u_T m_T$ are $\mu_d$-integrable.

Then
$$
-\Bigl(\int \bigl(\Phi_z(m(z), w(z))_{\mathbb{R}} + F(z, m(z))\bigr) \, d\mu_{d,T}(z) + \int u_T(x) m_T(x) \, d\mu_d(x)\Bigr) \le \int \tilde{F}_z^*\bigl(-\partial_t v(z) + H(z, \nabla_x v(z))\bigr)_{\mathbb{R}} \, d\mu_{d,T}(z) - \int m_0(x) v(0, x) \, d\mu_d(x).
$$

## Why it matters

This is the fundamental primal–dual inequality for time-dependent potential mean-field games on $(0, T) \times \mathbb{T}^d$. Together with the zero-gap equality at a classical solution, it yields simultaneous optimality of both the primal potential problem and the dual Benamou–Brenier transport problem.

## Proof idea

At $\mu_{d,T}$-almost every $z$, sum [[Coupling-Fenchel-Defect-and-Vacuum-Complementarity]] (with $\alpha = -\partial_t v(z) + H(z, \nabla_x v(z))$) and [[Pointwise-Hamiltonian-Flux-Fenchel-Defect-Nonnegativity]] (with $p = \nabla_x v(z)$); the terms $m(z) H(z, \nabla_x v(z))$ cancel, leaving the nonnegative integrand $\tilde{F}_z^*(\alpha)_{\mathbb{R}} + \Phi_z(m, w)_{\mathbb{R}} + F(z, m) + m \partial_t v + \langle w, \nabla_x v \rangle \ge 0$. Integrating over $\mu_{d,T}$, substituting the weak continuity identity, and using $\int m_T v(T, \cdot) \le \int u_T m_T$ from $m_T \ge 0$ and $v(T, \cdot) \le u_T$ gives the inequality.

## Fidelity

Sources: Gomes and Ricciardi (`gomesTimeDependentFirstOrder2024`, ESAIM: COCV **32** (2026), Paper No. 20), §3.1, Proposition 3.2, pp. 9–10, and §6, proof of Theorem 2.6, pp. 26–27; Gomes, Pimentel, and Voskanyan (`GPV`, Springer 2016), §1.2.4, pp. 10–11; Ekeland and Témam (`Ekeland`, SIAM 1999), Ch. III, §4, Theorem 4.1, pp. 59–61.

Differences from the sources: stated on the periodic cylinder $(0, T) \times \mathbb{T}^d$ with `C1PeriodicTest d` rather than on a bounded domain with Neumann boundary conditions (as in Gomes and Ricciardi); no convexity or smoothness is assumed on $H$, and all finiteness and Bochner integrability hypotheses are stated explicitly. Note also that $T \in \mathbb{R}$ is unrestricted (if $T \le 0$, `cylinderMeasure d T = 0` and the theorem reduces to the terminal-initial comparison $-\int u_T m_T \le -\int m_0 v(0, \cdot)$).

Vacuity check: all eight integrability hypotheses (`hm_int`, `hw_int`, `hF_int`, `hpersp_int`, `hconj_int`, `hm0_int`, `hmT_int`, `huTmT_int`) together with the $L^\infty$ bounds of `C1PeriodicTest` ensure every Bochner integral in `hcont` and the conclusion is genuine (`hm0_int` is retained in the signature specifically so $\int m_0 v(0, \cdot)$ is never totalized to $0$). A.e. finiteness (`hconj_fin`, `hpersp_fin`) and nonnegativity (`hm_nonneg`) ensure `.toReal` is never evaluated at $\top$ or $\bot$. All hypotheses are satisfied by e.g. $d = 1$, $T = 1$, $f(z, s) = s$, $F(z, s) = s^2 / 2$, $H(z, p) = \lVert p \rVert^2 / 2$, $v \equiv 0$, $u_T \equiv 0$, $m \equiv 1$, $w \equiv 0$, $m_0 \equiv 1$, $m_T \equiv 1$.

Blocking note: this declaration is not in a challenge file because its signature references `MFG.Potential.halfLineExtend`, `MFG.Potential.perspective`, `MFG.Potential.hamiltonianLagrangian` (in `lean/MFG/Potential/Defect.lean`), and `MFG.Potential.c1SpaceGrad` (in `lean/MFG/Potential/ClassicalOptimality.lean`), all outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.ClassicalOptimality`

**Lean:** `MFG.Potential.cylinder_primal_dual_weak_duality_c1`, in `MFG.Potential.ClassicalOptimality`

```lean
MFG.Potential.cylinder_primal_dual_weak_duality_c1 {d : ℕ} {T : ℝ}
  {f F : ℝ × UnitAddTorus (Fin d) → ℝ → ℝ}
  {H : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {m0 mT uT : UnitAddTorus (Fin d) → ℝ} {m : ℝ × UnitAddTorus (Fin d) → ℝ}
  {w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
  (v : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d)
  (hf_mono : ∀ (z : ℝ × UnitAddTorus (Fin d)), StrictMonoOn (f z) (Set.Ici 0))
  (hF_deriv :
    ∀ (z : ℝ × UnitAddTorus (Fin d)) (m : ℝ), 0 ≤ m → HasDerivWithinAt (F z) (f z m) (Set.Ici 0) m)
  (hm_nonneg :
    ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T, 0 ≤ m z)
  (hmT_nonneg : ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d, 0 ≤ mT x)
  (hvT :
    ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d, v.toCylinder (T, x) ≤ uT x)
  (hconj_fin :
    ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
      AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
          ((-v.timeDeriv z + H z (MFG.Potential.c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ) <
        ⊤)
  (hpersp_fin :
    ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
      MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H z)) (m z) (w z) < ⊤)
  (hcont :
    ∫ (z : ℝ × UnitAddTorus (Fin d)),
        m z * v.timeDeriv z +
          inner ℝ (w z)
            (MFG.Potential.c1SpaceGrad v z) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T =
      ∫ (x : UnitAddTorus (Fin d)),
          mT x * v.toCylinder (T, x) ∂AnalysisBase.Domains.torusMeasure d -
        ∫ (x : UnitAddTorus (Fin d)),
          m0 x * v.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d)
  (hm_int : MeasureTheory.Integrable m (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hw_int : MeasureTheory.Integrable w (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hF_int :
    MeasureTheory.Integrable (fun z => F z (m z))
      (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hpersp_int :
    MeasureTheory.Integrable
      (fun z =>
        (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H z)) (m z) (w z)).toReal)
      (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hconj_int :
    MeasureTheory.Integrable
      (fun z =>
        (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
            ((-v.timeDeriv z + H z (MFG.Potential.c1SpaceGrad v z)) •
              ContinuousLinearMap.id ℝ ℝ)).toReal)
      (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hm0_int : MeasureTheory.Integrable m0 (AnalysisBase.Domains.torusMeasure d))
  (hmT_int : MeasureTheory.Integrable mT (AnalysisBase.Domains.torusMeasure d))
  (huTmT_int :
    MeasureTheory.Integrable (fun x => uT x * mT x) (AnalysisBase.Domains.torusMeasure d)) :
  -(∫ (z : ℝ × UnitAddTorus (Fin d)),
          (MFG.Potential.perspective (MFG.Potential.hamiltonianLagrangian (H z)) (m z)
                (w z)).toReal +
            F z (m z) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T +
        ∫ (x : UnitAddTorus (Fin d)), uT x * mT x ∂AnalysisBase.Domains.torusMeasure d) ≤
    ∫ (z : ℝ × UnitAddTorus (Fin d)),
        (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
            ((-v.timeDeriv z + H z (MFG.Potential.c1SpaceGrad v z)) •
              ContinuousLinearMap.id ℝ
                ℝ)).toReal ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T -
      ∫ (x : UnitAddTorus (Fin d)), m0 x * v.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d
```

**Proof record:** [[Classical-Cylinder-Potential-MFG-Weak-Duality.proof]]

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

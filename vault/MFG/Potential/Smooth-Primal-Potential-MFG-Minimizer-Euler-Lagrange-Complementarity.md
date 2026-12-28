---
type: "theorem"
title: "Smooth primal potential-MFG minimizer Euler-Lagrange complementarity"
summary: "A C1 periodic minimizer of the primal potential-MFG functional along perturbations vanishing at t = T induces an integrable nonnegative density satisfying Hamilton-Jacobi vacuum complementarity and the weak continuity equation."
tags: ["mfg", "potential-mfg", "optimality", "euler-lagrange"]
aliases: []
lean: ["MFG.Potential.cylinder_smooth_primal_minimizer_euler_lagrange"]
challenge: "Challenges.MFG.Potential.ClassicalOptimality"
sources: ["gomesTimeDependentFirstOrder2024", "GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$, with [[Cylinder-Measure|cylinder measure]] $\mu_{d,T}$ on $\mathbb{R} \times \mathbb{T}^d$ and [[Torus-Measure|normalized torus measure]] $\mu_d$ on $\mathbb{T}^d$. Let $f, F : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R} \to \mathbb{R}$, $H : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R}^d \to \mathbb{R}$, $dH : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R}^d \to \mathbb{R}^d$, $m_0 : \mathbb{T}^d \to \mathbb{R}$, and let $u$ be a [[Cylinder-Test-Function|periodic $C^1$ cylinder test]]. Let $\tilde{F}_z^*$ denote the [[Fenchel-Conjugate|Fenchel conjugate]] of the [[Half-Line-Extension|half-line extension]] of $F(z, \cdot)$ (set to $+\infty$ on $(-\infty, 0)$). Assume:

1. For every $z$, $f(z, \cdot)$ is strictly increasing and continuous on $[0, \infty)$, $F(z, 0) = 0$, and $F(z, \cdot)$ has right derivative $f(z, s)$ within $[0, \infty)$ at every $s \ge 0$.
2. For every $s \ge 0$, $z \mapsto F(z, s)$ is measurable; there exists $C_0 \in \mathbb{R}$ with $-C_0 \le f(z, 0)$ for $\mu_{d,T}$-a.e. $z$; and for every $R \in \mathbb{R}$ there exists $M \ge 0$ with $R \le f(z, M)$ for $\mu_{d,T}$-a.e. $z$.
3. For every $z$, $H(z, \cdot)$ is convex on $\mathbb{R}^d$ and Fréchet differentiable at every $p \in \mathbb{R}^d$ with gradient $dH(z, p)$; for every $p \in \mathbb{R}^d$, $z \mapsto H(z, p)$ is measurable; and for every $R \in \mathbb{R}$ there exists $C \in \mathbb{R}$ such that for $\mu_{d,T}$-a.e. $z$ and every $p \in \mathbb{R}^d$ with $\lVert p \rVert \le R$, $\lvert H(z, p) \rvert \le C$ and $\lVert dH(z, p) \rVert \le C$.
4. $m_0$ is $\mu_d$-integrable.
5. For every [[Cylinder-Test-Function|periodic $C^1$ cylinder test]] $\varphi$ vanishing at $t = T$ and every $\varepsilon \in \mathbb{R}$,
$$
\int \tilde{F}_z^*\bigl(-\partial_t u(z) + H(z, \nabla_x u(z))\bigr)_{\mathbb{R}} \, d\mu_{d,T}(z) - \int m_0(x) u(0, x) \, d\mu_d(x)
$$
is at most
$$
\int \tilde{F}_z^*\bigl(-(\partial_t u(z) + \varepsilon \partial_t \varphi(z)) + H(z, \nabla_x u(z) + \varepsilon \nabla_x \varphi(z))\bigr)_{\mathbb{R}} \, d\mu_{d,T}(z) - \int m_0(x) \bigl(u(0, x) + \varepsilon \varphi(0, x)\bigr) \, d\mu_d(x).
$$

Then there exists a $\mu_{d,T}$-integrable function $m : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$ such that:

1. $m \ge 0$ $\mu_{d,T}$-a.e.
2. For $\mu_{d,T}$-a.e. $z$, $-\partial_t u(z) + H(z, \nabla_x u(z)) \le f(z, m(z))$, and if $m(z) > 0$ then $-\partial_t u(z) + H(z, \nabla_x u(z)) = f(z, m(z))$.
3. For every [[Cylinder-Test-Function|periodic $C^1$ cylinder test]] $\varphi$ vanishing at $t = T$,
$$
\int \bigl(m(z) \partial_t \varphi(z) + \langle -m(z) \, dH(z, \nabla_x u(z)), \nabla_x \varphi(z) \rangle\bigr) \, d\mu_{d,T}(z) + \int m_0(x) \varphi(0, x) \, d\mu_d(x) = 0.
$$

Here $\nabla_x$ of a periodic $C^1$ cylinder test is its [[Cylinder-Test-Spatial-Gradient|spatial gradient]].

## Why it matters

This is the direct Euler–Lagrange theorem for the primal variational problem of time-dependent potential mean-field games: any $C^1$ primal minimizer automatically generates a nonnegative density $m$ solving the coupled Hamilton–Jacobi complementarity relation and weak continuity equation, including the vacuum region $\{m = 0\}$.

## Proof idea

On a full-measure set of good points $z$, strict monotonicity, continuity, and coercivity of $f(z, \cdot)$ yield a unique continuous optimizer map $s \mapsto M_z(s) \ge 0$ satisfying $\tilde{F}_z^*(s) = s M_z(s) - F(z, M_z(s))$, $(\tilde{F}_z^*)'(s) = M_z(s)$, and the vacuum complementarity condition $s \le f(z, M_z(s))$ with equality when $M_z(s) > 0$. Setting $m(z) = M_z(-\partial_t u(z) + H(z, \nabla_x u(z)))$, Carathéodory measurability and rational supremum approximation of $\tilde{F}_z^*$ give measurability of $m$ (via difference quotients of $\tilde{F}_z^*$), while the uniform coercivity and Hamiltonian bounds bound $m$ in $L^\infty$ and hence in $L^1$. For any test $\varphi$ vanishing at $t = T$, dominated differentiation under the integral sign on $\varepsilon \in [-1, 1]$ computes the first variation at $\varepsilon = 0$, whose vanishing gives the weak continuity equation.

## Fidelity

Sources: Gomes and Ricciardi (`gomesTimeDependentFirstOrder2024`, ESAIM: COCV **32** (2026), Paper No. 20), §3.1, Proposition 3.1, p. 9 (repaired in the vacuum region $\{m = 0\}$ using §2.2, eq. (2.11) and Remark 2.3, pp. 6–7, where $(F_z^*)'(\alpha) = 0$ yields $\alpha \le f(z, 0)$ rather than equality $\alpha = f(z, 0)$); Gomes, Pimentel, and Voskanyan (`GPV`, Springer 2016), §1.2.4, pp. 10–11.

Differences from the sources: stated on the periodic cylinder $(0, T) \times \mathbb{T}^d$ with `C1PeriodicTest d`, repairing Proposition 3.1 of Gomes and Ricciardi in the vacuum region by outputting complementarity rather than unconditional equality. Perturbations $u + \varepsilon \varphi$ are written directly via `u.timeDeriv + ε * φ.timeDeriv` and `c1SpaceGrad u + ε • c1SpaceGrad φ` rather than requiring a vector-space instance on `C1PeriodicTest d`, and tests satisfy `φ.VanishesAt T` so no terminal density $m_T$ appears. Note also that the proof does not actually use `hT : 0 < T` or `hH_conv : ∀ z, ConvexOn ℝ univ (H z)` (they are acknowledged via a dummy `have _` binding on line 505), though both are standard hypotheses of the setting.

Vacuity check: the coercivity, lower bound, normalization $F(z, 0) = 0$, Carathéodory measurability, and local boundedness hypotheses ensure that for every $\varepsilon \in \mathbb{R}$ the conjugate $\tilde{F}_z^*(\alpha_\varepsilon(z))$ is finite a.e. and integrable (proved in the proof for $\varepsilon = 0$ and locally dominated in $\varepsilon$), and $m_0 (u + \varepsilon \varphi)(0, \cdot)$ is integrable, so the minimality inequality `hu_min` compares genuine finite Bochner integrals rather than totalized zeroes. All hypotheses are satisfied by e.g. $d = 1$, $T = 1$, $f(z, s) = s$, $F(z, s) = s^2 / 2$, $H(z, p) = \lVert p \rVert^2 / 2$, $dH(z, p) = p$, $u(t, x) = 1 - t$, $m_0 \equiv 1$.

Blocking note: this declaration is not in a challenge file because its signature references `MFG.Potential.halfLineExtend` (in `lean/MFG/Potential/Defect.lean`) and `MFG.Potential.c1SpaceGrad` (in `lean/MFG/Potential/ClassicalOptimality.lean`), both outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.ClassicalOptimality`

**Lean:** `MFG.Potential.cylinder_smooth_primal_minimizer_euler_lagrange`, in `MFG.Potential.ClassicalOptimality`

```lean
MFG.Potential.cylinder_smooth_primal_minimizer_euler_lagrange {d : ℕ} {T : ℝ} (hT : 0 < T)
  {f F : ℝ × UnitAddTorus (Fin d) → ℝ → ℝ}
  {H : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {dH : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {m0 : UnitAddTorus (Fin d) → ℝ} (u : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d)
  (hf_mono : ∀ (z : ℝ × UnitAddTorus (Fin d)), StrictMonoOn (f z) (Set.Ici 0))
  (hf_cont : ∀ (z : ℝ × UnitAddTorus (Fin d)), ContinuousOn (f z) (Set.Ici 0))
  (hF_zero : ∀ (z : ℝ × UnitAddTorus (Fin d)), F z 0 = 0)
  (hF_deriv :
    ∀ (z : ℝ × UnitAddTorus (Fin d)) (s : ℝ), 0 ≤ s → HasDerivWithinAt (F z) (f z s) (Set.Ici 0) s)
  (hF_meas : ∀ (s : ℝ), 0 ≤ s → Measurable fun z => F z s)
  (hf_lb :
    ∃ C0,
      ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
        -C0 ≤ f z 0)
  (hf_coercive :
    ∀ (R : ℝ),
      ∃ M,
        0 ≤ M ∧
          ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
            R ≤ f z M)
  (hH_conv : ∀ (z : ℝ × UnitAddTorus (Fin d)), ConvexOn ℝ Set.univ (H z))
  (hH_diff :
    ∀ (z : ℝ × UnitAddTorus (Fin d)) (p : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (H z) ((innerSL ℝ) (dH z p)) p)
  (hH_meas : ∀ (p : EuclideanSpace ℝ (Fin d)), Measurable fun z => H z p)
  (hH_bdd :
    ∀ (R : ℝ),
      ∃ C,
        ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
          ∀ (p : EuclideanSpace ℝ (Fin d)), ‖p‖ ≤ R → |H z p| ≤ C ∧ ‖dH z p‖ ≤ C)
  (hm0_int : MeasureTheory.Integrable m0 (AnalysisBase.Domains.torusMeasure d))
  (hu_min :
    ∀ (φ : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d),
      φ.VanishesAt T →
        ∀ (ε : ℝ),
          ∫ (z : ℝ × UnitAddTorus (Fin d)),
                (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
                    ((-u.timeDeriv z + H z (MFG.Potential.c1SpaceGrad u z)) •
                      ContinuousLinearMap.id ℝ
                        ℝ)).toReal ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T -
              ∫ (x : UnitAddTorus (Fin d)),
                m0 x * u.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d ≤
            ∫ (z : ℝ × UnitAddTorus (Fin d)),
                (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend (F z))
                    ((-(u.timeDeriv z + ε * φ.timeDeriv z) +
                        H z (MFG.Potential.c1SpaceGrad u z + ε • MFG.Potential.c1SpaceGrad φ z)) •
                      ContinuousLinearMap.id ℝ
                        ℝ)).toReal ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T -
              ∫ (x : UnitAddTorus (Fin d)),
                m0 x *
                  (u.toCylinder (0, x) +
                    ε * φ.toCylinder (0, x)) ∂AnalysisBase.Domains.torusMeasure d) :
  ∃ m,
    MeasureTheory.Integrable m (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) ∧
      (∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
          0 ≤ m z) ∧
        (∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
            -u.timeDeriv z + H z (MFG.Potential.c1SpaceGrad u z) ≤ f z (m z) ∧
              (0 < m z → -u.timeDeriv z + H z (MFG.Potential.c1SpaceGrad u z) = f z (m z))) ∧
          ∀ (φ : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d),
            φ.VanishesAt T →
              ∫ (z : ℝ × UnitAddTorus (Fin d)),
                    m z * φ.timeDeriv z +
                      inner ℝ (-m z • dH z (MFG.Potential.c1SpaceGrad u z))
                        (MFG.Potential.c1SpaceGrad φ
                          z) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T +
                  ∫ (x : UnitAddTorus (Fin d)),
                    m0 x * φ.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d =
                0
```

**Proof record:** [[Smooth-Primal-Potential-MFG-Minimizer-Euler-Lagrange-Complementarity.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Test-Function]]
- [[Cylinder-Test-Spatial-Gradient]]
- [[Fenchel-Conjugate]]
- [[Half-Line-Extension]]
- [[Torus-Measure]]
<!-- generated:end -->

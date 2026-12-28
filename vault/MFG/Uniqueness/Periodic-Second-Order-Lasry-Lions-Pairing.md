---
type: "theorem"
title: "Second-order spacetime Lasry–Lions pairing on the periodic cylinder"
summary: "Cross-testing two time-dependent periodic classical-HJB and weak-FP solutions with matching initial density and terminal value cancels diffusion and boundary terms."
tags: ["mfg", "uniqueness", "time-dependent", "lasry-lions", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.periodic_secondOrder_lasryLions_pairing"]
challenge: "Challenges.MFG.Uniqueness.TimeDependent"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $T, \nu \in \mathbb{R}$, let $H_0 : \mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, let $D_p H_0 : \mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$, let $F : \mathbb{R} \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, and let $u_1, u_2, m_1, m_2 : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$. Assume that:
- for every $t \in [0, T]$, the spatial slices $u_1(t, \cdot)$ and $u_2(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]];
- $u_1, u_2 \in C^2(\mathbb{R} \times \mathbb{R}^d)$, and $m_1, m_2, H_0, D_p H_0, F$ are jointly continuous on their domains;
- $m_1(0, x) = m_2(0, x)$ and $u_1(T, x) = u_2(T, x)$ for every $x \in \mathbb{R}^d$;
- for every $t \in (0, T)$, $x \in \mathbb{R}^d$, and $k \in \{1, 2\}$,
$$
-\partial_t u_k(t, x) - \nu \Delta u_k(t, x) + H_0(t, x, D u_k(t, x)) = F(t, x, m_k(t, x)),
$$
where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]] and $D$ is the [[Euclidean-Spatial-Gradient|spatial gradient]];
- for every $\varphi \in C^2(\mathbb{R} \times \mathbb{R}^d)$ whose spatial slices $\varphi(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] for all $t \in [0, T]$, and for $k \in \{1, 2\}$, integrating over the [[Torus-Measure|unit cell]] $(0, 1]^d$,
$$
\begin{aligned}
&\int_{(0,1]^d} m_k(T, x)\,\varphi(T, x)\, dx - \int_{(0,1]^d} m_k(0, x)\,\varphi(0, x)\, dx \\
&\quad = \int_0^T \int_{(0,1]^d} m_k(t, x)\Bigl(\partial_t \varphi(t, x) + \nu \Delta \varphi(t, x) - \sum_{i=1}^d (D_p H_0(t, x, D u_k(t, x)))_i\,\partial_i \varphi(t, x)\Bigr)\, dx\, dt,
\end{aligned}
$$
where $\partial_i$ is the $i$-th [[Smooth-Periodic-Function|coordinate partial derivative]].

Then
$$
\begin{aligned}
\int_0^T \int_{(0,1]^d} \Biggl(&(F(t, x, m_1(t, x)) - F(t, x, m_2(t, x)))(m_1(t, x) - m_2(t, x)) \\
&+ \bigl(-H_0(t, x, D u_1(t, x)) + H_0(t, x, D u_2(t, x))\bigr)(m_1(t, x) - m_2(t, x)) \\
&+ \sum_{i=1}^d \bigl(m_1(t, x) (D_p H_0(t, x, D u_1(t, x)))_i - m_2(t, x) (D_p H_0(t, x, D u_2(t, x)))_i\bigr) \\
&\qquad \cdot (\partial_i u_1(t, x) - \partial_i u_2(t, x))\Biggr)\, dx\, dt = 0.
\end{aligned}
$$

## Why it matters

It is the time-dependent Lasry–Lions cross-testing identity underlying density uniqueness in [[Periodic-MFG-Unique-Classical]], valid for any real viscosity parameter $\nu$.

## Proof idea

Test both weak Fokker–Planck identities with $\varphi = u_1 - u_2$. The terminal boundary integrals vanish because $u_1(T, \cdot) = u_2(T, \cdot)$ and the initial boundary integrals cancel upon subtraction because $m_1(0, \cdot) = m_2(0, \cdot)$. Combining the two iterated integrals using continuity on $[0, T] \times [0, 1]^d$, negating, and substituting $\partial_t(u_1 - u_2) + \nu \Delta(u_1 - u_2)$ from the difference of the HJB equations yields the identity.

## Fidelity

No source prints this statement: it is a project lemma. It generalizes the pairing identity of Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.5, equation (1.23), printed p. 13, which is for a quadratic Hamiltonian and classical equations in differential form, to a general Hamiltonian $H_0$ with a free drift field $D_pH_0$, a time-dependent coupling and a weak Fokker–Planck formulation. The identity is algebraic and does not use that $D_pH_0$ is the gradient of $H_0$. An earlier version also cited Ferreira, Gomes, and Tada (2021), Proposition 7.3, which an audit could not locate in the source file; that citation is dropped.

Note that $T \in \mathbb{R}$ is not constrained to $T \ge 0$ (when $T \le 0$, $(0, T)$ is empty and the identity holds trivially as $0 = 0$), and $m_1, m_2$ are not assumed periodic here because the weak Fokker–Planck equations are already given on `euclideanCell d`. Vacuity check: `ContDiff ℝ 2` on $u_1, u_2$ and joint continuity of $m_1, m_2, H_0, D_p H_0, F$ ensure that all derivatives are genuine and every integrand is continuous on $[0, T] \times [0, 1]^d$, hence genuinely integrable; the hypotheses are satisfiable (e.g. $u_1 = u_2 = 0$, $m_1 = m_2 = 1$, $H_0 = 0$, $D_p H_0 = 0$, $F = 0$). Stated in the challenge `Challenges.MFG.Uniqueness.TimeDependent`; the derivatives `spatialGrad` and `spatialLaplacian` it uses are in `lean/MFG/Spec/Uniqueness/Basic.lean`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.TimeDependent`

**Lean:** `MFG.Uniqueness.periodic_secondOrder_lasryLions_pairing`, in `MFG.Uniqueness.TimeDependent`

```lean
MFG.Uniqueness.periodic_secondOrder_lasryLions_pairing {d : ℕ} {T : ℝ} (ν : ℝ)
  (H₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (DpH₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u₁ u₂ m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (hu₁_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u₁ t))
  (hu₂_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u₂ t))
  (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁)) (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
  (hm₁_cont : Continuous (Function.uncurry m₁)) (hm₂_cont : Continuous (Function.uncurry m₂))
  (hH₀_cont : Continuous fun q => H₀ q.1 q.2.1 q.2.2)
  (hDpH₀_cont : Continuous fun q => DpH₀ q.1 q.2.1 q.2.2)
  (hF_cont : Continuous fun q => F q.1 q.2.1 q.2.2)
  (hm₀_eq : ∀ (x : EuclideanSpace ℝ (Fin d)), m₁ 0 x = m₂ 0 x)
  (huT_eq : ∀ (x : EuclideanSpace ℝ (Fin d)), u₁ T x = u₂ T x)
  (hHJB₁ :
    ∀ t ∈ Set.Ioo 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => u₁ s x) t - ν * MFG.Uniqueness.spatialLaplacian (u₁ t) x +
            H₀ t x (MFG.Uniqueness.spatialGrad (u₁ t) x) =
          F t x (m₁ t x))
  (hHJB₂ :
    ∀ t ∈ Set.Ioo 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => u₂ s x) t - ν * MFG.Uniqueness.spatialLaplacian (u₂ t) x +
            H₀ t x (MFG.Uniqueness.spatialGrad (u₂ t) x) =
          F t x (m₂ t x))
  (hFP₁ :
    ∀ (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (φ t)) →
        ContDiff ℝ 2 (Function.uncurry φ) →
          (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                m₁ T x * φ T x) -
              ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                m₁ 0 x * φ 0 x =
            ∫ (t : ℝ) in Set.Ioo 0 T,
              ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                m₁ t x *
                  (deriv (fun s => φ s x) t + ν * MFG.Uniqueness.spatialLaplacian (φ t) x -
                    ∑ i,
                      (DpH₀ t x (MFG.Uniqueness.spatialGrad (u₁ t) x)).ofLp i *
                        AnalysisBase.Domains.partialDeriv i (φ t) x))
  (hFP₂ :
    ∀ (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (φ t)) →
        ContDiff ℝ 2 (Function.uncurry φ) →
          (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                m₂ T x * φ T x) -
              ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                m₂ 0 x * φ 0 x =
            ∫ (t : ℝ) in Set.Ioo 0 T,
              ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                m₂ t x *
                  (deriv (fun s => φ s x) t + ν * MFG.Uniqueness.spatialLaplacian (φ t) x -
                    ∑ i,
                      (DpH₀ t x (MFG.Uniqueness.spatialGrad (u₂ t) x)).ofLp i *
                        AnalysisBase.Domains.partialDeriv i (φ t) x)) :
  ∫ (t : ℝ) in Set.Ioo 0 T,
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        (F t x (m₁ t x) - F t x (m₂ t x)) * (m₁ t x - m₂ t x) +
          ((-H₀ t x (MFG.Uniqueness.spatialGrad (u₁ t) x) +
                H₀ t x (MFG.Uniqueness.spatialGrad (u₂ t) x)) *
              (m₁ t x - m₂ t x) +
            ∑ i,
              (m₁ t x * (DpH₀ t x (MFG.Uniqueness.spatialGrad (u₁ t) x)).ofLp i -
                  m₂ t x * (DpH₀ t x (MFG.Uniqueness.spatialGrad (u₂ t) x)).ofLp i) *
                (AnalysisBase.Domains.partialDeriv i (u₁ t) x -
                  AnalysisBase.Domains.partialDeriv i (u₂ t) x)) =
    0
```

**Proof record:** [[Periodic-Second-Order-Lasry-Lions-Pairing.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->

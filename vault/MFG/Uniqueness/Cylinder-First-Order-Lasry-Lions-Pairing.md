---
type: "theorem"
title: "First-order spacetime Lasry–Lions pairing on the cylinder"
summary: "Cross-testing two first-order cylinder HJB and weak continuity-equation solutions with matching initial density and terminal value yields the spacetime Lasry–Lions identity."
tags: ["mfg", "uniqueness", "time-dependent", "lasry-lions", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.cylinder_firstOrder_lasryLions_pairing"]
challenge: "Challenges.MFG.Uniqueness.TimeDependent"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $T \in \mathbb{R}$, let $H_0 : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R}^d \to \mathbb{R}$, let $D_p H_0 : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R}^d \to \mathbb{R}^d$, let $F : (\mathbb{R} \times \mathbb{T}^d) \times \mathbb{R} \to \mathbb{R}$, let $u_1, u_2$ be [[Cylinder-Test-Function|periodic $C^1$ cylinder test functions]], let $m_1, m_2 : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$, and let $m_0 : \mathbb{T}^d \to \mathbb{R}$. Assume that:
- $m_1$ and $m_2$ are integrable with respect to the [[Cylinder-Measure|cylinder measure]] $\mu_{d,T}$ on $(0, T) \times \mathbb{T}^d$;
- $m_0$ and the terminal slices $x \mapsto m_1(T, x)$ and $x \mapsto m_2(T, x)$ are integrable with respect to the [[Torus-Measure|torus Haar measure]] $\mu_{\mathbb{T}^d}$;
- for every [[Cylinder-Test-Function|periodic $C^1$ cylinder test function]] $u$ and every $i \in \{1, \dots, d\}$, the drift component $z \mapsto (D_p H_0(z, D u(z)))_i$ belongs to $L^\infty(\mu_{d,T})$;
- $u_1(T, x) = u_2(T, x)$ for every $x \in \mathbb{T}^d$;
- for every $t \in [0, T]$, $x \in \mathbb{T}^d$, and $k \in \{1, 2\}$,
$$
-\partial_t u_k(t, x) + H_0\bigl((t, x), D u_k(t, x)\bigr) = F\bigl((t, x), m_k(t, x)\bigr);
$$
- for every [[Cylinder-Test-Function|periodic $C^1$ cylinder test function]] $\varphi$ and $k \in \{1, 2\}$,
$$
\int_{\mathbb{T}^d} m_k(T, x)\,\varphi(T, x)\, d\mu_{\mathbb{T}^d}(x)
- \int_{\mathbb{T}^d} m_0(x)\,\varphi(0, x)\, d\mu_{\mathbb{T}^d}(x)
= \int_{(0,T)\times\mathbb{T}^d} m_k(z)\Bigl(\partial_t \varphi(z) - \sum_{i=1}^d (D_p H_0(z, D u_k(z)))_i\,\partial_i \varphi(z)\Bigr)\, d\mu_{d,T}(z).
$$

Then
$$
\begin{aligned}
\int_{(0,T)\times\mathbb{T}^d} \Biggl(&(F(z, m_1(z)) - F(z, m_2(z)))(m_1(z) - m_2(z)) \\
&+ \bigl(-H_0(z, D u_1(z)) + H_0(z, D u_2(z))\bigr)(m_1(z) - m_2(z)) \\
&+ \sum_{i=1}^d \bigl(m_1(z) (D_p H_0(z, D u_1(z)))_i - m_2(z) (D_p H_0(z, D u_2(z)))_i\bigr)(\partial_i u_1(z) - \partial_i u_2(z))\Biggr)\, d\mu_{d,T}(z) = 0.
\end{aligned}
$$

## Why it matters

It provides the Lasry–Lions spacetime pairing identity directly on `cylinderMeasure d T` for low-regularity ($L^1$) weak solutions of the first-order continuity equation paired with $C^1$ HJB value functions.

## Proof idea

Form the test function $\varphi = u_1 - u_2 \in C^1_{\mathrm{per}}$, which vanishes at $t = T$. Subtracting the two weak continuity identities cancels both the terminal integrals (since $\varphi(T, \cdot) = 0$) and the initial integrals (since $m_1$ and $m_2$ share $m_0$). Combining the two integrable right-hand-side integrands into a single integral over `cylinderMeasure d T`, negating, and substituting $\partial_t u_k = H_0(\cdot, D u_k) - F(\cdot, m_k)$ for $\mu_{d,T}$-almost every $(t, x) \in (0, T) \times \mathbb{T}^d$ yields the identity.

## Fidelity

Source: first-order `cylinderMeasure d T` formulation of Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.5, equation (1.23), printed p. 13.

The signature includes explicit integrability hypotheses (`hm₁_int`, `hm₂_int`, `hm₀_int`, `hm₁T_int`, `hm₂T_int`) and `MemLp ... ⊤` boundedness (`hDpH₀_top`) to avoid a vacuous-integral counterexample (Finding F1 in `docs/proposals/LASRY-LIONS-CLASSICAL.md`) where non-measurable densities would collapse Mathlib's totalized Bochner integral in `hFP₁, hFP₂` to `0`. Vacuity check: `hm₁_int`, `hm₂_int`, `hDpH₀_top`, and the boundedness of derivatives of `C1PeriodicTest d` guarantee that both weak-equation right-hand sides are genuinely integrable on `cylinderMeasure d T`, and therefore their negated difference—which equals the conclusion integrand $\mu_{d,T}$-almost everywhere via `hHJB₁` and `hHJB₂`—is also genuinely integrable (even though the coupling and Hamiltonian terms are not individually assumed integrable). Likewise, `hm₀_int`, `hm₁T_int`, and `hm₂T_int` ensure the boundary integrals in `hFP₁, hFP₂` are genuine Bochner integrals on `torusMeasure d`. Note that $T \in \mathbb{R}$ is not restricted to $T > 0$; when $T \le 0$, `cylinderMeasure d T` is the zero measure and the conclusion holds trivially as $0 = 0$.

**What the source prints, and what this note proves.** Equation (1.23) in Gomes, Pimentel and Voskanyan (2016), printed p. 13, is in the proof of their Theorem 1.3 and is for classical solutions $(u_1,m_1)$, $(u_2,m_2)$ of the second-order system with the quadratic Hamiltonian $H(p)=|p|^2/2$, so that the drift of the density is the actual gradient $Du_k$, and with diffusion; here the diffusion terms cancel and only the first-order case is used. This note proves a generalization that the source does not print: $H_0$ is an arbitrary time-dependent Hamiltonian; $D_pH_0$ is an independent field with no hypothesis that it is the momentum derivative of $H_0$ (for example $H_0=0$ with $D_pH_0\equiv1$, $F=0$, $u_1=u_2=0$ and $m_1=m_2=m_0=1$ satisfies every hypothesis); and $m_k$ is a real-valued $L^1$ weak solution of the continuity equation, signed, and not a probability density. The identity holds because the proof uses no relation between $H_0$ and $D_pH_0$ and no sign of $m_k$. It has no printed source in this form, and the citation above is only to the classical identity of which it is the first-order weak analogue; it is a project lemma, whose mathematics rests on the proof sketch in the Proof idea.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.TimeDependent`

**Lean:** `MFG.Uniqueness.cylinder_firstOrder_lasryLions_pairing`, in `MFG.Uniqueness.TimeDependent`

```lean
MFG.Uniqueness.cylinder_firstOrder_lasryLions_pairing {d : ℕ} {T : ℝ}
  (H₀ : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
  (DpH₀ : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → Fin d → ℝ) (F : ℝ × UnitAddTorus (Fin d) → ℝ → ℝ)
  (u₁ u₂ : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d) (m₁ m₂ : ℝ × UnitAddTorus (Fin d) → ℝ)
  (m₀ : UnitAddTorus (Fin d) → ℝ)
  (hm₁_int : MeasureTheory.Integrable m₁ (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hm₂_int : MeasureTheory.Integrable m₂ (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hm₀_int : MeasureTheory.Integrable m₀ (AnalysisBase.Domains.torusMeasure d))
  (hm₁T_int : MeasureTheory.Integrable (fun x => m₁ (T, x)) (AnalysisBase.Domains.torusMeasure d))
  (hm₂T_int : MeasureTheory.Integrable (fun x => m₂ (T, x)) (AnalysisBase.Domains.torusMeasure d))
  (hDpH₀_top :
    ∀ (u : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d) (i : Fin d),
      MeasureTheory.MemLp (fun z => DpH₀ z (fun j => u.spaceDeriv j z) i) ⊤
        (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hT_eq : ∀ (x : UnitAddTorus (Fin d)), u₁.toCylinder (T, x) = u₂.toCylinder (T, x))
  (hHJB₁ :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (x : UnitAddTorus (Fin d)),
        (-u₁.timeDeriv (t, x) + H₀ (t, x) fun i => u₁.spaceDeriv i (t, x)) = F (t, x) (m₁ (t, x)))
  (hHJB₂ :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (x : UnitAddTorus (Fin d)),
        (-u₂.timeDeriv (t, x) + H₀ (t, x) fun i => u₂.spaceDeriv i (t, x)) = F (t, x) (m₂ (t, x)))
  (hFP₁ :
    ∀ (φ : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d),
      ∫ (x : UnitAddTorus (Fin d)),
            m₁ (T, x) * φ.toCylinder (T, x) ∂AnalysisBase.Domains.torusMeasure d -
          ∫ (x : UnitAddTorus (Fin d)),
            m₀ x * φ.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d =
        ∫ (z : ℝ × UnitAddTorus (Fin d)),
          m₁ z *
            (φ.timeDeriv z -
              ∑ i,
                DpH₀ z (fun j => u₁.spaceDeriv j z) i *
                  φ.spaceDeriv i z) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)
  (hFP₂ :
    ∀ (φ : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d),
      ∫ (x : UnitAddTorus (Fin d)),
            m₂ (T, x) * φ.toCylinder (T, x) ∂AnalysisBase.Domains.torusMeasure d -
          ∫ (x : UnitAddTorus (Fin d)),
            m₀ x * φ.toCylinder (0, x) ∂AnalysisBase.Domains.torusMeasure d =
        ∫ (z : ℝ × UnitAddTorus (Fin d)),
          m₂ z *
            (φ.timeDeriv z -
              ∑ i,
                DpH₀ z (fun j => u₂.spaceDeriv j z) i *
                  φ.spaceDeriv i z) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) :
  ∫ (z : ℝ × UnitAddTorus (Fin d)),
      (F z (m₁ z) - F z (m₂ z)) * (m₁ z - m₂ z) +
        (((-H₀ z fun i => u₁.spaceDeriv i z) + H₀ z fun i => u₂.spaceDeriv i z) * (m₁ z - m₂ z) +
          ∑ i,
            (m₁ z * DpH₀ z (fun j => u₁.spaceDeriv j z) i -
                m₂ z * DpH₀ z (fun j => u₂.spaceDeriv j z) i) *
              (u₁.spaceDeriv i z -
                u₂.spaceDeriv i z)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T =
    0
```

**Proof record:** [[Cylinder-First-Order-Lasry-Lions-Pairing.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Test-Function]]
- [[Torus-Measure]]
<!-- generated:end -->

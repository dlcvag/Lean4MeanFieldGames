---
type: "theorem"
title: "Interior W^{2,p} estimate with continuous leading coefficients"
summary: "For n ≥ 3, 1 < p < ∞, Ω' ⋐ Ω and a uniformly elliptic matrix a continuous on Ω, there is C such that every u ∈ W^{2,p}(Ω) with a_{ij}∂_{ij}u + b·Du + cu = f, for bounded measurable b and c, satisfies ‖u‖_{W^{2,p}(Ω')} ≤ C(‖f‖_{L^p(Ω)} + ‖u‖_{L^p(Ω)}) (Gilbarg–Trudinger, Theorem 9.11)."
tags: ["pde", "elliptic", "sobolev-spaces", "calderon-zygmund"]
aliases: []
lean: ["PDEBase.Elliptic.interior_w2p_estimate_of_continuousOn"]
challenge: "Challenges.PDEBase.Elliptic.W2pContinuousCoefficients"
sources: ["GilTru"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 3$, $1 < p < \infty$, and let $\Omega', \Omega \subseteq \mathbb{R}^n$ be open with $\overline{\Omega'}$ compact and $\overline{\Omega'} \subseteq \Omega$. Let $a : \mathbb{R}^n \to \mathbb{R}^{n \times n}$ be continuous on $\Omega$ with $\lambda\|\xi\|^2 \le \xi^{\mathsf T} a(x)\,\xi$ for all $x \in \Omega$ and $\xi \in \mathbb{R}^n$, where $\lambda > 0$, and let $M_b, M_c \ge 0$. Then there is $C \ge 0$ such that for all $b : \mathbb{R}^n \to \mathbb{R}^n$ and $c : \mathbb{R}^n \to \mathbb{R}$, measurable on $\Omega$ with $\|b\| \le M_b$ and $|c| \le M_c$ almost everywhere in $\Omega$, every $u \in W^{2,p}(\Omega)$ ([[Sobolev-Spaces-Open-Sets]]) and $f \in L^p(\Omega)$ with
$$
\sum_{i,j=1}^n a_{ij}\,\partial_i\partial_j u + b \cdot \nabla u + c\,u = f \quad \text{almost everywhere in } \Omega
$$
satisfy, with $\|u\|_{W^{2,p}(\Omega')}$ the norm of the restriction of $u$ to $\Omega'$ ([[Sobolev-Restriction-Open-Subset]]),
$$
\|u\|_{W^{2,p}(\Omega')} \le C\bigl(\|f\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)}\bigr).
$$

## Why it matters

This is Gilbarg–Trudinger's Theorem 9.11 in the form used most often: one equation with continuous leading coefficients, where the constant may depend on the coefficients. It is the step from Calderón–Zygmund estimates for constant coefficients to strong solutions of variable-coefficient equations.

## Proof idea

Take a closed thickening $L$ of $\overline{\Omega'}$ that is compact and contained in $\Omega$. On $L$ the continuous matrix $a$ is bounded, by some $\Lambda$, and uniformly continuous, so there is a radius $R$ such that $a$ oscillates by less than $\delta\lambda$ on every ball of radius $R$ centred in $\overline{\Omega'}$, where $\delta$ is the small-oscillation threshold of the localized Calderón–Zygmund estimate (from TauCeti, through `PDEBase.Interface.HessianLp`). The estimate then follows as in [[Elliptic-Interior-W2p-Estimate-Modulus]]: cut off on finitely many such balls covering $\overline{\Omega'}$, apply the localized estimate, and absorb the gradient terms by interpolation.

## Fidelity

1. Source: D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Theorem 9.11, p. 235 (proposal `docs/proposals/ELLIPTIC-W2P.md`).
2. Differences from the source:
   - **Dimension.** The Lean requires $n \ge 3$, inherited from the Calderón–Zygmund estimate of TauCeti; the book has every $n$.
   - The book takes $u \in W^{2,p}_{\mathrm{loc}}(\Omega) \cap L^p(\Omega)$; the Lean takes $u \in W^{2,p}(\Omega)$.
   - The book assumes $|a_{ij}|, |b^i|, |c| \le \Lambda$ on $\Omega$. The Lean assumes no bound on $a$ (continuity on $\Omega$ and compactness of $\overline{\Omega'}$ suffice) and separate essential bounds $M_b, M_c$ on $b$ and $c$; $a$ need not be symmetric. Here $C$ depends on $a$ itself, and is chosen before $b$, $c$, $u$, $f$.
   - $W^{2,p}(\Omega)$, its norm and the weak derivatives are TauCeti's, through the interface layer; $\|u\|_{W^{2,p}(\Omega')}$ is the norm of the restriction of $u$ to $\Omega'$.
3. Vacuity check: satisfiable with $a = I$, $b = 0$, $c = 0$, any $u \in W^{2,p}(\Omega)$ and $f = \Delta u$; the conclusion is a genuine interior estimate. Derivatives are weak derivatives of a Sobolev function and the norms are finite; no junk value enters.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.W2pContinuousCoefficients`

**Lean:** `PDEBase.Elliptic.interior_w2p_estimate_of_continuousOn`, in `PDEBase.Elliptic.W2pContinuousCoefficients`

```lean
PDEBase.Elliptic.interior_w2p_estimate_of_continuousOn {n : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (hn : 3 ≤ n) (hp : 1 < p) (hp_top : p ≠ ⊤)
  {Omega Omega' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  (hK : IsCompact (closure ↑Omega')) (hsub : closure ↑Omega' ⊆ ↑Omega)
  {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Mb Mc : ℝ} (hlam : 0 < lam)
  (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc) (ha_cont : ContinuousOn a ↑Omega)
  (ha_ellip :
    ∀ x ∈ ↑Omega, ∀ (ξ : EuclideanSpace ℝ (Fin n)), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ.ofLp) :
  ∃ C,
    0 ≤ C ∧
      ∀ {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ},
        MeasureTheory.AEStronglyMeasurable b (MeasureTheory.volume.restrict ↑Omega) →
          MeasureTheory.AEStronglyMeasurable c (MeasureTheory.volume.restrict ↑Omega) →
            (∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂MeasureTheory.volume.restrict ↑Omega, ‖b x‖ ≤ Mb) →
              (∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂MeasureTheory.volume.restrict ↑Omega,
                  |c x| ≤ Mc) →
                ∀ (u : AnalysisBase.Sobolev.Wkp MeasureTheory.volume Omega p 2)
                  (f : ↥(MeasureTheory.Lp ℝ p (MeasureTheory.volume.restrict ↑Omega))),
                  (∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂MeasureTheory.volume.restrict ↑Omega,
                      ∑ i,
                              ∑ j,
                                a x i j *
                                  inner ℝ
                                    ((↑↑(TauCeti.Wkp.iteratedGradient 1 u) x)
                                      (EuclideanSpace.single i 1))
                                    (EuclideanSpace.single j 1) +
                            inner ℝ (b x)
                              (↑↑(TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)) x) +
                          c x * ↑↑(TauCeti.Wkp.value 2 u) x =
                        ↑↑f x) →
                    ‖(AnalysisBase.Sobolev.wkp_restrictL ⋯ 2) u‖ ≤
                      C * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖)
```

**Proof record:** [[Elliptic-Interior-W2p-Estimate-ContinuousOn.proof]]

## Lean dependencies

- [[Sobolev-Restriction-Open-Subset]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->

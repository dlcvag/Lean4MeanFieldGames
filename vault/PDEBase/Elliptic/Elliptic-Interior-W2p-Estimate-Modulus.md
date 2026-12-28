---
type: "theorem"
title: "Uniform interior W^{2,p} estimate for nondivergence elliptic equations"
summary: "For n ≥ 3, 1 < p < ∞ and Ω' ⋐ Ω, there is C, depending only on n, p, the ellipticity λ, the bound Λ of the leading coefficients, a modulus of continuity ω, the bounds of b and c and the domains, such that every u ∈ W^{2,p}(Ω) with a_{ij}∂_{ij}u + b·Du + cu = f satisfies ‖u‖_{W^{2,p}(Ω')} ≤ C(‖f‖_{L^p(Ω)} + ‖u‖_{L^p(Ω)}) (Gilbarg–Trudinger, Theorem 9.11)."
tags: ["pde", "elliptic", "sobolev-spaces", "calderon-zygmund"]
aliases: []
lean: ["PDEBase.Elliptic.interior_w2p_estimate_of_modulus"]
challenge: "Challenges.PDEBase.Elliptic.W2pContinuousCoefficients"
sources: ["GilTru"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 3$, $1 < p < \infty$, and let $\Omega' , \Omega \subseteq \mathbb{R}^n$ be open with $\overline{\Omega'}$ compact and $\overline{\Omega'} \subseteq \Omega$. Let $\lambda > 0$, $\Lambda, M_b, M_c \ge 0$, and let $\omega : \mathbb{R} \to \mathbb{R}$ satisfy $\omega(t) \to 0$ as $t \to 0^+$ (the limit over $t > 0$; no condition is placed on $\omega(0)$). Then there is $C \ge 0$ with the following property. Let $a : \mathbb{R}^n \to \mathbb{R}^{n \times n}$, $b : \mathbb{R}^n \to \mathbb{R}^n$ and $c : \mathbb{R}^n \to \mathbb{R}$ be measurable on $\Omega$ (almost everywhere strongly measurable for Lebesgue measure restricted to $\Omega$), with

1. $\lambda\|\xi\|^2 \le \xi^{\mathsf T} a(x)\,\xi$ for all $x \in \Omega$ and $\xi \in \mathbb{R}^n$;
2. $|a_{ij}(x)| \le \Lambda$ for all $x \in \Omega$ and all $i, j$;
3. $|a_{ij}(x) - a_{ij}(y)| \le \omega(|x - y|)$ for all $x \in \overline{\Omega'}$, $y \in \Omega$ and all $i, j$;
4. $\|b(x)\| \le M_b$ and $|c(x)| \le M_c$ for almost every $x \in \Omega$.

Then every $u$ in the Sobolev space $W^{2,p}(\Omega)$ ([[Sobolev-Spaces-Open-Sets]]) and $f \in L^p(\Omega)$ with
$$
\sum_{i,j=1}^n a_{ij}\,\partial_i\partial_j u + b \cdot \nabla u + c\,u = f \quad \text{almost everywhere in } \Omega,
$$
where $\partial_i\partial_j u$ and $\nabla u$ are the weak derivatives, satisfy, with $\|u\|_{W^{2,p}(\Omega')}$ the norm of the restriction of $u$ to $\Omega'$ ([[Sobolev-Restriction-Open-Subset]]),
$$
\|u\|_{W^{2,p}(\Omega')} \le C\bigl(\|f\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)}\bigr).
$$

## Why it matters

It is the basic $L^p$ regularity estimate for strong solutions of nondivergence elliptic equations: the second derivatives are controlled in $L^p$ inside the domain by the data and the solution. The uniformity of $C$ over all coefficients with the same bounds and modulus of continuity is what compactness and continuity-method arguments need. The version for one continuous coefficient is [[Elliptic-Interior-W2p-Estimate-ContinuousOn]].

## Proof idea

Freeze the coefficients: near each point $x_0 \in \overline{\Omega'}$, on a ball of radius $r$ with $\omega(r)$ small, $a$ is a small perturbation of the constant matrix $a(x_0)$. The Calderón–Zygmund estimate for constant coefficients and its small-oscillation version (from TauCeti, through `PDEBase.Interface.HessianLp`), applied to $\zeta u$ for a cutoff $\zeta$, bounds $\|\zeta D^2 u\|_{L^p}$ by $\|\zeta f\|_{L^p}$, the lower-order terms and $\|u\|_{W^{1,p}}$ on the ball. Finitely many balls cover the compact set $\overline{\Omega'}$; their number depends only on $\omega$ and the domains. The gradient terms are absorbed by the interpolation inequality $\|\nabla v\|_{L^p} \le \varepsilon\|D^2 v\|_{L^p} + C_\varepsilon\|v\|_{L^p}$ (Gilbarg–Trudinger, Theorem 7.28, through `AnalysisBase.Interface.Sobolev.Interpolation`).

## Fidelity

1. Source: D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Theorem 9.11, p. 235 (proposal `docs/proposals/ELLIPTIC-W2P.md`).
2. Differences from the source:
   - **Dimension.** The Lean requires $n \ge 3$, inherited from the Newtonian-kernel representation of the Calderón–Zygmund estimate in TauCeti; the book has every $n \ge 2$ (and $n = 1$ is elementary).
   - The book takes $u \in W^{2,p}_{\mathrm{loc}}(\Omega) \cap L^p(\Omega)$; the Lean takes $u \in W^{2,p}(\Omega)$, a stronger hypothesis.
   - The book takes $a_{ij} \in C^0(\Omega)$, $b^i, c \in L^\infty(\Omega)$ with $|a_{ij}|, |b^i|, |c| \le \Lambda$, and a constant depending on $n, p, \lambda, \Lambda, \Omega', \Omega$ and the moduli of continuity of the $a_{ij}$ on $\Omega'$. The Lean states this dependence explicitly by choosing $C$ before $a, b, c, u, f$: the modulus $\omega$ is required only for $x \in \overline{\Omega'}$, $y \in \Omega$, $a$ need only be measurable (not continuous elsewhere), and $b, c$ have separate bounds $M_b, M_c$.
   - The limit $\omega(t) \to 0$ as $t \to 0^+$ is the punctured right limit (Lean: `nhdsWithin 0 (Set.Ioi 0)`); no value $\omega(0)$ is prescribed. Hypothesis 3 with $x = y$ only forces $\omega(0) \ge 0$, and the proof treats $x = y$ directly.
   - The matrix $a$ is not assumed symmetric; ellipticity is the lower bound on the quadratic form $\xi^{\mathsf T}a\,\xi$. The book's operator has symmetric $a_{ij}$ by convention; a nonsymmetric $a$ can be replaced by its symmetric part without changing the equation, so this is a harmless generalization.
   - $W^{2,p}(\Omega)$, its norm and the weak derivatives are TauCeti's, reached through the interface layer ([[Sobolev-Spaces-Open-Sets]]); $\|u\|_{W^{2,p}(\Omega')}$ is the norm of the restriction of $u$ to $\Omega'$, and $\|u\|_{L^p(\Omega)}$ the $L^p$ norm of its value.
3. Vacuity check: the hypotheses are satisfiable, for example $a = I$ (so $\lambda = \Lambda = 1$ and $\omega = 0$), $b = 0$, $c = 0$, any $u \in W^{2,p}(\Omega)$ and $f = \Delta u$; the conclusion is then the interior estimate for the Laplacian, which is not trivial. All derivatives are weak derivatives of a Sobolev function, which exist by membership in $W^{2,p}$, and the norms are finite; nothing depends on a junk value. $C$ is chosen before the coefficients and the solution.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.W2pContinuousCoefficients`

**Lean:** `PDEBase.Elliptic.interior_w2p_estimate_of_modulus`, in `PDEBase.Elliptic.W2pContinuousCoefficients`

```lean
PDEBase.Elliptic.interior_w2p_estimate_of_modulus {n : ℕ} {p : ENNReal} [Fact (1 ≤ p)] (hn : 3 ≤ n)
  (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega Omega' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  (hK : IsCompact (closure ↑Omega')) (hsub : closure ↑Omega' ⊆ ↑Omega) {lam Lam Mb Mc : ℝ}
  (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc) {modCont : ℝ → ℝ}
  (hmod : Filter.Tendsto modCont (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
  ∃ C,
    0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ},
        MeasureTheory.AEStronglyMeasurable a (MeasureTheory.volume.restrict ↑Omega) →
          MeasureTheory.AEStronglyMeasurable b (MeasureTheory.volume.restrict ↑Omega) →
            MeasureTheory.AEStronglyMeasurable c (MeasureTheory.volume.restrict ↑Omega) →
              (∀ x ∈ ↑Omega,
                  ∀ (ξ : EuclideanSpace ℝ (Fin n)), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ.ofLp) →
                (∀ x ∈ ↑Omega, ∀ (i j : Fin n), |a x i j| ≤ Lam) →
                  (∀ x ∈ closure ↑Omega',
                      ∀ y ∈ ↑Omega, ∀ (i j : Fin n), |a x i j - a y i j| ≤ modCont (dist x y)) →
                    (∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂MeasureTheory.volume.restrict ↑Omega,
                        ‖b x‖ ≤ Mb) →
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
                                      (↑↑(TauCeti.Wkp.iteratedGradient 0
                                              (TauCeti.Wkp.lowerOrder 1 u))
                                        x) +
                                  c x * ↑↑(TauCeti.Wkp.value 2 u) x =
                                ↑↑f x) →
                            ‖(AnalysisBase.Sobolev.wkp_restrictL ⋯ 2) u‖ ≤
                              C * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖)
```

**Proof record:** [[Elliptic-Interior-W2p-Estimate-Modulus.proof]]

## Lean dependencies

- [[Sobolev-Restriction-Open-Subset]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->

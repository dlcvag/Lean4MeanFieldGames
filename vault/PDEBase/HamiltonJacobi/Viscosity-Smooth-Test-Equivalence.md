---
type: "theorem"
title: "Equivalence of C¹ and smooth test functions for viscosity solutions"
summary: "For open I and continuous u and H on I × ℝ^d, testing viscosity subsolutions, supersolutions, and solutions against globally C¹ test functions is equivalent to testing against C^∞(I × ℝ^d) functions."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isViscositySubsolution_iff_contDiffOn_infty", "PDEBase.HamiltonJacobi.isViscositySupersolution_iff_contDiffOn_infty", "PDEBase.HamiltonJacobi.isViscositySolution_iff_contDiffOn_infty"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscositySmoothTest"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $I \subseteq \mathbb{R}$ be open, let $H : \mathbb{R} \to \mathbb{R}^d \to (\mathbb{R}^d)^* \to \mathbb{R}$ be continuous on $I \times \mathbb{R}^d \times (\mathbb{R}^d)^*$, and let $u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be continuous on $I \times \mathbb{R}^d$.
1. $u$ is a [[Viscosity-Subsolution|viscosity subsolution]] on $I \times \mathbb{R}^d$ if and only if for every $\varphi \in C^\infty(I \times \mathbb{R}^d)$ and every $(t_0, x_0) \in I \times \mathbb{R}^d$ at which $u - \varphi$ has a local maximum relative to $I \times \mathbb{R}^d$,
   $$
   D\varphi(t_0, x_0)(1, 0) + H\bigl(t_0, x_0, D_x \varphi(t_0, x_0)\bigr) \le 0.
   $$
2. $u$ is a [[Viscosity-Supersolution|viscosity supersolution]] on $I \times \mathbb{R}^d$ if and only if for every $\varphi \in C^\infty(I \times \mathbb{R}^d)$ and every $(t_0, x_0) \in I \times \mathbb{R}^d$ at which $u - \varphi$ has a local minimum relative to $I \times \mathbb{R}^d$,
   $$
   D\varphi(t_0, x_0)(1, 0) + H\bigl(t_0, x_0, D_x \varphi(t_0, x_0)\bigr) \ge 0.
   $$
3. $u$ is a [[Viscosity-Solution|viscosity solution]] on $I \times \mathbb{R}^d$ if and only if both smooth test-function conditions in (1) and (2) hold.

## Why it matters

Evans defines viscosity solutions using $C^\infty$ test functions on the open domain, whereas many proofs (including [[Touching-By-C1-Function]] and [[Viscosity-Solution-Consistency]]) construct $C^1$ touching functions. This equivalence bridges the two conventions rigorously.

## Proof idea

For the forward direction (globally $C^1$ implies $C^\infty(I \times \mathbb{R}^d)$), multiply a $C^\infty(I \times \mathbb{R}^d)$ test function $\varphi$ by a smooth compactly supported cutoff equal to $1$ near $(t_0, x_0)$ to obtain a globally $C^1$ function agreeing with $\varphi$ on a neighborhood of $(t_0, x_0)$. For the converse (smooth implies $C^1$), given $\varphi \in C^1(\mathbb{R} \times \mathbb{R}^d)$ with a local maximum of $u - \varphi$ at $(t_0, x_0)$, add a small quadratic term $\lVert p - p_0 \rVert^2$ to make the maximum strict, mollify $\varphi$ by smooth approximations $\varphi_\varepsilon \in C^\infty$ converging in $C^1_{\mathrm{loc}}$, extract local maximizers $p_\varepsilon \to p_0$ of $u - \varphi_\varepsilon$, apply the smooth subsolution inequality at $p_\varepsilon$, and pass to the limit $\varepsilon \to 0^+$ using continuity of $H$ and $D\varphi$. The supersolution case follows analogously, and the solution case combines both.

## Fidelity

This formalizes the equivalence between Evans (2010), §10.1.1, conditions (16)–(17) (printed pp. 582–583) and $C^1$ test functions, proved as Step 2 of Theorem 1 in §10.1.2 (printed pp. 585–586). Lean states the equivalence as a standalone theorem for open $I \subseteq \mathbb{R}$, time-dependent continuous $H$, and continuous $u$ on $I \times \mathbb{R}^d$.

Vacuity check: the hypotheses are satisfiable (e.g., $I = (0, 1)$, $H \equiv 0$, $u \equiv 0$). Because $I$ is open, $I \times \mathbb{R}^d$ is open in $\mathbb{R} \times \mathbb{R}^d$, so `ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ)` implies `ContDiffAt ℝ ∞ φ (t₀, x₀)` and `fderiv ℝ φ (t₀, x₀)` is a genuine classical Fréchet derivative at every $(t_0, x_0) \in I \times \mathbb{R}^d$. No integrals or divisions appear.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscositySmoothTest`

**Lean:** `PDEBase.HamiltonJacobi.isViscositySubsolution_iff_contDiffOn_infty`, in `PDEBase.HamiltonJacobi.ViscosityBasics`

```lean
PDEBase.HamiltonJacobi.isViscositySubsolution_iff_contDiffOn_infty {d : ℕ} {I : Set ℝ}
  (hI : IsOpen I) {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  (hH : ContinuousOn (fun q => H q.1 q.2.1 q.2.2) (I ×ˢ Set.univ ×ˢ Set.univ))
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContinuousOn u (I ×ˢ Set.univ)) :
  PDEBase.HamiltonJacobi.IsViscositySubsolution I H u ↔
    ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiffOn ℝ (↑⊤) φ (I ×ˢ Set.univ) →
        ∀ t₀ ∈ I,
          ∀ (x₀ : EuclideanSpace ℝ (Fin d)),
            IsLocalMaxOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
              (fderiv ℝ φ (t₀, x₀)) (1, 0) +
                  H t₀ x₀
                    (fderiv ℝ φ (t₀, x₀) ∘SL
                      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) ≤
                0
```

**Proof record:** [[Viscosity-Smooth-Test-Equivalence.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->

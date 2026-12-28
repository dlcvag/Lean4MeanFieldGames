---
type: "theorem"
title: "Strict-touching form of the time-dependent viscosity definition"
summary: "On an open time set, testing a function with C1 functions at non-strict local extrema is equivalent to testing with C1 functions that equal it at the point and have a strict local extremum there, as in Tran's definition of viscosity solutions of the Cauchy problem."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isViscositySubsolution_iff_strictLocalMax", "PDEBase.HamiltonJacobi.isViscositySupersolution_iff_strictLocalMin", "PDEBase.HamiltonJacobi.isViscositySolution_iff_strictLocal"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscosityStrictTest"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $I \subseteq \mathbb{R}$ be open, $H : \mathbb{R} \times \mathbb{R}^d \times (\mathbb{R}^d)^* \to \mathbb{R}$, and $u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$. Then $u$ is a [[Viscosity-Subsolution]] on $I \times \mathbb{R}^d$ if and only if for every $C^1$ function $\varphi$ on $\mathbb{R} \times \mathbb{R}^d$ and every $(t_0, x_0) \in I \times \mathbb{R}^d$ such that $u(t_0, x_0) = \varphi(t_0, x_0)$ and $u - \varphi$ has a strict local maximum at $(t_0, x_0)$,
$$\partial_t \varphi(t_0, x_0) + H(t_0, x_0, D_x \varphi(t_0, x_0)) \le 0.$$
Dually, $u$ is a [[Viscosity-Supersolution]] if and only if the same holds with a strict local minimum and the inequality $\ge 0$; and $u$ is a [[Viscosity-Solution]] if and only if both hold.

## Why it matters

The library defines viscosity solutions with non-strict local extrema and no normalisation $u = \varphi$ at the point (following Evans), and Tran's Definition 1.5 uses strict extrema and the normalisation. This is the bridge, so results proved for the library's definition apply to Tran's.

## Proof idea

A strict local extremum is in particular a local one, which gives one direction. Conversely, given a non-strict local maximum of $u - \varphi$ at $(t_0, x_0)$, replace $\varphi$ by $\psi = \varphi + c + (t - t_0)^2 + \|x - x_0\|^2$ with $c = u(t_0, x_0) - \varphi(t_0, x_0)$: it equals $u$ at the point, makes the maximum strict, and has the same derivative at $(t_0, x_0)$, because the added quadratic has zero derivative there. The minimum case subtracts the quadratic.

## Fidelity

1. Tran (2021), Definition 1.5 and Remark 1.6, `chapter1-HJ.tex`, lines 316–344. The book's definition is the Cauchy-problem definition on $\mathbb{R}^n \times [0, T)$.
2. How the library's definition corresponds to the book's, and the differences:
   - The book prints $H(Du(x_0, t_0))$ in the test inequality, where the gradient of the test function is meant (finding `TRAN-DEF-TEST-GRADIENT` in `paper_registry/Tran2021.toml`, misprint row 1). The Lean uses the gradient of the test function.
   - The book's Hamiltonian is autonomous, $H(p)$ (or $H(x, p)$ later); the library's is $H(t, x, p)$ on an open time set $I$, and the book's case is `fun _ _ p => H p` (or `fun _ x p => H x p`) with $I = (0, T)$. The spatial gradient is the continuous linear functional `fderiv ... comp inr`, and the time derivative is `fderiv ... (1, 0)`.
   - The book requires $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T))$ and the initial inequalities $u(\cdot, 0) \le u_0$, $u(\cdot, 0) \ge u_0$; the library's predicates contain neither, and they are separate hypotheses in each theorem.
   - The book's test functions are in $C^1(\mathbb{R}^n \times (0, T))$; the Lean's are $C^1$ on all of $\mathbb{R} \times \mathbb{R}^d$. These give the same notion for the library's definition on open $I$ (a $C^1$ function on the open set can be cut off to a global one near the point, as in [[Viscosity-Smooth-Test-Equivalence]] for the smooth version), but that restriction to $C^1(I \times \mathbb{R}^d)$ is not formalized here.
   - "Strict max at $(x_0, t_0)$" is read as a strict local maximum, `∀ᶠ p in 𝓝[≠] (t₀, x₀), u p - φ p < u (t₀, x₀) - φ (t₀, x₀)`. A reading with a strict global maximum over $\mathbb{R}^n \times (0, T)$ gives the same notion by a localization argument, which is not formalized here.
   - The normalisation $u = \varphi$ at the point (which Remark 1.6 says may be dropped) is in the Lean statement as a hypothesis; the library's definition has none.
3. Vacuity check: the equivalence holds for every $u$ and $H$, with no side conditions except $I$ open. A function $u$ that is a viscosity solution has no strict-touching test functions at points where $u$ is not touched, which does not matter since the statement quantifies over all test functions. Derivatives are those of $C^1$ functions, so `fderiv` is the true derivative.
4. Misprints: misprint row 1 (`TRAN-DEF-TEST-GRADIENT`), already recorded; the reading used is the gradient of the test function.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscosityStrictTest`

**Lean:** `PDEBase.HamiltonJacobi.isViscositySubsolution_iff_strictLocalMax`, in `PDEBase.HamiltonJacobi.ViscosityStrictTest`

```lean
PDEBase.HamiltonJacobi.isViscositySubsolution_iff_strictLocalMax {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
  {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
  PDEBase.HamiltonJacobi.IsViscositySubsolution I H u ↔
    ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ 1 φ →
        ∀ t₀ ∈ I,
          ∀ (x₀ : EuclideanSpace ℝ (Fin d)),
            u (t₀, x₀) = φ (t₀, x₀) →
              (∀ᶠ (p : ℝ × EuclideanSpace ℝ (Fin d)) in nhdsWithin (t₀, x₀) {(t₀, x₀)}ᶜ,
                  u p - φ p < u (t₀, x₀) - φ (t₀, x₀)) →
                (fderiv ℝ φ (t₀, x₀)) (1, 0) +
                    H t₀ x₀
                      (fderiv ℝ φ (t₀, x₀) ∘SL
                        ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) ≤
                  0
```

**Proof record:** [[Viscosity-Strict-Test-Equivalence.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->

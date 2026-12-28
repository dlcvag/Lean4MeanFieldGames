# Report: `GPV-BOCHNER-HOPF-COLE`

## 1. Summary of Results Stated and Proved

Source: D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), printed pages = PDF pages (offset `0`).

### `lean/PDEBase/HamiltonJacobi/BochnerIdentity.lean` (`PDEBase.HamiltonJacobi`)
1. `hasFDerivAt_norm_gradient_sq` (Lemma 3.10 proof, Section 3.3, printed pp. 25–26): For `u : EuclideanSpace ℝ (Fin d) → ℝ` with `ContDiffAt ℝ 2 u x`, `y ↦ ‖gradient u y‖ ^ 2` has Fréchet derivative `(2 : ℝ) • fderiv ℝ (fderiv ℝ u) x (gradient u x)` at `x`.
2. `laplacian_norm_gradient_sq` (Lemma 3.10 / Section 3.3, eq. (3.19), printed pp. 25–26): Pointwise Bochner identity on `EuclideanSpace ℝ (Fin d)` for `ContDiffAt ℝ 3 u x`:
   $$\Delta(\|\nabla u\|^2)(x) = 2 \sum_{i, j = 1}^d (\partial_i \partial_j u(x))^2 + 2 \langle \nabla u(x), \nabla(\Delta u)(x) \rangle.$$
3. `bernstein_identity_stationary_hj` (Section 3.3, eq. (3.19), printed p. 26): Pointwise Bernstein identity for local $C^3$ solutions of the stationary quadratic Hamilton–Jacobi equation $-\Delta u + \frac{1}{2}\|\nabla u\|^2 + V = \overline{H}$ near $x$ when `HasGradientAt V dV x`.

### `lean/PDEBase/HamiltonJacobi/HopfCole.lean` (`PDEBase.HamiltonJacobi`)
4. `laplacian_neg_log` (Theorem 5.14 proof, Section 5.5, printed p. 58): For `w : EuclideanSpace ℝ (Fin d) → ℝ` with `0 < w x` and `ContDiffAt ℝ 2 w x`, `y ↦ -Real.log (w y)` has gradient `-(w x)⁻¹ • gradient w x` at `x` and Laplacian `-Δ w x / w x + ‖gradient (fun y => -Real.log (w y)) x‖ ^ 2`.
5. `hopf_cole_iff` (Theorem 5.14, Section 5.5, printed p. 58): Direct pointwise equivalence at `(x, t)` for `u = -Real.log ∘ w` with `0 < w (x, t)`, `ContDiffAt ℝ 2 (fun y => w (y, t)) x`, and `HasDerivAt (fun s => w (x, s)) wt t`: `u` has time derivative `-wt / w (x, t)` at `t` and solves `ut + ‖∇_x u‖ ^ 2 + ⟪b, ∇_x u⟫ + c = Δ_x u` at `(x, t)` if and only if `w` solves `wt + ⟪b, ∇_x w⟫ - c * w (x, t) = Δ_x w` at `(x, t)`.
6. `hopf_cole_fokker_planck_iff` (Theorem 5.14, Section 5.5, printed p. 58): Pointwise equivalence for the book's time-reversed transformation `w(y, τ) := -Real.log (m (y, T - τ))` with `0 < m (x, T - t)`: `w` has time derivative `ms / m (x, T - t)` at `t` and solves `-w_t + ‖∇_x w‖ ^ 2 + ⟪b, ∇_x w⟫ - div_x b = Δ_x w` at `(x, t)` if and only if `m` solves the Fokker–Planck equation `m_s + div_x (m • b) = Δ_x m` at `(x, T - t)`.

All six exact signatures in `docs/proposals/GPV-BOCHNER-HOPF-COLE.md` match the compiled declarations verbatim.

## 2. Existing Coverage in Mathlib and `lean/`

- **Mathlib:** Provides `InnerProductSpace.instLaplacian` (`Δ`, `Mathlib.Analysis.InnerProductSpace.Laplacian`), `gradient` / `HasGradientAt` (`Mathlib.Analysis.Calculus.Gradient.Basic`), symmetry of second Fréchet derivatives (`ContDiffAt.isSymmSndFDerivAt`, `Mathlib.Analysis.Calculus.FDeriv.Symmetric`), and logarithmic derivatives (`HasDerivAt.log`, `HasFDerivAt.log`, `Mathlib.Analysis.SpecialFunctions.Log.Deriv`), but neither Bochner's identity for `‖∇u‖^2` nor the Hopf–Cole PDE equivalence.
- **`lean/`:** `PDEBase.HamiltonJacobi.HopfLax` covers the first-order Hopf–Lax semigroup and Lipschitz properties; neither Bochner's identity nor the Hopf–Cole transformation was present.

## 3. Omissions

None.

## 4. New Public Definitions Requiring Owner Approval

None. Every theorem is stated directly in terms of existing Mathlib primitives (`Δ`, `gradient`, `fderiv`, `HasDerivAt`, `HasFDerivAt`, `HasGradientAt`, `ContDiffAt`, `Real.log`, `EuclideanSpace.single`).

## 5. Notes and Source Observations

- **Label placement in Section 3.3 (pp. 25–26):** In the book, Lemma 3.10 states two torus integral estimates whose proof begins with $v = |Du|^2$ and $Dv = 2 D^2 u \, Du$, while the second-order Bochner and Bernstein identities for $\Delta v$ appear immediately afterward in equation (3.19) of the proof of Theorem 3.11 (printed p. 26); the inventory entry for Lemma 3.10 groups them together, and we include `hasFDerivAt_norm_gradient_sq`, `laplacian_norm_gradient_sq`, and `bernstein_identity_stationary_hj` so all three local differential identities are available.
- **Terminal-value typo in Theorem 5.14 (p. 58):** In the displayed terminal-value problem on printed p. 58, $w(x, t) = -\ln m(x, T - t)$ with $m(x, 0) = m_0(x)$ gives $w(x, T) = -\ln m_0(x)$ rather than the printed $w(x, T) = \ln m_0(x)$; the PDE identity itself has the consistent signs proved in `hopf_cole_fokker_planck_iff`.

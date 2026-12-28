# Report: TRAN-HBAR-CONVEX

## Summary

Formalized Section 4.4 of H. V. Tran, *Hamilton-Jacobi Equations: Theory and Applications*
(`chapter-periodic.tex`): for `H` with `IsPeriodicCoerciveHamiltonian H` and `p ↦ H(y, p)` convex,
the inf-max formula (Theorem 4.13), convexity of `H̄` (Theorem 4.14), Corollary 4.15, evenness
(Theorem 4.18) and Lemma 4.21. Everything asked is stated and proved, without `sorry`.

Files: `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean`,
`docs/proposals/TRAN-HBAR-CONVEX.md`, `delegated/TRAN-HBAR-CONVEX/REPORT.md`.

## What was stated and proved (namespace `PDEBase.HamiltonJacobi`)

* `IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_le_of_contDiff`: the `≤` half of 4.13 (no
  convexity), through `isLeast_effectiveHamiltonian` (Theorem 4.11).
* `IsPeriodicCoerciveHamiltonian.exists_smooth_periodic_subsolution`: the mollification step of
  4.13 (a Lipschitz periodic `v` with `H(y, p + Dv) ≤ c` a.e. has a smooth periodic `w` with
  `H(y, p + Dw) ≤ c + ε` everywhere), by `convexOn_map_gradient_mollify_modulus_le`.
  `exists_smooth_periodic_effective` applies it to the Lipschitz cell solution.
* `isGLB_effectiveHamiltonian` (4.13): `IsGLB` of the set of `c` with a `C¹` periodic `φ`,
  `∀ y, H y (p + ∇φ y) ≤ c`. `effectiveHamiltonian_eq_iInf_iSup` (4.13): `H̄ p = ⨅ φ, ⨆ y, ...`
  over `C¹` periodic `φ`, with each `⨆` over a bounded set (proved), so it is the maximum.
* `convexOn_effectiveHamiltonian` (4.14): `ConvexOn ℝ univ H̄`.
* `isLeast_effectiveHamiltonian_ae` (4.15): `IsLeast` of the set of `c` with a Lipschitz periodic `v`,
  `∀ᵐ y, H y (p + ∇v y) ≤ c`, via `isStaticViscositySubsolution_iff_ae_of_convex` and 4.11.
* `effectiveHamiltonian_neg` (4.18): `H̄(-p) = H̄(p)` for convex `H` even in `p`.
* `isPeriodicCoerciveHamiltonian_half_sq_sub` and `effectiveHamiltonian_half_sq_sub` (4.21):
  `H̄ 0 = 0` and `0 ≤ H̄ p` for `H = ½|p|² - V`, `0 ≤ V`, `V y₀ = 0`.

Verification: `lean` on the file through the build slot (no warnings), and `#print axioms` on each
of the eight public theorems in a temporary copy (since deleted): only `propext`,
`Classical.choice`, `Quot.sound`. A last edit after that run only broke one over-long line.

## What Mathlib or the library already had

Theorem 4.11, the cell problem, Theorem 2.32 and the mollification lemmas were used as they are.
Nothing in Mathlib states these results. The cube/boundedness lemmas and the Lipschitz-gradient
facts are private in other files and were restated privately (`bounded_H`, `cube`, and the
`gradient` identification), as the task allowed. The private part of the proof of
`isStaticViscositySubsolution_iff_ae_of_convex` (the smooth classical subsolutions `u_k`) is not
exposed, so the mollification was redone in `exists_smooth_periodic_subsolution`; it follows the
same argument and also shows the mollifier is periodic.

## What is left

Nothing in scope. Corollary 4.19 (quasiconvex) is not asked and not done.

## New definitions needing owner approval

None (only theorems and private helpers).

## Where the Lean differs from the book

* The inf-max formula is stated with `IsGLB` of the set of upper bounds, and separately with
  `⨅`/`⨆`; the book's `inf max` is the same number. Corollary 4.15 uses `IsLeast` (the book says
  `inf`; it is attained, as the book's proof shows).
* Theorem 4.14: `ConvexOn` with weights `a, b`, rather than the midpoint inequality; same proof.
* Theorem 4.18: only evenness is stated (convexity is 4.14). Convexity of `H` is a hypothesis, as
  in the book's section.
* Lemma 4.21: the book picks differentiability points `y_k → y₀`; here the a.e. inequality
  from Corollary 4.15 is used at a point of each ball around `y₀` (balls have positive measure).
  `min V = 0` is `0 ≤ V` with `V y₀ = 0`; the book's statement `min H̄ = 0` is `H̄ 0 = 0 ∧ 0 ≤ H̄`.
* The book's use of `C¹(𝕋ⁿ)` is `ContDiff ℝ 1` and `IsPeriodic` on `ℝⁿ`.

## Misprints

None new. (The book writes "inf-sup" for the inf-max formula in the theorem's label and the first
line of the proof of 4.13; it is only a name, the formula is inf-max.)

## Doubts

None about the statements. The mollification radius is chosen from the uniform modulus of `H` in `y`
on `ℝⁿ × B̄(0, K + ‖p‖)`, which exists by periodicity; I did not need the book's `ω(ε)` as a named
function.

# Report: `HOPF-LAX-SOLUTION`

## 1. What Was Stated and Proved

In `lean/PDEBase/HamiltonJacobi/HopfLaxSolution.lean` (`namespace PDEBase.HamiltonJacobi`), with matching proposals and character-for-character signatures in `docs/proposals/HOPF-LAX-SOLUTION.md`, both target theorems from L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.2 (printed pp. 127–128; PDF pp. 143–144, offset $+16$) were stated and proved with zero `sorry`s and standard axioms only:

1. **Evans §3.3.2, Theorem 5 (`hopfLax_solves_hamiltonJacobi`, proposed note `Hopf-Lax-Solves-Hamilton-Jacobi`, printed p. 127)**:
   For $H : \mathbb{R}^n \to \mathbb{R}$ convex (`ConvexOn ℝ univ H`) and superlinear (`Superlinear H`), its Legendre transform $L(q) = (\mathrm{conjugate}\,(w \mapsto (H(w) : \mathrm{EReal}))\,(\mathrm{innerSL}\,\mathbb{R}\,q)).\mathrm{toReal}$, and $K$-Lipschitz initial datum $g : \mathbb{R}^n \to \mathbb{R}$, if $t > 0$ and the Hopf–Lax function $(x', t') \mapsto \mathrm{hopfLax}\,L\,g\,x'\,t'$ is Fréchet differentiable at $(x, t)$ with derivative `(innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)` (`HasFDerivAt`), then `ut + H p = 0`.
2. **Evans §3.3.2, Theorem 6 (`hopfLax_ae_solution`, proposed note `Hopf-Lax-Ae-Solution`, printed p. 128)**:
   Under the same hypotheses on $H$ and $g$, with $L = H^*$:
   - `(x, t) ↦ hopfLax L g x t` is Lipschitz continuous on `{z | 0 ≤ z.2}` ($\mathbb{R}^n \times [0, \infty)$),
   - for Lebesgue-almost-every `z` with `0 < z.2`, there exist `p : EuclideanSpace ℝ (Fin n)` and `ut : ℝ` such that `HasFDerivAt` holds at `z` with derivative `(innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)` and `ut + H p = 0`, and
   - `hopfLax L g x 0 = g x` for all `x : EuclideanSpace ℝ (Fin n)`.

Supporting lemmas proved in `HopfLaxSolution.lean` along the way:
- **Finite-dimensional Hamiltonian–Lagrangian convex duality (Evans §3.3.2, Theorem 3, p. 121)**: `exists_conjugate_maximizer`, `conjugate_coe_toReal_of_superlinear`, `convexOn_conjugate_of_superlinear`, `superlinear_conjugate`, and `biconjugate_eq_of_superlinear`.
- **Attainment of the Hopf–Lax minimum (Evans §3.3.2, Theorem 4 exercise, p. 124)**: `hopfLaxInf_attained` (needed in Step 2 of Theorem 5, where the minimizer $z$ at $(x, t)$ must not depend on the step size $h \to 0^+$).
- **Lagrangian-parameterized form of Theorem 5**: `hopfLax_hasFDerivAt_conjugate`, giving `conjugate (fun v => (L v : EReal)) (innerSL ℝ p) = ((-ut : ℝ) : EReal)` directly from convex superlinear $L$.

## 2. What Mathlib and the Library Already Had

- **`lean/PDEBase/HamiltonJacobi/HopfLax.lean`**: Defined `hopfLaxInf`, `hopfLax`, and `Superlinear`, and proved `Superlinear.exists_bound`, `exists_const`, `lipschitzWith_hopfLaxInf`, `hopfLaxInf_semigroup` (Evans §3.3.2, Lemma 1), `hopfLax_lipschitzOn`, and `hopfLax_zero` (Evans §3.3.2, Lemma 2). Neither Theorem 5 nor Theorem 6 (nor attainment of `hopfLaxInf`) was in `HopfLax.lean`.
- **`lean/AnalysisBase/Convex/`**: `AnalysisBase.Spec.Convex.Basic` defines `conjugate`; `Conjugate.lean` proves `conjugate_convex`; `Biconjugation.lean` proves `fenchel_moreau`. (`ConjugateOptimizer.lean` treats power-coercive $C^{-1}\|x\|^r - C$ bounds rather than general `Superlinear`, so we proved the compact-maximization and superlinearity bridges for `Superlinear` directly on top of `conjugate_convex` and `fenchel_moreau`.)
- **Mathlib (`Mathlib.Analysis.Calculus.Rademacher`)**: `LipschitzOnWith.ae_differentiableWithinAt_of_mem` provides Rademacher's theorem on finite-dimensional real normed spaces with respect to any additive Haar measure (instantiated on `EuclideanSpace ℝ (Fin n) × ℝ` via `Measure.prod.instIsAddHaarMeasure volume volume`). Neither Hopf–Lax nor Hamilton–Jacobi PDE results existed in Mathlib.

## 3. What Is Left

Nothing from this task is left unproved: both Section 3.3 Theorem 5 and Section 3.3 Theorem 6 are stated and proved in full.

## 4. New Definitions

**None.** No new public `def`, `structure`, or `abbrev` was introduced; the statements use existing `hopfLax`, `Superlinear`, and `AnalysisBase.Convex.conjugate`. (Note from `EASY-6`: `hopfLaxInf`, `hopfLax`, and `Superlinear` in `lean/PDEBase/HamiltonJacobi/HopfLax.lean` will themselves be placed in `Spec/` when `HopfLax` and `HopfLaxSolution` are promoted to challenges.)

## 5. Design Choices and Potential Review Points

- **Omitting smoothness of $H$**: On p. 123 Evans recalls heuristically from §3.3.1 that $H$ is smooth alongside (19) (convexity and superlinearity), whereas §3.3.2a (Theorem 3) and the proofs of Lemmas 1–2 and Theorems 5–6 never differentiate $H$ or $L$. Omitting smoothness gives the standard convex-analysis generality and matches `HopfLax.lean`.
- **Starting from $H$ (with $L = H^*$) vs. starting from $L$ (with $H = L^*$)**: Both main theorems are parameterized by the PDE's Hamiltonian $H$ (`ConvexOn ℝ univ H`, `Superlinear H`) with $L(q) = (H^*(q)).\mathrm{toReal}$, matching Evans §3.3.2b (18)–(21) and exercising both `Conjugate.lean` and `Biconjugation.lean`. The Lagrangian-parameterized core theorem `hopfLax_hasFDerivAt_conjugate` is also exposed publicly in `HopfLaxSolution.lean` if downstream callers work directly from $L$.
- **Expressing $(Du, u_t)$ without bare `fderiv`**: Every continuous linear map `(EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ` is uniquely `(innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)` for `(p, ut) ∈ ℝⁿ × ℝ` via Riesz representation on `EuclideanSpace ℝ (Fin n)`. Using this in `HasFDerivAt` avoids bare `fderiv` and any dual-to-primal conversion inside `ut + H p = 0`.

# BREZIS-EASY-3 report

Proved (no `sorry`, no `axiom`; `import Mathlib` only; each file compiles with `lake env lean`
without errors or warnings; `#print axioms` on scratch copies shows only `propext`,
`Classical.choice`, `Quot.sound`):

| Brezis | Declaration | File |
|---|---|---|
| Prop 11.33 (23) | `exists_inverse_norm_le_of_infDist_pos` (def `numericalRange`) | NumericalRange |
| Prop 11.33 `σ ⊂ closure W` | `not_bijective_subset_closure_numericalRange`, `spectrum_subset_closure_numericalRange` | NumericalRange |
| Prop 11.36 | `exists_countable_hilbertBasis_eigenvectors`, and without separability `exists_hilbertBasis_eigenvectors_of_isCompactOperator_of_normal` | CompactNormal |

`SpectrumBasics.lean` was not changed.

## Left out
Convexity of `W(T)` in Prop 11.33 (Toeplitz-Hausdorff): not attempted beyond planning; the
standard proof (affine normalization to `0, 1 ∈ W`, then an intermediate-value argument on a
two-dimensional subspace) was judged to exceed about 250 lines. Missing step: the reduction to
unit vectors `f, g` with `⟪f,Tf⟫ = 0`, `⟪g,Tg⟫ = 1` and the continuity argument on the
combinations `f + e^{iθ} s g`.

## Differences from the book
- Prop 11.33: no difference. The book states `σ(T) ⊂ closure W(T)` and (23) for
  `λ ∉ closure W(T)`; the Lean writes the second hypothesis as `dist(λ, W(T)) > 0`. (An earlier
  version of this report said the book omitted the closure. That was a misreading of the
  extracted text, corrected by the main session against the printed page 367.) The closure is
  needed: for `T e_n = e_n/(n+1)` on `ℓ²`, `0 ∈ σ(T)` but `0 ∉ W(T)`. The proof is the book's.
- `numericalRange` uses `⟪u, T u⟫_ℂ` (Mathlib's inner product is conjugate linear in the first
  slot), which is Brezis's `(Tu, u)`.
- Prop 11.36: normality is `T* T = T T*` (`adjoint T * T = T * adjoint T`). The general theorem
  drops separability (arbitrary index type); `exists_countable_hilbertBasis_eigenvectors` is the
  book's statement with countable index. The proof follows the book (eigenspaces orthogonal, the
  complement of their sum is invariant, restriction compact normal with spectrum `⊆ {0}`,
  spectral radius = norm). Mathlib's compact self-adjoint theorem was not needed.

## Mathlib already had
`ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`, `IsStarNormal.spectralRadius_eq_nnnorm`,
`isStarNormal_iff_norm_eq_adjoint`, `IsCompactOperator.hasEigenvalue_iff_mem_spectrum`,
`IsCompactOperator.restrict'`, `exists_hilbertBasis`, `OrthogonalFamily.orthonormal_sigma_orthonormal`,
`HilbertBasis.mkOfOrthogonalEqBot`, `Pairwise.countable_of_isOpen_disjoint`.

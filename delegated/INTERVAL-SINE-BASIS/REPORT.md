# Report: `INTERVAL-SINE-BASIS`

## Summary

Stated and proved the model constant-coefficient case (`-u'' = λ u` on `(0, 1)` with `u(0) = u(1) = 0`) of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Section 8.5, Theorem 8.22 (printed p. 231): the Dirichlet sine functions `e_k(x) = √2 sin(k π x)` (`k : ℕ+`) form a Hilbert basis of `L²(0, 1)`, each solves the eigenvalue problem with `λ = (k π)²`, and every nonzero `C²` solution of the eigenvalue problem has `λ = (k π)²` for some `k : ℕ+` and is a nonzero scalar multiple of `e_k` on `[0, 1]`.

## Files Created

- `lean/AnalysisBase/FunctionalAnalysis/SineBasis.lean` (namespace `AnalysisBase.FunctionalAnalysis`)
- `lean/AnalysisBase/FunctionalAnalysis/IntervalDirichletEigenvalues.lean` (namespace `AnalysisBase.FunctionalAnalysis`)
- `docs/proposals/INTERVAL-SINE-BASIS.md`
- `delegated/INTERVAL-SINE-BASIS/REPORT.md`

## What Was Stated and Proved

### `lean/AnalysisBase/FunctionalAnalysis/SineBasis.lean`

1. `AnalysisBase.FunctionalAnalysis.sineBasisFun (k : ℕ+) (x : ℝ) : ℝ`: `Real.sqrt 2 * Real.sin ((k : ℝ) * Real.pi * x)`.
2. `AnalysisBase.FunctionalAnalysis.sineBasisLp (k : ℕ+) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))`: `sineBasisFun k` embedded in `L²(0, 1)`.
3. `AnalysisBase.FunctionalAnalysis.orthonormal_sineBasisLp : Orthonormal ℝ sineBasisLp`: proved via the product-to-sum identity `2 sin(a) sin(b) = cos(a - b) - cos(a + b)` and FTC on `[0, 1]`.
4. `AnalysisBase.FunctionalAnalysis.dense_span_sineBasisLp : (Submodule.span ℝ (Set.range sineBasisLp)).topologicalClosure = ⊤`: proved by showing that any `f ∈ (span (range sineBasisLp))ᗮ` has odd extension `F : ℝ → ℂ` on `(-1, 1]` whose Fourier coefficients `fourierCoeffOn` all vanish, then applying Mathlib's Parseval identity `tsum_sq_fourierCoeffOn` to conclude `f = 0`.
5. `AnalysisBase.FunctionalAnalysis.sineHilbertBasis : HilbertBasis ℕ+ ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))`: assembled via `HilbertBasis.mk`.

### `lean/AnalysisBase/FunctionalAnalysis/IntervalDirichletEigenvalues.lean`

1. `AnalysisBase.FunctionalAnalysis.sineBasisFun_is_eigenfunction (k : ℕ+)`: `ContDiff ℝ ∞ (sineBasisFun k)`, `sineBasisFun k 0 = 0`, `sineBasisFun k 1 = 0`, and `∀ x : ℝ, -deriv (deriv (sineBasisFun k)) x = ((k : ℝ) * Real.pi) ^ 2 * sineBasisFun k x`.
2. `AnalysisBase.FunctionalAnalysis.interval_dirichlet_eigenfunction_eq`: for any `ContDiff ℝ 2 u` with `u 0 = 0`, `u 1 = 0`, `-deriv (deriv u) x = lam * u x` on `(0, 1)`, and `∃ x ∈ (0, 1), u x ≠ 0`, there exist `k : ℕ+` and `c ≠ 0` such that `lam = ((k : ℝ) * Real.pi) ^ 2` and `∀ x ∈ Icc 0 1, u x = c * sineBasisFun k x`. Proved by ruling out `lam ≤ 0` via monotonicity of `g(x) = u(x) u'(x)` on `[0, 1]`, and for `lam > 0` via constancy of the ODE energy `E(x) = (w'(x))² + λ (w(x))²` for `w(x) = u(x) - (u'(0)/√λ) sin(√λ x)`.
3. `AnalysisBase.FunctionalAnalysis.interval_dirichlet_spectral_decomposition`: combined model-case spectral decomposition statement packaging all parts above.

## What Mathlib or the Library Already Had

- Mathlib has the complex exponential Fourier basis on `AddCircle T` (`fourierBasis` in `Mathlib/Analysis/Fourier/AddCircle.lean`) and Parseval's identity on intervals (`tsum_sq_fourierCoeffOn`), which we used for density, but no real Dirichlet sine Hilbert basis on `L²(0, 1)` and no characterization of 1D Dirichlet Laplacian eigenfunctions.
- `AnalysisBase.FunctionalAnalysis.SpectralCompact` has the abstract compact self-adjoint spectral theorem (`compact_selfAdjoint_has_hilbertBasis_of_eigenvectors`), and `PDEBase.Elliptic.IntervalDirichlet` has the inhomogeneous Dirichlet problem `-u'' + u = f` on `(0, 1)` (whose `ContDiff ℝ 2` / `deriv (deriv u)` conventions we followed without importing `PDEBase`). Neither contained the sine Hilbert basis or the Dirichlet eigenvalue characterization.

## New Definitions (Needing Owner Approval)

- `AnalysisBase.FunctionalAnalysis.sineBasisFun` in `lean/AnalysisBase/FunctionalAnalysis/SineBasis.lean`
- `AnalysisBase.FunctionalAnalysis.sineBasisLp` in `lean/AnalysisBase/FunctionalAnalysis/SineBasis.lean`
- `AnalysisBase.FunctionalAnalysis.sineHilbertBasis` in `lean/AnalysisBase/FunctionalAnalysis/SineBasis.lean`

## What Is Left

Nothing. All requested results are stated and proved without `sorry`.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.SineBasis AnalysisBase.FunctionalAnalysis.IntervalDirichletEigenvalues check_axioms`: passed with no errors or warnings (other than the standard `import Mathlib` module-system notice).
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.SineBasis AnalysisBase.FunctionalAnalysis.IntervalDirichletEigenvalues`: `check_axioms: OK (54 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11260 declarations in 471 modules)`, `check_axioms: OK (10421 declarations)`, `coherence: 462 notes, 0 problems`). Note that `status_edition` LaTeX build had a pre-existing failure in an unrelated file (`book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` Unicode `∞`).

## Uncertainties

None.

# Report: FA-SPECTRAL-COMPACT

## Summary of Work

1. **Proposed Statements (`docs/proposals/FA-SPECTRAL-COMPACT.md`)**:
   Wrote the statement proposals, source citations (`brezisFunctionalAnalysisSobolev2010`, printed pp. 165–169), and exact Lean signatures in namespace `AnalysisBase.FunctionalAnalysis` for all three target results:
   - **Proposition 6.9** (`Self-Adjoint-Spectrum-Bounds`, printed p. 165): `AnalysisBase.FunctionalAnalysis.selfAdjoint_spectrum_bounds`
   - **Theorem 6.11** (`Compact-Self-Adjoint-Eigenbasis`, printed p. 167): `AnalysisBase.FunctionalAnalysis.compact_selfAdjoint_has_hilbertBasis_of_eigenvectors`
   - **Theorem 6.12** (`Hilbert-Schmidt-Compact`, printed p. 169): `AnalysisBase.FunctionalAnalysis.hilbertSchmidt_integralOperator_isCompactOperator` (along with the abstract Hilbert–Schmidt compactness theorem `AnalysisBase.FunctionalAnalysis.isCompactOperator_of_summable_norm_sq_hilbertBasis`)

2. **Checked Proofs (`lean/AnalysisBase/FunctionalAnalysis/SpectralCompact.lean`)**:
   - **`selfAdjoint_spectrum_bounds`**: Assembled from Mathlib's `ContinuousLinearMap.norm_eq_iSup_rayleighQuotient` and `ContinuousLinearMap.rayleighQuotient_le_of_norm_mem_resolventSet` by shifting $T$ by the lower Rayleigh bound $m = \inf_{\|u\|=1} \langle Tu, u\rangle$ to obtain a positive self-adjoint operator $S = T - m I$ with $\|S\| = M - m$, establishing $M \in \sigma(T)$ and $\mu \le M$ for all $\mu \in \sigma(T)$, then applying the same result to $-T$ to obtain $m \in \sigma(T)$ and $m \le \mu$, and finally proving $\|T\| = \max(|m|, |M|)$ (Brezis Corollary 6.10).
   - **`compact_selfAdjoint_has_hilbertBasis_of_eigenvectors`**: Assembled from Mathlib's `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`, `LinearMap.IsSymmetric.orthogonalFamily_eigenspaces`, `exists_hilbertBasis`, and `HilbertBasis.mkOfOrthogonalEqBot`, together with a separability lemma `countable_of_orthonormal` showing that any orthonormal set in a separable real inner product space is countable via pairwise disjoint open balls of radius $1/2$.
   - **`isCompactOperator_of_summable_norm_sq_hilbertBasis` and `hilbertSchmidt_integralOperator_isCompactOperator`**: Proved that any bounded operator $T$ with $\sum_i \|T(b_i)\|^2 < \infty$ for a Hilbert basis $b$ is the operator-norm limit along the `atTop` filter on `Finset ι` of finite-rank (hence compact) partial sums $\sum_{i \in s} \langle b_i, \cdot \rangle T(b_i)$, using Bessel's inequality and Cauchy–Schwarz, and hence is compact by `isCompactOperator_of_tendsto`. Then constructed the integral operator $(Tu)(x) = \int_\Omega K(x, y) u(y)\,d\mu(y)$ on $L^2(\Omega, \mu)$ for any $\sigma$-finite measure $\mu$ and kernel $K \in L^2(\Omega \times \Omega, \mu \times \mu)$, proved $\|T\| \le \|K\|_{L^2}$ and $\sum_{i \in s} \|T(b_i)\|^2 \le \|K\|_{L^2}^2$ via Fubini/Tonelli and slicewise Bessel inequality, and concluded compactness.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.SpectralCompact check_axioms` succeeded with zero warnings or errors.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.SpectralCompact` passed (`check_axioms: OK (27 declarations)`).
- `python3 tools/mfg.py check` passed.

## Uncertainties or Surprises

- None. In Proposition 6.9 (`selfAdjoint_spectrum_bounds`), `[Nontrivial H]` is included explicitly so the unit sphere `Metric.sphere (0 : H) 1` is nonempty, avoiding the trivial $H = \{0\}$ edge case where the unit sphere and spectrum are empty while `⨅` and `⨆` on `ℝ` default to `0`.

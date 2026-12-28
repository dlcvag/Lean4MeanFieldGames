# Report: HILBERT-PROJECTION — Projections onto Convex Sets and Lax–Milgram's Energy Form

## Summary of Work

1. **Proposal (`docs/proposals/HILBERT-PROJECTION.md`)**:
   - Wrote the proposal covering all three target results from Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, printed pp. 132–140):
     - **Proposition 5.1** (`Hilbert-Uniformly-Convex-Reflexive`, p. 132): `AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive`
     - **Proposition 5.3** (`Projection-Convex-Nonexpansive`, p. 134): `AnalysisBase.FunctionalAnalysis.projection_convex_nonexpansive`
     - **Corollary 5.8** (`Lax-Milgram-Energy-Minimizer`, p. 140): `AnalysisBase.FunctionalAnalysis.lax_milgram_energy_minimizer`
   - All three statements are expressed directly in terms of Mathlib definitions (`UniformConvexSpace`, `NormedSpace.inclusionInDoubleDual`, `Set.Nonempty`, `IsClosed`, `Convex`, `IsCoercive`, `StrongDual`) without introducing any new definitions, and their signatures match `lean/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean` character for character.

2. **Proofs (`lean/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean`)**:
   - `hilbert_uniformConvexSpace_and_reflexive`: Proved from Mathlib's `InnerProductSpace.toUniformConvexSpace` instance and the Milman–Pettis theorem (`AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace`).
   - `projection_convex_nonexpansive`: Proved from Mathlib's variational characterization of convex metric projections (`norm_eq_iInf_iff_real_inner_le_zero`) and Cauchy–Schwarz (`real_inner_le_norm`).
   - `lax_milgram_energy_minimizer`: Proved existence and uniqueness of the Lax–Milgram solution `u₀` via `IsCoercive.continuousLinearEquivOfBilin` and Riesz–Fréchet (`InnerProductSpace.toDual`), and established the exact quadratic identity
     $$
     \left(\frac{1}{2} a(v, v) - \varphi(v)\right) - \left(\frac{1}{2} a(u_0, u_0) - \varphi(u_0)\right) = \frac{1}{2} a(v - u_0, v - u_0),
     $$
     from which coercivity immediately yields that `u` solves the Lax–Milgram equation if and only if `u` minimizes `(1 / 2 : ℝ) * a v v - φ v` on `H`.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.HilbertProjection check_axioms`: passed with zero warnings or errors.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.HilbertProjection`: verified standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `python3 tools/mfg.py check`: passed all gates.

## Uncertainties and Surprises

- None. Factoring the symmetric energy comparison through the exact quadratic identity relative to the Lax–Milgram solution `u₀` avoids any need for directional derivative limits as $t \to 0^+$ and directly shows both optimality of `u₀` and uniqueness of the energy minimizer.

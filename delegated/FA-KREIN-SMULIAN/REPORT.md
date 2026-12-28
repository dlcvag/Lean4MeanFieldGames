# FA-KREIN-SMULIAN Report

## Summary of Work

1. **Proposals (`docs/proposals/FA-KREIN-SMULIAN.md`)**:
   - Wrote the proposals and exact Lean signatures in `namespace AnalysisBase.FunctionalAnalysis` for both results from Chapter 3 of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`):
     - `Weak-Strong-Continuity-Linear` (`weak_strong_continuity_linear`, Theorem 3.10, pp. 61–62): a linear operator `T : E →ₗ[ℝ] F` between real Banach spaces is strongly continuous (`Continuous T`) if and only if it is weakly continuous (`Continuous (fun x : WeakSpace ℝ E => toWeakSpace ℝ F (T ((toWeakSpace ℝ E).symm x)))`).
     - `Banach-Dieudonne-Krein-Smulian` (`banach_dieudonne_krein_smulian`, Theorem 3.33, p. 79): a convex subset `C : Set (StrongDual ℝ E)` of the dual of a real Banach space `E` is weak-* closed (`IsClosed (WeakDual.toStrongDual ⁻¹' C)`) if and only if its intersection with every closed ball `Metric.closedBall 0 r` (`r : ℝ`) is weak-* closed, and equivalently if and only if its intersection with `Metric.closedBall 0 n` (`n : ℕ`) is weak-* closed.

2. **Proofs (`lean/AnalysisBase/FunctionalAnalysis/KreinSmulian.lean`)**:
   - Proved `weak_strong_continuity_linear`:
     - The forward direction (`Continuous T →` weak continuity) uses `WeakSpace.map`.
     - The converse uses Mathlib's sequential closed graph theorem (`LinearMap.continuous_of_seq_closed_graph`), continuity of `toWeakSpaceCLM`, and Hausdorffness of `WeakSpace ℝ F` (`tendsto_nhds_unique`).
   - Proved `banach_dieudonne_krein_smulian` following the structure of Brezis Problem 11 (pp. 450–451, 532–533):
     - Reduced the general case to `0 ∉ C` by translating around any `f₀ ∉ C`.
     - Used norm-closedness of `C ∩ Metric.closedBall 0 1` (since `StrongDual.toWeakDual` is continuous) to find `δ > 0` with `C ∩ Metric.closedBall 0 δ = ∅`.
     - Constructed finite subsets `A k : Finset E` bounded by `(δ + k)⁻¹` inductively using weak-* compactness of closed balls (`WeakDual.isCompact_closedBall`) and `IsCompact.elim_finite_subfamily_closed`.
     - Separated the image of `C` in `ℓ^∞(I)` (`I = Σ k : ℕ, ↥(A k)`) from the open unit ball via `geometric_hahn_banach_open`, and represented the separating functional on sequences vanishing along `Filter.cofinite` by an absolutely summable series in `E`.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.KreinSmulian check_axioms` passed with zero warnings in our definitions/theorems.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.KreinSmulian` and `python3 tools/mfg.py check` verified.

## Uncertainties and Surprises

- **Both all-radius and integer-radius formulations in `banach_dieudonne_krein_smulian`:** Brezis Theorem 3.33 states the hypothesis for integer radii $n B_{E^\star}$ ($n \in \mathbb{N}$), while the task description states the equivalence with every closed ball. Since both equivalences follow immediately from the same proof, `banach_dieudonne_krein_smulian` states both equivalences as a conjunction so that downstream callers can use either form directly.
- **Working directly in `lp (fun _ : I => ℝ) ⊤` with `Filter.cofinite`:** Rather than re-indexing $\bigcup_k A_k$ into $\mathbb{N}$ and defining a separate $c_0$ subtype (which triggers typeclass synthesis slowdowns on `Submodule` over `lp _ ⊤`), working directly on the sigma type $I = \sum_k A_k$ with `Filter.cofinite` in `lp (fun _ : I => ℝ) ⊤` allowed `HasSum` along singletons and Hahn–Banach separation to go through cleanly.

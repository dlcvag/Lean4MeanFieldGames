# Report: `EG-RADON-WEAK-COMPACTNESS`

## Summary

Formalized and proved Theorem 1.40 (printed p. 65) and Theorem 1.41 (printed p. 66) of Lawrence C. Evans and Ronald F. Gariepy, *Measure Theory and Fine Properties of Functions* (revised edition, 2015), in `lean/AnalysisBase/Lp/RadonWeakConvergence.lean` and `lean/AnalysisBase/Lp/RadonWeakCompactness.lean` (both in namespace `AnalysisBase.Lp`), with exact signatures documented in `docs/proposals/EG-RADON-WEAK-COMPACTNESS.md`.

## What was stated and proved

1. **`AnalysisBase.Lp.radon_weak_convergence_tfae`** (Evans–Gariepy Theorem 1.40, printed p. 65; `lean/AnalysisBase/Lp/RadonWeakConvergence.lean`):
   For Borel measures `μ, μ_k` on `EuclideanSpace ℝ (Fin n)` satisfying `IsFiniteMeasureOnCompacts` (equivalently, Radon measures on `ℝⁿ`), proved `List.TFAE` of:
   - (i) `∫ f dμ_k → ∫ f dμ` for every `f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ`.
   - (ii) `lim sup_k μ_k(K) ≤ μ(K)` for every compact `K ⊆ ℝⁿ` and `μ(U) ≤ lim inf_k μ_k(U)` for every open `U ⊆ ℝⁿ`.
   - (iii) `μ_k(B) → μ(B)` for every bounded Borel set `B ⊆ ℝⁿ` with `μ(frontier B) = 0`.
   - Note on proof fidelity: in step 3 of `(iii) → (i)` (Evans–Gariepy p. 66), using half-open level sets `B_i = f⁻¹([t_i, t_{i+1}))` instead of open preimages `f⁻¹((t_i, t_{i+1}))` ensures the upper bound `∫ f dν ≤ ∑ t_{i+1} ν(B_i) + t_1 ν(B(0, R))` holds for every measure `ν` (even when `μ_k(f⁻¹({t_i})) > 0`), while `frontier B_i ⊆ f⁻¹({t_i}) ∪ f⁻¹({t_{i+1}})` still has `μ`-measure zero.

2. **`AnalysisBase.Lp.radon_weak_compactness`** (Evans–Gariepy Theorem 1.41, printed p. 66; `lean/AnalysisBase/Lp/RadonWeakCompactness.lean`):
   For any sequence `{μ_k}` of measures on `EuclideanSpace ℝ (Fin n)` with `IsFiniteMeasureOnCompacts (μ_seq k)` and `⨆ k, μ_seq k K < ⊤` for every compact `K ⊆ ℝⁿ`, proved the existence of a strictly increasing `φ : ℕ → ℕ` and a Radon measure `μ` (`IsFiniteMeasureOnCompacts μ`) such that `∫ f dμ_{φ(j)} → ∫ f dμ` for every `f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ` (equivalently `μ_{φ(j)} ⇀ μ` by Theorem 1.40).

## Search of Mathlib and existing library

- Mathlib's `Mathlib/MeasureTheory/Measure/Portmanteau.lean` and `Prokhorov.lean`, and `lean/AnalysisBase/Transport/NarrowConvergence.lean`, treat narrow convergence and tightness/compactness for finite or probability measures; vague convergence and compactness of locally bounded (possibly infinite) Radon measures on `ℝⁿ` were not present.
- The proofs reuse Mathlib's `exists_continuous_one_zero_of_isCompact`, `Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure`, `Set.measure_eq_iInf_isOpen`, `IsOpen.measure_eq_iSup_isCompact`, `SeparableSpace C(K, ℝ)` (`Mathlib/Topology/ContinuousMap/SecondCountableSpace.lean`), and the Riesz–Markov–Kakutani representation theorem `RealRMK.rieszMeasure` / `RealRMK.integral_rieszMeasure` (`Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean`).

## New definitions

None. All helper definitions and lemmas are `private`.

## Remaining work / uncertainties

None. Both theorems are proved in full without `sorry` or extra axioms.

## Verification

- `lake build AnalysisBase.Lp.RadonWeakConvergence AnalysisBase.Lp.RadonWeakCompactness check_axioms`: passed (0 errors, 0 style warnings).
- `lake exe check_axioms AnalysisBase.Lp.RadonWeakConvergence`: `check_axioms: OK (34 declarations)`.
- `lake exe check_axioms AnalysisBase.Lp.RadonWeakCompactness`: `check_axioms: OK (11 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (11251 declarations in 471 modules)`, `check_axioms: OK (10412 declarations)`, `coherence: 462 notes, 0 problems`).

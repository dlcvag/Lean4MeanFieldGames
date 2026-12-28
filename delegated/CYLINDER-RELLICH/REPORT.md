# CYLINDER-RELLICH Report

## Summary

Completed the delegated task `CYLINDER-RELLICH` on branch `work/CYLINDER-RELLICH` in `~/WorkLocal/lean4mfg/delegated/CYLINDER-RELLICH`:

1. **`docs/proposals/CYLINDER-RELLICH.md`:**
   - Stated the two planned notes `Cylinder-Rellich-Subsequence` (`cylinder_rellich_subsequence`) and `Cylinder-Rellich-Strong-Weak-Limit` (`cylinder_rellich_strong_weak_limit`) in `namespace AnalysisBase.Sobolev` with readable mathematical statements, book references with numbering and printed page (`evansPartialDifferentialEquations2010`, Section 5.7, Theorem 1, p. 286; `brezisFunctionalAnalysisSobolev2010`, Theorem 4.26, p. 111 and Theorem 3.18, p. 70), and exact Lean 4 signatures.

2. **`lean/AnalysisBase/Sobolev/CylinderRellich.lean`:**
   - **Section 1 (Spatial slice weak derivatives and cylinder spatial translation estimate):**
     - Proved `ae_hasWeakDeriv_of_hasWeakSpaceDeriv` and `ae_memLp_slice_of_memLp` showing that for `u : SobolevGraph d T p`, almost every time slice `t ∈ (0, T)` belongs to `Torus.W1p d p`.
     - Proved `torus_translation_power` and `eLpNorm_cylinder_space_translate_sub_le` establishing the quantitative $L^p$ spatial translation estimate on `(0, T) × 𝕋^d` controlled by the spatial weak derivatives `u.1 (some (some i))`.
   - **Section 2 (Time smoothing kernel and quantitative $L^p$ error estimate):**
     - Defined the shifted time mollifier `timeKernel T θ hT hθ` supported in `(0, T)` with integral $1$ for all $t \in [0, T]$ when $0 < \theta \le 1/2$, avoiding boundary extension across $t = 0, T$.
     - Using the canonical AC representative `canonicalRep T f g` from `AnalysisBase.Sobolev.CylinderRepresentative` and Hölder's inequality + Fubini's theorem, proved `eLpNorm_timeSmooth_sub_le`, bounding the $L^p$ time-smoothing error by $2 \theta T \|u.1 (\text{some none})\|_{L^p}$.
   - **Section 3 (Space-time smoothing and finite $L^p$ nets):**
     - Combined the time smoothing kernel with a continuous normalized torus kernel via Minkowski's integral inequality (`AnalysisBase.Lp.lintegral_Lp_lintegral_le`) in `eLpNorm_spaceTimeSmooth_sub_le`.
     - Proved `exists_finite_net_spaceTimeSmooth` by uniform continuity and boundedness of the continuous space-time kernel on the compact set $([0, T] \times \mathbb{T}^d)^2$ and finite grid discretization.
   - **Section 4 (Rellich–Kondrachov compactness and strong-weak subsequence extraction):**
     - Proved `totallyBounded_valueMap_image` and `cylinder_rellich_compact` for $0 < T$ and $1 \le p < \infty$.
     - Proved `cylinder_rellich_subsequence` (`Cylinder-Rellich-Subsequence`) for $0 < T$ and $1 \le p < \infty$.
     - Proved `sobolevGraph_separableSpace_dual` and `cylinder_rellich_strong_weak_limit` (`Cylinder-Rellich-Strong-Weak-Limit`) for $0 < T$ and $1 < p < \infty$, combining weak sequential compactness (`AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto` + `sobolevGraph_reflexive`) with `cylinder_rellich_compact` and `SeparatingDual` to identify the strong $L^p$ value limit with `valueMap d T p v`.

## Verification

- `lake build AnalysisBase.Sobolev.CylinderRellich check_axioms` succeeded with zero `sorry`s.
- `lake exe check_axioms AnalysisBase.Sobolev.CylinderRellich` verified only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `python3 tools/mfg.py check` passed all gates.

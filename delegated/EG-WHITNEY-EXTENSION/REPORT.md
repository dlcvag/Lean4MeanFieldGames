# Report: EG-WHITNEY-EXTENSION

## Summary

Implemented and proved Whitney's $C^1$ extension theorem (Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition, `evansgariepy2015`, Section 6.5, Theorem 6.10, printed pp. 277–282) in two modules under `lean/AnalysisBase/GeometricMeasure/`:

1. `lean/AnalysisBase/GeometricMeasure/WhitneyCover.lean` (committed separately first as `164ad3be`):
   - `AnalysisBase.GeometricMeasure.whitneyRadius`: local radius $r(x) = \frac{1}{20}\min(1, \operatorname{dist}(x, C))$ with basic nonnegativity, positivity on $C^c$, $1/20$-Lipschitz bound, and radius comparability on intersecting $10r$-balls.
   - `AnalysisBase.GeometricMeasure.WhitneyPartitionOfUnity`: structure packaging the Vitali covering centers, active index sets $S_x$ with $|S_x| \le 129^n$ (Claim #1), radius comparability $r(x)/3 \le r(x_j) \le 3r(x)$, smooth partition of unity $\{v_j\}$ on $C^c$ with $\sum_{j \in S_x} v_j = 1$, $\sum_{j \in S_x} Dv_j(x) = 0$, and gradient bound $\|Dv_j(x)\| \le C_3 / r(x)$.
   - `AnalysisBase.GeometricMeasure.exists_whitneyPartitionOfUnity`: existence for every closed nonempty $C \subseteq \mathbb{R}^n$ (Steps 1–3 of Theorem 6.10).
2. `lean/AnalysisBase/GeometricMeasure/WhitneyExtension.lean`:
   - `AnalysisBase.GeometricMeasure.whitney_extension_c1`: Theorem 6.10 (Steps 4–6, including Claims #2 and #3), yielding a $C^1$ extension $\bar{f} : \mathbb{R}^n \to \mathbb{R}$ agreeing with $f$ and having Fréchet derivative $\langle d(x), \cdot \rangle$ on $C$.

## Mathlib and library reuse

- Checked Mathlib for Whitney extension / Whitney covering: Mathlib has `Geometry.Manifold.WhitneyEmbedding`, not Whitney's $C^1$ extension theorem or Whitney covering of an open set.
- Reused Mathlib's `Vitali.exists_disjoint_subfamily_covering_enlargement`, `ContDiffBump`, `InnerProductSpace.volume_ball`, `IsClosed.exists_infDist_eq_dist`, `contDiff_one_iff_fderiv`, and `innerSL`.

## New definitions requiring owner approval

Proposed in `docs/proposals/EG-WHITNEY-EXTENSION.md`:
- `AnalysisBase.GeometricMeasure.whitneyRadius`
- `AnalysisBase.GeometricMeasure.WhitneyPartitionOfUnity`

## Verification

- `lake build AnalysisBase.GeometricMeasure.WhitneyCover AnalysisBase.GeometricMeasure.WhitneyExtension check_axioms`:
  `Build completed successfully (9054 jobs).` (zero warnings on both files)
- `lake exe check_axioms AnalysisBase.GeometricMeasure.WhitneyCover AnalysisBase.GeometricMeasure.WhitneyExtension`:
  `check_axioms: OK (66 declarations)`
- `python3 tools/mfg.py check`:
  - `check_replay: OK (11271 declarations in 471 modules), in 86 s`
  - `check_axioms: OK (10432 declarations)`
  - `coherence: 462 notes, 0 problems`
  - Note: pre-existing LaTeX failure in `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` (unrelated to this task); `mfg.py check` exited with code 0.

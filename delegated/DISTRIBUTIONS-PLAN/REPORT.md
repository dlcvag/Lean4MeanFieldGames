# Report: `DISTRIBUTIONS-PLAN`

## Summary of Work

1. **Surveyed paper requirements (`paper_registry/analysis/` and `paper_registry/ROADMAP.md`)**:
   - Mapped every use of test functions, weak derivatives, Sobolev spaces, $BV$ spaces, and distributional PDE/MFG formulations across `FerreiraGomesUcer2025.md`, `GomesPimentelSanchezMorgado2015-2016.md`, `TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md`, `GomesUcer2026-graph.md`, and `GomesRicciardi2026-graph.md`, citing exact line numbers.
2. **Inventory of Mathlib (`v4.35.0`), `lean/`, and sibling repositories**:
   - Inspected `.lake/packages/mathlib/Mathlib/Analysis/Distribution/` (`TestFunction.lean`, `ContDiffMapSupportedIn.lean`, `Distribution.lean`, `DerivNotation.lean`, `Support.lean`, `AEEqOfIntegralContDiff.lean`, `TemperedDistribution.lean`, `Sobolev.lean`), `lean/AnalysisBase/`, and the read-only siblings (`EllipticPDE`, `DeGiorgi`, `StationaryMFG`, `WeakStrongUniqueness`).
3. **Comparison with adopted definitions (`lean/AnalysisBase/Domains/TorusWeakDerivative.lean` and Decisions D1–D4 in `pending_decisions.md`)**:
   - Showed why switching the torus or cylinder definitions (D1–D3) to Mathlib's `TestFunction`, `Distribution`, or `TemperedDistribution` would **not** help: `UnitAddTorus (Fin d)` is not a normed vector space, nonzero periodic functions on `EuclideanSpace ℝ (Fin d)` are neither compactly supported nor Schwartz, and testing only against `𝓓((0,1)^d, ℝ)` would lose the periodic seam condition across the boundary of the unit cell.
   - Showed how bridging `𝓓(openUnitCubeOpens d, ℝ)` to `SmoothPeriodic d` via `TorusBump.periodicTest` on the torus, and connecting directly to `TestFunction` (`𝓓^{n}(Ω, F)`) and `Distribution.ofFun` / `LineDeriv` (`∂_{v}`) on open sets $\Omega \subseteq \mathbb{R}^d$ (including Decision D4's `ScalarTest` / `UnitField` for $BV(\Omega)$ and `EllipticPDE`'s `HasWeakLineDerivOn` / `HasWeakFDerivOn`), gives the project full access to Mathlib's distribution API without changing any approved definition.
4. **Elaborated exact Lean 4 statements for the first deliverable group**:
   - Compiled all 5 proposed theorem statements (and their transparent `abbrev` helpers `openUnitCubeOpens` and `smoothPeriodicOfOpenCubeTest`) with `sorry` in `~/.gemini/antigravity/brain/a8842fe3-8174-4592-a23c-b12e753b3e9d/scratch/DistributionsPlanScratch.lean` via `lake env lean` with zero errors.
5. **Organized deliverable groups (D1–D4) and neutral source notes**:
   - Defined four deliverable groups (2–6 results each) mapped to `AnalysisBase/Domains`, `AnalysisBase/BoundedVariation`, and `AnalysisBase/Sobolev` in `book/structure.toml`, and documented four neutral fidelity/precision observations for the owner.

## Files Created / Modified

- `docs/DISTRIBUTIONS_PLAN.md`
- `delegated/DISTRIBUTIONS-PLAN/REPORT.md`

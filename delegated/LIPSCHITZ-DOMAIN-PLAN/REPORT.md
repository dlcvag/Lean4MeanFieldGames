# Report for `LIPSCHITZ-DOMAIN-PLAN`

## What Was Done

1. **Branch and Workspace Verification:**
   - Verified `git branch --show-current` in `~/WorkLocal/lean4mfg/delegated/LIPSCHITZ-DOMAIN-PLAN` prints `work/LIPSCHITZ-DOMAIN-PLAN`.
   - Read `AGENTS.md`, `delegated/LIPSCHITZ-DOMAIN-PLAN/TASK.md`, `docs/BV_PLAN.md`, `paper_registry/analysis/GomesRicciardi2026-graph.md`, `delegated/GR-DOMAIN-PLAN/docs/GR_DOMAIN_PLAN.md`, and the task specifications for `GR-DOMAIN-PLAN`, `SOBOLEV-PORT-PLAN`, `GMT-PLAN`, `BOX-INTEGRATION-BY-PARTS`, `BOX-TRACE`, and `BOX-REFLECTION`.

2. **Source Inspection (Evans 2010, Evans–Gariepy 2015, and Gomes–Ricciardi 2026):**
   - Rendered and inspected the page images of `literature/books/foundations/Evans2010.pdf` (`evansPartialDifferentialEquations2010`) for Section 5.4 (Theorem 1, printed pp. 268–271), Section 5.5 (Theorems 1–2, printed pp. 272–275), Section 5.7 (Theorem 1, printed pp. 286–289), and Appendices C.1–C.2 (Definitions and Theorems 1–3, printed pp. 710–712).
   - Extracted and inspected `literature/books/foundations/EvansGariepy2015.pdf` (`evansgariepy`) for Sections 4.2–4.4 (Theorems 4.3, 4.6, 4.7, printed pp. 151–162), Section 4.6 (Theorem 4.11, printed p. 169), Sections 5.2–5.4 (Theorems 5.5, 5.6, 5.7, 5.8, printed pp. 203–211), and Section 5.8 (Theorem 5.16, printed pp. 235–236).
   - Mapped every nonperiodic boundary requirement in `literature/papers/GomesRicciardi2026/final_version.tex` and `paper_registry/analysis/GomesRicciardi2026-graph.md` (`standing:domain`, `gap:sobolev-trace`, `gap:BV-trace`, `gap:BV-reflection`, `gap:BV-compactness`, `gap:tubular`, `gap:Simon`) and built a complete scope-and-supply separation table in Section 1.3 of `docs/LIPSCHITZ_DOMAIN_PLAN.md`.

3. **Audit of Mathlib, `lean/`, and Read-Only Siblings:**
   - Searched `.lake/packages/mathlib` (`Measure/Hausdorff.lean`, `Function/Jacobian.lean`, `Integral/DivergenceTheorem.lean`), `lean/`, and the external siblings (`EllipticPDE-0ccb4cf`, `TauCeti-e8758b7`, `DeGiorgi-4c1b307`, `EllipticRegularityLean-1e29da0`), documenting exact declaration names in Section 2 of `docs/LIPSCHITZ_DOMAIN_PLAN.md`.

4. **Compilation of Candidate Group 1 Statements Against Pinned Mathlib:**
   - Wrote and compiled `~/.gemini/antigravity/brain/a8842fe3-8174-4592-a23c-b12e753b3e9d/scratch/LipschitzDomainPlanCandidate.lean` using `lake env lean` (exit code 0, with only the 6 expected `declaration uses sorry` warnings) containing the unified `LipschitzChart`, `LipschitzBoundary`, and `HasC1Boundary` definitions and 6 Group 1 theorems in `namespace AnalysisBase.Domains`:
     1. `HasC1Boundary.lipschitzBoundary` (`C1-Boundary-Implies-Lipschitz`).
     2. `exists_finite_lipschitzChart_cover` (`Lipschitz-Boundary-Finite-Cover`).
     3. `measurePreserving_and_lipschitz_boundaryShear` (`Boundary-Shear-Measure-Preserving`).
     4. `hausdorffMeasure_frontier_lt_top_of_lipschitzBoundary` (`Lipschitz-Boundary-Hausdorff-Finite`).
     5. `c1_gauss_green_on_lipschitzBoundary` (`Lipschitz-Domain-C1-Gauss-Green`).
     6. `c1_trace_inequality_on_lipschitzBoundary` (`Lipschitz-Domain-C1-Trace-Inequality`).

5. **Wrote `docs/LIPSCHITZ_DOMAIN_PLAN.md`:**
   - Covered all five required sections: (1) paper and textbook requirements plus the cross-plan/batch supply table, (2) confirmed declarations in Mathlib, `lean/`, and external siblings, (3) proposed domain predicate and exact compiled Lean 4 statements for Group 1, (4) five deliverable groups (`LIPSCHITZ-C1-CHARTS-AND-FLATTENING`, `SOBOLEV-EXTENSION-AND-RELLICH`, `SOBOLEV-TRACE-AND-ZERO-TRACE`, `BV-LIPSCHITZ-TRACE-AND-GLUING`, `C2-COLLAR-REFLECTION`) mapped to `book/structure.toml`, and (5) source imprecisions stated neutrally for the owner.

## What We Are Unsure Of

- **Whether to Bundle `LipschitzWith lipConst graph` Inside `HasC1Boundary` or Prove It via `exists_bounded_graph`:**
  In `EllipticPdes.Extension.C1Boundary`, `C1Chart` requires only `ContDiff ℝ 1 graph` and proves in `exists_bounded_graph` that multiplying by a tangential cylinder cutoff yields a $C^1$ graph with globally bounded partial derivatives that agrees on the chart ball. Defining `HasC1Boundary` as a `LipschitzChart` whose graph is also `ContDiff ℝ 1` makes `HasC1Boundary.lipschitzBoundary` a one-line projection while remaining mathematically equivalent on bounded balls.

## Anything That Surprised Us

- **How Much of the Epigraph Trace, Zero-Trace Kernel, and Boundary-Chart Extension Machinery Already Exists in `EllipticPDE-0ccb4cf` and `TauCeti-e8758b7`:**
  `EllipticPDE-0ccb4cf/lean/EllipticPdes/Extension/` already has a complete proved $C^1$ boundary-chart, shear (`Shear.lean`, `ShearWeakGrad.lean`), reflection (`EvenReflection.lean`), smooth partition of unity (`PartitionOfUnity.lean`), $W^{1,p}$ extension (`Operator.lean`), global $C^\infty(\bar\Omega)$ density (`GlobalApproximation.lean`), and Rellich compactness (`RellichLq.lean`) library on `EuclideanSpace ℝ (Fin d)`. Complementarily, `TauCeti-e8758b7/TauCeti/Analysis/Sobolev/Trace/Epigraph/` already proves the Lipschitz epigraph $W^{1,p}$ flattening isomorphism (`W1p.normalEpigraphEquivL`), epigraph trace (`W1p.normalEpigraphTrace`), trace-zero kernel theorem $\ker T = W^{1,p}_0$ (`W1p.ker_normalEpigraphTrace`), and Lipschitz epigraph reflection extension (`W1p.normalEpigraphExtensionL`). Combining these two sibling libraries reduces Groups 1–3 primarily to porting and connecting to `μH[n]` on `frontier Ω`.

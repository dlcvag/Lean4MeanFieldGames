# Task Report: `GMT-PLAN`

## Summary of Work

1. **Mapped Paper Requirements with Exact Line Citations (`docs/GMT_PLAN.md` §1)**:
   - **`GomesUcer2026` (`literature/papers/GomesUcer2026/main.tex`)**:
     - Tietze extension and Lusin's theorem on $[0,T]\times\mathbb{T}^d$ (`lem:dense.restr-cont`, lines 1196–1248).
     - Vitali covering, weak-$(1,1)$ maximal inequality, and forward-in-time Lebesgue differentiation (`lem:HL-max-analogue-weak-1-1`, lines 1252–1285; `lem:mollification-convergence-with-adapted.Lebesgue`, lines 1287–1338).
     - Radon–Nikodym and Lebesgue decomposition of signed time-derivative measures (`sec:note`, lines 500–525; `weak.exists`, line 359; `weak-sol-mu-borel-ac`, line 2208).
     - Volpert's BV chain rule, level-set locality, and the maximum of BV subsolutions (`lem:bv-chain`, line 1373; `cor:bv-chain`, line 1403; `max-of-subsolutions`, lines 3204–3218), aligned with the 1D temporal slicing route in `docs/BV_PLAN.md` §5.
   - **`GomesRicciardi2026` (`literature/papers/GomesRicciardi2026/final_version.tex`)**:
     - Hausdorff surface measure $\mathcal{H}^{N-1}$ on $\partial\Omega$ and boundary/lateral traces (`standing:domain`, lines 376–379, 535–543; `var1`, line 463; `pro33`, line 974; `thm:duality`, line 1334; `pro:ex_relax`, line 1846).
     - Lipschitz/bi-Lipschitz change of variables and Rademacher calculus on boundary tubular neighborhoods and reflection cells (`def:tubular`, lines 674–691; `lem:regularization`, lines 1345–1561, `eq:last`, line 1465; `lem:regularization2`, lines 2357–2405).
     - Riesz representation, Lebesgue decomposition, and time-slice disintegration of Radon measures (`dualityA`, lines 1124–1211, `Pstar`, line 1168, line 1255, `lem81`, line 2232).
   - **`FerreiraGomesUcer2025` (`literature/papers/FerreiraGomesUcer2025/Well-posedness of stationary first-order.tex`)**:
     - Local Lipschitz continuity, Rademacher differentiability, and $W^{1,\infty}(\mathbb{T}^d)$ membership of convex/semiconcave infimal-convolution regularizations (`Section 2`, `Section 5`).

2. **Inventoried Existing Coverage (`docs/GMT_PLAN.md` §2)**:
   - Cross-referenced all 64 `AnalysisBase/GeometricMeasure` rows and the fine-property rows of Chapters 4–6 in `paper_registry/inventory/EvansGariepy2015-classified.csv` (from `work/EG-REINVENTORY`) against `.lake/packages/mathlib/Mathlib`, `lean/AnalysisBase/`, and `.lake/packages/TauCeti/TauCeti`, recording exact declaration names.

3. **Compiled Proposed Lean 4 Statements (`docs/GMT_PLAN.md` §3)**:
   - Verified 12 theorem statements and 2 definitions across Groups G1a, G1b, G2, and G3 in `/tmp/gmt_plan_scratch.lean` with `lake env lean` (exit code `0`), then removed `/tmp/gmt_plan_scratch.lean`.
   - Highlighted that Groups G1a, G1b, and G2 introduce **no new definitions** (beyond the `abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)` matching `AnalysisBase.BoundedVariation.E`), while Group G3 proposes two definitions (`preciseRepresentative` and `ApproxContinuousAt`) for the owner's approval before dispatch.

4. **Organized Deliverable Batches and Source Notes (`docs/GMT_PLAN.md` §4–§5)**:
   - Defined 6 deliverable groups (G1a, G1b, G2, G3, G4, G5) of 2–5 results each, smallest useful first, each mapped to its chapter in `book/structure.toml`.
   - Documented four neutral technical notes for the owner (`μHE[d]` vs. `μH[d]` normalization, componentwise $\sqrt{m} K$ Lipschitz extension vs. isometric Kirszbraun, injective vs. multiplicity-weighted area formulas, and parabolic `VitaliFamily` instantiation for `GomesUcer2026`).

## Files Changed

- `docs/GMT_PLAN.md`
- `delegated/GMT-PLAN/REPORT.md`

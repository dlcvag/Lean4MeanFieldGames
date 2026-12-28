# Report: `GR-DOMAIN-PLAN`

## What I Did

1. **Audited all box-domain steps in Gomes–Ricciardi (2026):**
   - Examined every section of `literature/papers/GomesRicciardi2026/final_version.tex` (especially Section 2 lines 199–380, Section 3 lines 411–636, Section 6 lines 1347–1785, and Section 10 lines 2248–2522) alongside `paper_registry/analysis/GomesRicciardi2026-graph.md`.
   - Cataloged all 13 distinct box-domain mechanisms (`GR-BOX-GEOM` through `GR-BOX-COAREA`), recording exact line numbers in `final_version.tex`, existing Mathlib and `lean/` declarations, and what remains missing.

2. **Designed the Box Domain and Boundary Surface Measure Model:**
   - Evaluated three alternatives (`BoxIntegral.Box (Fin d)` lifted via `WithLp.toLp 2`, unbundled `Set.pi univ Ioo`, and general Lipschitz/polyhedral domains) against `docs/TORUS_MODEL.md` and `docs/CYLINDER_SOBOLEV.md`.
   - Selected `BoxIntegral.Box (Fin d)` lifted to `EuclideanSpace ℝ (Fin d)` via `WithLp.toLp 2` for interior/closure geometry and decomposed boundary surface measure `boxBoundaryMeasure I = ∑ i : Fin d, (boxFaceMeasure I i false + boxFaceMeasure I i true)` constructed from product/Dirac coordinate measures on `(d - 1)`-dimensional open faces.
   - Designed the global coordinatewise triangle-wave folding map `boxFold I : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` via `fold1D`, avoiding cell-interface ambiguity on the grid $\mathcal{G}$ (`GR-BOX-INTERFACES`, lines 2366–2368) and preserving the spatial Hölder modulus `item6.5` (`gap:extension-modulus`, lines 2380–2390) with the exact same constant $C$.

3. **Wrote and Compiled All Proposed Lean 4 Statements Against Pinned Mathlib:**
   - Created a standalone scratch file `~/.gemini/antigravity/brain/e54d4dac-5617-4dbf-a8b8-4f281f4ac2a4/scratch/GRDomainPlanScratch.lean` containing the minimal supporting definitions (`openBox`, `closedBox`, `boxFaceOpen`, `boxFaceMeasure`, `boxBoundaryMeasure`, `boxNormal`, `fold1D`, `boxFold`) and all 28 proposed theorem statements across 5 deliverable groups (`BOX-MODEL-MEASURES`, `BOX-DIVERGENCE-IBP`, `BOX-SOBOLEV-TRACE-POINCARE`, `BOX-REFLECTION-EXTENSION`, and `BOX-REDUCTION-GR`), plus a coordinatewise Lipschitz certificate (`boxFold_lipschitz`).
   - Verified with `lake env lean` in `~/WorkLocal/lean4mfg/delegated/GR-DOMAIN-PLAN` that all definitions and `sorry`-stubbed theorem statements compile cleanly (exit code `0`, only expected `declaration uses 'sorry'` warnings).
   - Recorded all 28 theorem statements, readable math statements, textbook citations (`EvansGariepy2015`, `Evans2010`, `Brezis2011`, `GilbargTrudinger2001`, `Lieberman1996`), and five neutral observations on paper imprecisions in `docs/GR_DOMAIN_PLAN.md`.

## What I Am Unsure Of

- Whether downstream consumers of `box_coarea_lipschitz` (`GR-BOX-COAREA`) in Section 6 of Gomes–Ricciardi will prefer a full coarea equality against `(d - 1)`-dimensional Hausdorff measure $\mathcal{H}^{d-1}$ or whether an upper/lower integral bound for level-set truncations in `BoxSobolevH1` suffices once `GR-SECTION-6-PLAN` is completed. Both options are flagged in `docs/GR_DOMAIN_PLAN.md`.

## What Surprised Me

- Mathlib's `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` (`Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean:267`) is already remarkably general: it allows countable exceptional sets where differentiability fails and only requires `IntegrableOn` of the partial derivatives on the closed box, making the bridge from coordinate-face integrals to `boxFaceMeasure` in `EuclideanSpace ℝ (Fin (n + 1))` very clean via `volume_preserving_piFinSuccAbove`.
- Replacing the paper's cell-by-cell recursive reflection across hyperplanes $H_{n,i}$ (lines 2366–2372) by the explicit closed-form 1D triangle-wave folding map `fold1D` completely eliminates the corner/edge ordering obligation on $\partial R_n \cap \partial R_{n'}$ and gives a 1-line proof that the reflected Hamiltonian $\bar H(x, p) = H(\operatorname{boxFold} I\,x, p)$ satisfies `item6.5` globally on $\mathbb{R}^d$ with the same constant $C$.

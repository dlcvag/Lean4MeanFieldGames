# Report: EG-APPROX-DIFFERENTIABILITY-CONTRACT

## Files written

### Definition notes (`vault/AnalysisBase/Lp/`, no `challenge`)
- `vault/AnalysisBase/Lp/Has-Approx-FDeriv-At.md` — `AnalysisBase.Lp.HasApproxFDerivAt`
- `vault/AnalysisBase/Lp/Approx-Differentiable-At.md` — `AnalysisBase.Lp.ApproxDifferentiableAt`, `AnalysisBase.Lp.HasApproxFDerivAt.approxDifferentiableAt`

### Theorem notes (`vault/AnalysisBase/Lp/`, no `challenge` — blocked by definitions outside `Spec/` and `Interface/`)
- `vault/AnalysisBase/Lp/Approx-FDeriv-Unique.md` — `AnalysisBase.Lp.HasApproxFDerivAt.unique`
- `vault/AnalysisBase/Lp/Approx-FDeriv-Zero-Set-NullMeasurable.md` — `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero_of_nullMeasurableSet`
- `vault/AnalysisBase/Lp/Approx-FDeriv-Zero-Set.md` — `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero`, `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero_of_eq_zero`
- `vault/AnalysisBase/Lp/Approx-FDeriv-Zero-Of-Eq-Zero-AE.md` — `AnalysisBase.Lp.ae_eq_zero_of_hasApproxFDerivAt`
- `vault/AnalysisBase/Lp/Has-Approx-FDeriv-At-Iff-Has-Approx-Limit.md` — `AnalysisBase.Lp.hasApproxFDerivAt_iff_hasApproxLimit`

## Blocking definitions, unlisted companion results, and missing notes

- **Blocking definitions:** `AnalysisBase.Lp.HasApproxFDerivAt` and `AnalysisBase.Lp.ApproxDifferentiableAt` are defined in `lean/AnalysisBase/Lp/ApproximateDifferentiability.lean`, and `AnalysisBase.Lp.HasApproxLimit` is defined in `lean/AnalysisBase/Lp/ApproximateLimits.lean`, all outside `Spec/` and `Interface/`.
- **Not created: `Challenges/AnalysisBase/Lp/ApproximateDifferentiability.{lean,json}`:** every theorem in `ApproximateDifferentiability.lean` references `HasApproxFDerivAt` (and `hasApproxFDerivAt_iff_hasApproxLimit` also references `HasApproxLimit`), so no theorem can be placed in a standalone challenge until those definitions move into `Spec/`.
- **Additional public companion lemmas without note names in the packet:**
  - `AnalysisBase.Lp.HasFDerivAt.hasApproxFDerivAt` (suggested note name: `Has-FDeriv-At-Has-Approx-FDeriv-At`)
  - `AnalysisBase.Lp.HasApproxFDerivAt.approxContinuousAt` (suggested note name: `Has-Approx-FDeriv-At-Approx-Continuous-At`)
- **Missing upstream definition note:** `AnalysisBase.Lp.HasApproxLimit` does not yet have a vault note in `vault/AnalysisBase/Lp/`, so `Has-Approx-FDeriv-At-Iff-Has-Approx-Limit.md` could not wikilink to it.
- **Missing bibliography keys:** None (`evansgariepy2015` is present in `bibliography/mfgv10_nn.bib`).

## Checks run

- No challenge modules were created (all theorem signatures are blocked by definitions outside `Spec/` and `Interface/`), so no `lake build` was run.

## Fidelity, vacuity, and uncertainties

- All seven notes match Evans and Gariepy (2015), Definition 6.1 and Theorem 6.3, printed pp. 262–263, with the Vitali-set obstruction to unmeasurable zero sets accurately reflected in `ae_hasApproxFDerivAt_zero_of_nullMeasurableSet` vs. `ae_eq_zero_of_hasApproxFDerivAt`.
- No uncertainties.

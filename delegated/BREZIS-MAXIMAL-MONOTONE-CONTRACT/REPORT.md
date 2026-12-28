# Report: BREZIS-MAXIMAL-MONOTONE-CONTRACT

## Files written

### Definition notes (`vault/AnalysisBase/Monotone/`, no `challenge`)
- `vault/AnalysisBase/Monotone/Monotone-Linear-Operator.md` — `AnalysisBase.Monotone.IsMonotoneLinear`
- `vault/AnalysisBase/Monotone/Maximal-Monotone-Linear-Operator.md` — `AnalysisBase.Monotone.IsMaximalMonotoneLinear`
- `vault/AnalysisBase/Monotone/Monotone-Resolvent.md` — `AnalysisBase.Monotone.monotoneResolvent`
- `vault/AnalysisBase/Monotone/Yosida-Approximation.md` — `AnalysisBase.Monotone.yosidaApprox`

### Theorem notes (`vault/AnalysisBase/Monotone/`, no `challenge` — blocked by definitions outside `Spec/` and `Interface/`)
- `vault/AnalysisBase/Monotone/Maximal-Monotone-Dense-Closed-Resolvent.md` — `AnalysisBase.Monotone.IsMaximalMonotoneLinear.dense_isClosed_and_resolvent`
- `vault/AnalysisBase/Monotone/Yosida-Approximation-Properties.md` — `AnalysisBase.Monotone.IsMaximalMonotoneLinear.yosidaApprox_properties`
- `vault/AnalysisBase/Monotone/Maximal-Monotone-Symmetric-Is-Self-Adjoint.md` — `AnalysisBase.Monotone.IsMaximalMonotoneLinear.isSelfAdjoint_of_isFormalAdjoint`

## Blocking definitions and left-out challenges

- **Blocking definitions:** All four definitions `AnalysisBase.Monotone.IsMonotoneLinear`, `AnalysisBase.Monotone.IsMaximalMonotoneLinear`, `AnalysisBase.Monotone.monotoneResolvent`, and `AnalysisBase.Monotone.yosidaApprox` are defined in `lean/AnalysisBase/Monotone/MaximalMonotoneLinear.lean`, outside `Spec/` and `Interface/`.
- **Not created: `Challenges/AnalysisBase/Monotone/MaximalMonotoneLinear.{lean,json}`:** both theorems (`dense_isClosed_and_resolvent`, `yosidaApprox_properties`) reference `IsMaximalMonotoneLinear` and `monotoneResolvent` (and the second also references `yosidaApprox`).
- **Not created: `Challenges/AnalysisBase/Monotone/MaximalMonotoneAdjoint.{lean,json}`:** `isSelfAdjoint_of_isFormalAdjoint` references `IsMaximalMonotoneLinear`.
- **Unlisted headline results:** None.
- **Missing bibliography keys:** None (`brezisFunctionalAnalysisSobolev2010` is present in `bibliography/mfgv10_nn.bib`).

## Checks run

- No challenge modules were created (all three theorem signatures are blocked by definitions outside `Spec/` and `Interface/`), so no `lake build` was run.

## Fidelity, vacuity, and uncertainties

- All seven notes match Brezis (2011), Sections 7.1 and 7.4 (Definitions on pp. 181–182, Proposition 7.1 on p. 181, Proposition 7.2 on pp. 182–183, Proposition 7.6 on p. 193).
- Checked non-vacuity of `monotoneResolvent` (two-sided inverse equations explicitly asserted in Proposition 7.1(c)), `yosidaApprox` (all theorems require `0 < lam` or filter along `𝓝[>] (0 : ℝ)`), and `IsSelfAdjoint A` (density of `A.domain` ensures `A.adjoint` takes its genuine Hilbert-adjoint branch).
- No uncertainties.

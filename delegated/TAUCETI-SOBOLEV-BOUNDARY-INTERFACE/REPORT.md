# Report: TAUCETI-SOBOLEV-BOUNDARY-INTERFACE

## Result

`lean/AnalysisBase/Interface/SobolevBoundary.lean` (977 lines, namespace `AnalysisBase.Sobolev`)
builds through the slot with `lake build AnalysisBase.Interface.SobolevBoundary`: "Build completed
successfully (9196 jobs)", no errors, no `sorry`. It has 88 declarations: 18 `abbrev`s and 70
`theorem`s, each proved by applying the named upstream declaration. Verdicts per result and the
table for targets (a)–(f) are in `docs/proposals/TAUCETI-SOBOLEV-BOUNDARY-INTERFACE.md`.

## New definitions (all `abbrev`s of TauCeti; need the owner's approval)

`normalHalfSpace`, `normalEpigraph`, `w1p_contDiffComp`, `w1p_posPartAboveOfMemLp`,
`w1p_posPartAbove`, `w1p_restrictL`, `w1p0_extendByZeroL`, `w1p_contDiffSMul`, `w1p_localizeL`,
`w1p_hyperplaneTrace`, `w1p_extendByReflectionL`, `w1p_halfSpaceTrace`, `w1p_halfSpaceTraceOne`,
`w1p_normalEpigraphEquivL`, `w1p_normalEpigraphTrace`, `w1p_normalEpigraphExtensionL`,
`w1p_compMeasurePreservingL`, `w1p_compL`.

## TauCeti modules imported

`W1p.{ChainRule, Truncation, LevelSet, Restriction, Extension, Multiplication, CompactSupport,
Density, VanishingBoundary, Localization, MeasurePreserving, ChangeOfVariables,
PreciseRepresentative, InteriorMorrey, DirichletGrowth}`,
`Trace.{HalfSpace, Hyperplane, Extension, Kernel, IntegrationByParts, Multiplication,
Epigraph.Basic, Epigraph.Extension}`, `Poincare.Wirtinger.{W1p, DeGiorgi}`, `Wkp.Laplacian`,
`WeakDeriv.Divergence`, `RellichKondrachov` (all under `TauCeti.Analysis.Sobolev`). All were built
in the shared store.

## Narrower or absent

* Traces: only `p = 1` (`L¹`, half-space) and `p = 2` (`L²`, half-space and Lipschitz graph region),
  against Lebesgue measure on the parameter space `E`, not surface measure. No other `p`; no
  bounded Lipschitz domain or chart gluing.
* Truncation needs `k ≥ 0` and `p < ∞` (`posPartAboveOfMemLp` handles other `k` given `Lᵖ`).
* Composition only for `C¹` functions with bounded derivative and `F 0 = 0`; merely Lipschitz absent.
* `T((u-k)⁺) = (Tu-k)⁺`: absent.
* Poincaré with mean: bounded convex sets and balls, `Lᵖ` norm on the left, never the Sobolev
  exponent. De Giorgi's isoperimetric inequality: all `1 ≤ p ≤ ∞`.
* Hölder: interior or whole space only, through the precise representative.
* `compL` needs a lower Jacobian bound; `W_0` preservation only for measure-preserving maps and
  graph flattening.
* `∫ |Du|² = -∫ u Δu`: only the test-function identities; the density step is absent.
* Rellich: only on `W_0^{1,p}`.

## Unsure

* The proofs are bare applications; I did not check readability of every unfolded upstream
  statement for a reader (the proposal names the definitions needed).
* Docstring wording for the `narrower` items is brief; an auditor should compare each restated
  hypothesis with upstream (the generated text was copied from the source with TauCeti names
  qualified and `∞` on `ENNReal` written `⊤`).

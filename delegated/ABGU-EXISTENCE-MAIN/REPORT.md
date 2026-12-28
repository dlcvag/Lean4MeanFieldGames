# Report: ABGU-EXISTENCE-MAIN

## Proved
`RankingMFPChallenge.Theorems.existence_weak` (Theorem 1.6), with exactly the challenge's
signature, in `Existence/Main.lean`, and `MainTheorems.lean`, which imports the modules of the six
targets (nothing is restated, as a second declaration would clash). The five other targets exist
with the challenge's signatures (checked textually). `lake build` of both modules passes, with no
`sorry`; `mfg.py preflight` finds no problem. `mfg.py check` was not run here.

## Proof, following the paper
Corollary 3.17 (`exists_regOperator_vi`) with `ε_k = 1/(k+1)`, Corollary 3.20
(`exists_compactness_limit`), traces by the library's Theorem 3.5 (`exists_rectangle_bv_traces`,
turned into an `IsBVRect`), Proposition 3.21 (`traceTemp_traces_zero`, `traceLat_lateral`), then the
homogenization: `main_isBVRect_add` for `φ = ψ + φ⁰` and `main_weak_inequality` from
`minty_inequality` with `η̃ = η - φ⁰`.

## Sign check
Proposition 3.22 after the change of variables matches Definition 1.4 exactly: `F̃_j = -F_jAlong`,
`F̃_m = F_mAlong`; the `φ⁰` terms move between the bulk integral and the integral against
`φ⁰_t dz`, `φ⁰_x dz` and cancel; `L(0,0) ∫φL` and `-(L(1,0)+1) ∫ψ(·,1) = (L(1,0)+1) ∫(1-φR)` with
`φR = ψ(·,1) + 1`. No finding against `IsWeakSolution`.

## Deviations
None in the argument. `μ_t`, `μ_x` are built as `D ψ + (φ⁰_t dz)` via `withDensityᵥ`.

## Library gaps (reusable, not in the library)
Private lemmas of `RectangleDerivative.lean` / `RectangleTrace.lean` (integral of a function against
a signed measure through its Jordan decomposition, additivity, density) were copied as
`main_integral_eq`, `main_integralSigned_add`, `main_density`, with `main_jordan_compl`. A public
version in `AnalysisBase` would remove the copies.

## New definition
`mainRho` (an abbreviation for `(volume.restrict Ω).withDensityᵥ g`).
`set_option backward.isDefEq.respectTransparency.types false` is used, as in the library's BV files.

## Unsure
Nothing known open. Warnings only (a deprecated name `VectorMeasure.add_apply`).

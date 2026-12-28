# Clean-room plan: results suggested by na0b/phigherorder-lean

Group `PHO-CLEANROOM`, 19 tasks, written on 30 November 2026.

## Origin

[na0b/phigherorder-lean](https://github.com/na0b/phigherorder-lean), commit `9ae7a4c737bda5ce0a2efa17a1a95a36f1c6f894` (19 November 2026, Apache 2.0, Lean v4.33, Mathlib only), formalizes Theorem 1.1 of

> J. J. Manfredi, A. Sobral, E. V. Teixeira and J. M. Urbano, *Higher-order estimates for p-harmonic functions in the plane*, arXiv:2611.24842 (2026).

That theorem is the uniform interior `C^{k,β}` estimate for planar p-harmonic functions with `1 < p < 2` and `k + β < s(p)`. Six results from the literature are taken as hypotheses (`LewisRigidityInput`, `FirstOrderEstimateInput`, `IMRegularityInput`, `SmoothAwayFromCriticalInput`, `DivFormSchauderInput` and `LocalBoundednessInput`). Everything else, about 7,900 lines in 60 files, is proved.

A survey on 30 November 2026 compared it with `lean/` and TauCeti. Its general lemmas fill gaps in our library: the p-Laplacian, `C^{m,κ}` calculus for iterated derivatives, multivariable Taylor polynomials and polynomial jets, integration by parts for functions that are only `C¹` on an open set, and locally uniform Arzelà–Ascoli. Its six hypotheses mark results that neither project proves. The `Holder` chapter in `book/structure.toml` had no content.

## Protocol

The owner asked for a **clean-room implementation**.

1. **Specifications.** Claude surveyed the repository's README and the statements of its declarations, not their proofs, and wrote the task briefs in `delegated/PHO-*/TASK.md` as mathematics. The briefs often state more general versions than the surveyed code: any dimension instead of the plane, any `p > 1` instead of `1 < p < 2`, `C²` or `C^m` instead of `C^∞`, and no continuity built into the definition of p-harmonic.
2. **Implementation.** Workers on every task except the last must not open, clone, fetch, search or read the repository or its blueprint, or search for its declaration names. They work from the briefs, the cited literature, Mathlib and TauCeti. Each brief says so.
3. **Attribution.** No code is adapted, so there's no `NOTICE.md` row. Every module the group creates ends its docstring with a paragraph saying the choice of results was suggested by na0b/phigherorder-lean (commit `9ae7a4c`) and that the implementation is independent. Every task record has `source = "new, clean room after na0b/phigherorder-lean@9ae7a4c"`.
4. **Comparison.** The last task, `PHO-CLEANROOM-COMPARISON`, depends on all the others. Only that task reads the other repository. It writes `docs/comparisons/PHIGHERORDER.md`: a declaration-by-declaration table, generality, proof routes and lengths, which of the six cited inputs we now prove, a check of the clean room itself, and findings on either side. Nothing is posted upstream without the owner.

## Tasks

| Task | Chapter | Covers, in the surveyed repository | Depends on |
|---|---|---|---|
| `PHO-C1-WEAK-DERIVATIVE-OPEN` | AnalysisBase/Sobolev | `ClassicalGradIsWeakGrad`, `DirectionalIntegrationByParts`, `TestFunctionGradientIntegral`, `AffineTestFunctionPullback`, `VanishingOffTsupport` | |
| `PHO-TAYLOR-REMAINDER` | AnalysisBase/Holder | `TaylorPoly`, `TaylorPolyDeriv`, `TaylorRemainder`, `TaylorVanishingDecay`, `TaylorPolyRescale`, `TaylorPolyAffine`, `IteratedDerivAlongRay` | |
| `PHO-POLYNOMIAL-JETS` | AnalysisBase/Holder | `PolyDiagonalJetRigidity`, `VanishingOnUnitBallKillsJets`, `PolyInverseEstimate`, the polarization in `Main`'s diagonal form | Taylor |
| `PHO-HOLDER-JET-PRODUCT` | AnalysisBase/Holder | `JetSumBounds`, `JetHolderDescent`, `BilinearPairingBounds`, `BilinearPairingLeibnizStep`, `GradientFieldOrderShift`, `IteratedFDerivShiftTwoPoint` | |
| `PHO-HOLDER-JET-COMPOSITION` | AnalysisBase/Holder | `CoeffFieldBounds`, `CoeffFieldFromScalarBounds` | product |
| `PHO-LOCALLY-UNIFORM-ASCOLI` | AnalysisBase/FunctionalAnalysis | `JetLocalCompactness`, `UniformDelta` | |
| `PHO-SCALE-ITERATION` | AnalysisBase/Holder | `IterationSequence`, `IterationDichotomy` | |
| `PHO-P-LAPLACE-FLUX` | PDEBase/Elliptic | `PFlux`, `PFluxContinuity`, `FluxJacobian`, `FluxJacobianIsDeriv`, `FluxJacobianElliptic`, `FluxJacobianAnnulusEllipticity` | |
| `PHO-P-HARMONIC-BASICS` | PDEBase/Elliptic | `IsPHarm`, `PHarmRestrict`, `PHarmUnionExhaustion`, `PHarmNormalize`, `PHarmWeakGradClassical`, `PHarmClassicalGradient`, `NormalizedWeakGradient` | weak derivative, flux |
| `PHO-P-HARMONIC-STABILITY` | PDEBase/Elliptic | `PHarmLimit` | basics |
| `PHO-P-HARMONIC-LINEARIZATION` | PDEBase/Elliptic | `DifferentiatedEqn`, `IsLinearDivSol` | basics, composition |
| `PHO-DIVFORM-SCHAUDER-C1ALPHA` | PDEBase/Elliptic | the case `j = 0` of the hypothesis `DivFormSchauderInput` | linearization, iteration |
| `PHO-DIVFORM-SCHAUDER-HIGHER` | PDEBase/Elliptic | the hypothesis `DivFormSchauderInput`; `BootstrapRound`, `FluxFieldBootstrapRound` | C^{1,κ}, composition |
| `PHO-P-HARMONIC-HOLDER-CONTINUITY` | PDEBase/Elliptic | the hypothesis `LocalBoundednessInput`; the continuity built into `IsPHarm` | basics, iteration |
| `PHO-P-HARMONIC-SMOOTH-NONCRITICAL` | PDEBase/Elliptic | the hypothesis `SmoothAwayFromCriticalInput`; `Noncritical` in part | linearization, higher Schauder |
| `PHO-LEWIS-POLYNOMIAL-RIGIDITY` | PDEBase/Elliptic | the hypothesis `LewisRigidityInput` | basics, polynomial jets |
| `PHO-P-HARMONIC-C1ALPHA` | PDEBase/Elliptic | the hypothesis `FirstOrderEstimateInput` | Hölder continuity, stability, Ascoli, C^{1,κ} |
| `PHO-IWANIEC-MANFREDI` | PDEBase/Elliptic | the hypothesis `IMRegularityInput` (research-scale) | C^{1,α}, smoothness |
| `PHO-CLEANROOM-COMPARISON` | | the comparison, after everything else | all |

The comparison checks this mapping and doesn't take it on trust.

The paper-specific part of the repository, Sections 2 and 3 of the paper (`Rigidity`, `Noncritical`, `Scales`, `IterationStep`, `Approximation`, `JetBounds`, `HolderFromJets` and `Main`), is not in this group. Formalizing Theorem 1.1 itself would be a Part III paper package, and that is the owner's decision once the comparison shows which of its inputs we prove.

## Assignment and order

The first eighteen tasks are assigned to `antigravity`, with priorities 150 to 167. That puts them after the current queue, and puts the AnalysisBase foundations ahead of the PDE tasks. The authors and auditors then come from different model families from the specification's author (Claude). The comparison is assigned to `claude`, at priority 170. The owner can change either assignment.

`PHO-P-HARMONIC-C1ALPHA` and `PHO-IWANIEC-MANFREDI` are long. Their briefs allow a first milestone (the plane, or `p ≥ 2`) and splitting into follow-up tasks.

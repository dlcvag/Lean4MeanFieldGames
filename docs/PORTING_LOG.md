# Porting log

**Note, 17 November 2026.** The two EllipticPDE rows below record ports that were later removed and re-proved, by the owner's decision of that day. See `NOTICE.md` and section 14 of `plan.md`.

Measured results of porting, so that estimates rest on evidence. Lines come from each worker's report in `delegated/<ID>/REPORT.md`, which is also where the Mathlib replacements are listed.

| Source | Lean version | Source lines | Errors as copied | Fixes needed | Lines kept |
|---|---|---:|---:|---|---:|
| `LpSpaces/Clarkson.lean` | v4.29.0 to v4.35.0 | 671 | 2 | One API change, at both errors: `eLpNorm_eq_eLpNorm'` now takes a measurability argument. | 398, including a new 8-line result. The `1 ≤ p ≤ 2` part is dropped, as it doesn't give uniform convexity |
| `LpSpaces/LpDuality*` and `StationaryMFG/Periodic/LpDuality*`, delegated to Codex | v4.29.0 and v4.30.0-rc2 to v4.35.0 | 4,957, including reference files and duplicates | Not measured | `MemLp` is now `eLpNorm < ∞`, and `SimpleFunc.toLp` replaced the old lifting | 695, a refactor onto Mathlib |
| `LpSpaces/MinkowskiIntegral.lean`, delegated to Antigravity | v4.29.0 to v4.35.0 | 482 | 6 | `zero_le` now takes an implicit argument (4 errors), `mul_le_mul_right'` is gone, and `simpa` no longer unfolds `∘` | 161, a refactor onto Mathlib |
| `LpSpaces/YoungConvolution.lean`, delegated to Antigravity | v4.29.0 to v4.35.0 | 742 | Not measured | `MemLp` is now `eLpNorm < ∞`, and `enorm_convolution_le` needs explicit exponents | 362, generalized: the source has `[0, ∞]`-valued functions and finite exponents on $\mathbb{R}^d$, and the target has `MemLp` inputs and exponents in $[1, \infty]$ on a group |
| `LpSpaces/LpInterpolation.lean`, delegated to Antigravity | Older, to v4.35.0 | 272 | 17, mostly in dropped wrapper corollaries | `MemLp` is now `eLpNorm < ∞`, and `eLpNorm_eq_lintegral_rpow_enorm_toReal` now takes a measurability argument | None: a new 73-line proof replaces the source's, and includes `∞` |
| `StationaryMFG/Monotone/`, 9 files, delegated to Antigravity | v4.30.0-rc2 to v4.35.0 | 2,105 | 1, from the probe below | `continuous_samplePayoff_right` got stuck on a typeclass, `Set.Finite.isCompact_convexHull` needs its field named, `stdSimplex` is deprecated, and some names changed | 470, a refactor onto Mathlib. `exists_strong_vi` has no source theorem |
| `StationaryMFG/Periodic/` and `LpSpaces/LpReflexive.lean`, 5 files, delegated to Antigravity | To v4.35.0 | 1,296 | Not measured | `simpa` needed local abbreviations named, and `ContinuousLinearMap.zero_apply` is deprecated | 282, a refactor onto Mathlib. `reflexive_of_isClosed` has no source counterpart |
| `EllipticPDE/lean/EllipticPdes/Existence/ClassicalMaximum.lean` at `0ccb4cf`, delegated as `ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE` | To v4.35.0 | 990 | Not measured | See `delegated/ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE/REPORT.md` | 763, adapted: private helpers, and conclusions on `closure U` and `frontier U` |
| `EllipticPDE/lean/EllipticPdes/Embedding/RayIntegral.lean` and `Morrey.lean` at `0ccb4cf`, with `DeGiorgi/Poincare.lean`, delegated as `C1-MORREY-POINCARE-BALL` | To v4.35.0 | 1,494 in EllipticPDE, and part of the 1,771 of `DeGiorgi/Poincare.lean` | Not measured | See `delegated/C1-MORREY-POINCARE-BALL/REPORT.md` | 1,051, adapted to $C^1$ functions on balls |

Errors as copied means the file compiled with only its import replaced by `import Mathlib`.

`LpSpaces/Clarkson.lean` had unusually few dependencies, so it's probably an easy case. This doesn't measure refactoring, or files built on `MemLpOn` and `eLpNormOn`.

**A general change to expect.** In v4.35.0, `MemLp f p μ` is just `eLpNorm f p μ < ∞`, and `eLpNorm` is `∞` for a function that isn't almost everywhere strongly measurable. At v4.30.0-rc2 it was a conjunction. So `⟨hm, hf⟩`, `.1` and `Iff.rfl` proofs break throughout older code. `eLpNorm_add_le` also lost its measurability arguments.

**Probes of `StationaryMFG` at v4.35.0,** from the paper analysis: all of `Monotone/` (2,152 lines) gives 1 error, and the base `Periodic` files through `WeakDerivative` (3,366 lines) give about 30, nearly all from the `MemLp` change among those read.

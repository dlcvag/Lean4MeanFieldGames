# Fidelity comparison: Heat-Kernel-Smoothness-And-PDE

Auditor: codex. Source: `literature/books/foundations/Evans2010.pdf`, Evans, *Partial Differential Equations*, second edition (2010). The cited source pages and Appendix A conventions were inspected before the Lean/challenges. Citation-locating excerpts from the notes were seen first; the premises below were written before examining their complete statements. No other comparison was consulted.

## Source premises recorded first

Evans §2.3.1(a), printed p.46 (PDF p.62), gives Φ(x,t)=(4πt)^{-n/2}exp(−|x|²/(4t)) for t>0 and zero for t≤0, for positive dimension n. The preceding calculation verifies Φ_t−Δ_xΦ=0 at positive time; the formula is positive and smooth there, and the following Gaussian-integral lemma gives spatial integral one for each t>0, hence integrability. Quantifiers: every positive dimension, every t>0, every x∈R^n. Smoothness is jointly in (x,t) on the open upper half-space. No regularity across t=0 is claimed.

Verdict: PASS

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| `heatKernel_pos: n : ℕ` | ruled | Positive dimensions are source-standing; n=0 is the verified extension under plan.md section 14 described below. |
| `heatKernel_pos: x` | source | Every spatial point. |
| `heatKernel_pos: t : ℝ` | source | Arbitrary time. |
| `heatKernel_pos: ht : 0<t` | source | Positive-time domain of the source kernel calculation. |
| `heatKernel_nonneg: n : ℕ` | ruled | Positive dimensions are source-standing; n=0 is the verified extension under plan.md section 14 described below. |
| `heatKernel_nonneg: x` | source | Every spatial point. |
| `heatKernel_nonneg: t : ℝ` | source | Arbitrary time. |
| `heatKernel_nonneg: ht : 0<t` | source | Positive-time domain of the source kernel calculation. |
| `integrable_heatKernel: n : ℕ` | ruled | Positive dimensions are source-standing; n=0 is the verified extension under plan.md section 14 described below. |
| `integrable_heatKernel: t : ℝ` | source | Arbitrary time. |
| `integrable_heatKernel: ht : 0<t` | source | Positive-time domain of the source kernel calculation. |
| `heatKernel_contDiffOn: n : ℕ` | ruled | Positive dimensions are source-standing; n=0 is the verified extension under plan.md section 14 described below. |
| `heatKernel_heat_eq: n : ℕ` | ruled | Positive dimensions are source-standing; n=0 is the verified extension under plan.md section 14 described below. |
| `heatKernel_heat_eq: x` | source | Every spatial point. |
| `heatKernel_heat_eq: t : ℝ` | source | Arbitrary time. |
| `heatKernel_heat_eq: ht : 0<t` | source | Positive-time domain of the source kernel calculation. |
| `heatKernel` definition `n : ℕ` | ruled | Same explicit finite-dimensional extension under plan.md section 14. |
| `heatKernel` definition `x` | source | Spatial variable in the Gaussian formula. |
| `heatKernel` definition `t` | source | Time variable; conclusions use only t>0. |
| Smoothness-function variable `p=(x,t)` | source | Joint spatial/time smoothness on the entire upper half-space. |
| Laplacian summation coordinate `i : Fin n` | source | Trace over all spatial coordinate directions. |

## Source against note and Lean

All five named declarations were inspected in `lean/PDEBase/Parabolic/HeatCauchy.lean` at lines 52, 58, 63, 127 and 216, together with the actual definition in `lean/PDEBase/Spec/Parabolic/Heat.lean:33`. Positivity, nonnegativity and spatial integrability are for every positive t; smoothness is joint on `{(x,t):t>0}`; the PDE is the time derivative minus the trace of the spatial Hessian. These agree with the Statement and the Gaussian calculation and integral lemma in Evans p.46. The unit-mass identity itself is not falsely listed as one of the five conclusions. `ContDiffOn ℝ (⊤ : ℕ∞)` means C∞, matching the note, not an unintended analyticity claim.

Evans's kernel is zero for t≤0; the note explicitly discloses that the project has instead totalized the algebraic Gaussian formula, and that all conclusions here use t>0. This difference cannot affect any of the five statements. The claim concerns the positive-time fundamental solution and does not assert a globally distributional identity across t=0. The note's stale sentence that the kernel has no definition note and lies outside Spec is contradicted by its existing link and current source location; the movement is logged in `docs/SPEC_CHANGES.md` and does not change the reviewed formula.

Constants and witnesses: there are none chosen in the conclusions. The normalizing constant is exactly (4πt)^{−n/2}, fixed by dimension and time rather than a witness depending on x. Each spatial integrability assertion is for the specified Lebesgue volume.

## Independent proof and explicit dimension extension

For n>0 the Gaussian is positive. Its product Gaussian integral is one, so it is integrable; alternatively direct exponential decay proves integrability without invoking the total integral. On t>0, both 4πt and 4t are positive, the real power and exponential are smooth, and |x|² is a polynomial, giving joint C∞. Direct differentiation gives Φ_t=(|x|²/(4t²)−n/(2t))Φ and each Φ_{x_ix_i}=(x_i²/(4t²)−1/(2t))Φ. Summing yields the PDE. For n=0, the one-point Euclidean space has volume one, |x|=0, Φ=1, the time derivative is zero, and the empty Laplacian is zero. All five assertions still hold. This verifies the disclosed extension in the explicit Euclidean setting allowed by plan.md section 14.

## Definition verdicts, non-vacuity and traps

Body: PASS for the Gaussian on its positive-time meaning domain. Carrier/type: PASS, ordinary real-valued function of a finite-dimensional Euclidean point and time. Representative independence: PASS, no quotient or choice of representative occurs. Characterization: PASS, the displayed formula is the source's normalized positive-time heat kernel, not a predicate merely consistent with being a kernel. Choice dependence: PASS; no `Classical.choose`, no branch choosing an arbitrary solution, and no nonpositive-time fallback is used in a conclusion.

Non-vacuity is immediate at x=0,t=1 in every dimension, including dimension zero. Time positivity excludes zero denominators and nonpositive-base real powers. The proved smoothness guarantees genuine derivatives in the PDE. `integrable_heatKernel` concludes actual Bochner integrability. Its proof deriving integrability from a previously established integral value 1 is logically safe: a nonintegrable integral would be 0, contradicting 1; it is not using an integral identity equal to 0 as a substitute for integrability. The statements are readable direct properties of the kernel and do not substitute a weak helper for the claimed result. None of the compact-support, L∞ duality, vector-target or L¹ weak-compactness traps applies.


## Mechanical coherence and verification scope

`python3 tools/mfg.py coherence` was run read-only by the coordinating auditor. It exited 1 because the built book edition and built status edition are out of date. Its only named warnings concerned the unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters open tasks; it also reported 388 upstream declarations without notes in aggregate. It emitted no warning naming this statement and no nullary-Prop warning. The statement and every project-defined object it uses were inspected for hidden assumptions; no fixed zero-argument proposition is assumed here. This is a source/statement fidelity audit, not a fresh compilation or kernel replay. No audit/approval command, source edit or git-writing command was run.

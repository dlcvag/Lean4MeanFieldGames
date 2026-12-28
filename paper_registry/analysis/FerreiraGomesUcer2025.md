# Ferreira–Gomes–Üçer: what bringing it into Lean4MFG would take

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, byte-identical to `stationary MFG/Source/` by `diff`. Sibling pinned at Lean/Mathlib v4.30.0-rc2. Nothing outside the scratchpad was changed.

**Bottom line.** The full port is large but cheaper than the raw line count suggests. The sibling has 265,032 lines, the three endpoints import 256,867, and their proofs actually use 4,179 declarations spanning about 137,800 lines. If Theorem 1 is derived from Theorem 2 at τ=0, which Remark `rem:hierarchy` allows, about 91,000 remain. Only about 11,000 of those are general theory (Parts IA/IB); the rest is Part III proof code. No compact embedding is used anywhere.

**How the sizes were measured.** I loaded the sibling's compiled `.olean` files under v4.30.0-rc2 and walked the constants used in each endpoint's type and proof, restricted to `StationaryMFG` modules. "Declaration lines" sums declaration source ranges, so comments and whitespace between declarations don't count. Scripts: `Closure.lean`, `Closure2.lean` in the scratchpad.

## 1. Main results

All three: first-order (no Laplacian), discounted, stationary, on the torus 𝕋^d, any d ∈ ℕ, for system `smfg`: −u − H(x,Du,m) + V = 0, m − div(m D_pH(x,Du,m)) − 1 = 0. Exponents (`eq:gamma`): β̄ = β+1, γ̄ = α(β+1)/β. Always V ∈ L^{β̄′}(𝕋^d). These are existence results only; uniqueness is explicitly not pursued.

| Label | Assumptions | Conclusion |
|---|---|---|
| `thm:main-simple.power.growth` | `onH.monotone`, `onH.powergrowth` | A strong solution (`def:strong`) (m,u) ∈ L^{β̄} × W^{1,γ̄} |
| `thm:main-congestion.growth` | `onH.monotone`, `onH.congestiongrowth` | A strong solution in the same spaces; H may be +∞ at m=0, and the limiting flux need not vanish |
| `thm:main-weak.power.growth` | `onH.monotone`, `onH.weakgrowth` | A weak solution (`def:weak`, tests in L^∞ × W^{1,∞} with ess inf μ > 0) in the same spaces |

Supporting: `thm:monotone.abstract-weak`, in a reflexive Banach space X with K convex nonempty and A: K → X′ monotone and coercive, gives u ∈ K̄ with ⟨A[v], v−u⟩ ≥ 0 for all v ∈ K. Its proof uses Debrunner–Flor on polytopes.

**Assumptions** (quantified for a.e. x and all p, all m>0 unless noted):

- (H1) `a:regularityH`: H measurable; (p,m) ↦ H and (p,m) ↦ D_pH continuous on ℝ^d×ℝ⁺ for a.e. x.
- (H2) `a:Hat0`: lim_{m→0⁺} H exists in ℝ∪{∞}. It follows from monotonicity (`rmk:cxty`).
- (H3) `a:mDpHat0`: lim_{m→0⁺} m D_pH exists in ℝ^d, and the extension J is continuous on ℝ^d×ℝ⁺₀.
- `onH.monotone` (`hmon`): H1 and (−H₁+H₂)(m₁−m₂) + (m₁D_pH₁−m₂D_pH₂)·(p₁−p₂) ≥ 0.
- `onH.powergrowth`: H1; C>0, α>1, β>0; H(x,0,m) ≤ −m^β/C + C; |D_pH| ≤ C(|p|^{α−1}+m^{β−β/α}+1); H ≥ |p|^α/C − C(m^β+1).
- `onH.congestiongrowth`: H1, H3, τ∈[0,1]; same upper bound at p=0; |D_pH| ≤ C(1/m+1/m^τ)|p|^{α(1+τ/β)−1} + C(m^{β−β/α}+1/m); H ≥ |p|^{α(1+τ/β)}/(C(m^τ+1)) − C(m^β+1).
- `onH.weakgrowth`: H1; same upper bound at p=0; |D_pH| ≤ f(p,m) for a continuous f; H ≥ |p|^α/C − C(m^β+1).

## 2. Infrastructure needed

Sizes are declaration lines inside the proof closure. Mathlib means v4.35.0. "Not found" means not found by source searches for the obvious names and terms. Sibling paths are under `StationaryMFG/`.

| Prerequisite | Book | State |
|---|---|---|
| Young's inequality for numbers; Hölder for functions | IA Lp | Mathlib `Real.young_inequality`, `MemLp.integrable_mul`; Lean4MFG `AnalysisBase/Lp/Holder.lean` |
| L^q ⊂ L^p on the cube, p ≤ q | IA Lp | Mathlib `MemLp.mono_exponent`; sibling `Periodic/LpInclusion.lean` (79) is a thin layer |
| L^p dual, 1<p<∞, finite measure | IA Lp | Mathlib: not found as an equivalence. Lean4MFG in progress: `AnalysisBase/Lp/Duality*.lean` (695 lines). Sibling `Periodic/LpDuality.lean` (990), `LpDualityRN.lean` (836), specialized to the cube |
| Reflexivity of L^p, 1<p<∞ | IA Lp | Mathlib: no normed reflexivity predicate found. Sibling `IsReflexiveNormedSpace` `Periodic/Reflexive.lean:60`, `lpPer_isReflexive` `Periodic/LpReflexive.lean:82` (227 together). LpSpaces `LpOn.isReflexive` |
| Reflexivity of finite products | IA Lp | Sibling `IsReflexiveNormedSpace.prod` `:116`, `.pi` `:170`, in Reflexive.lean |
| Separable dual of L^p and products | IA Lp | Sibling `Periodic/Separability.lean` (198) |
| Bounded sequences have weakly convergent subsequences, reflexive X with separable dual | IA Lp | Sibling `weakSeqCompact_of_bounded_reflexive` `Periodic/WeakCompactness.lean:84` (106). Eberlein–Šmulian not found in Mathlib |
| Banach–Alaoglu, Mazur, weak closure compactness | IA Lp | Mathlib `WeakDual.isCompact_closedBall`, `Convex.toWeakSpace_closure`, `NormedSpace.isCompact_closure_of_isBounded`. The last may shorten sibling `Monotone/WeakTopology.lean` (124) |
| Unit cube, periodic functions, cube integral | IA Domains | Sibling `Periodic/{Basic,UnitCube,Integral}.lean` (173). Mathlib offers only the bridge: `UnitAddTorus`, `measurePreserving_equivPiIoc`. Subject to the torus trial |
| Smooth periodic tests; ∫∂ᵢφ = 0 on the cube | IA Domains | Sibling `Periodic/TestFunctions.lean` (100). Mathlib's integration by parts (`integral_bilinear_fderiv_right_eq_neg_left_of_integrable`) needs integrability on all of the space, so it isn't the periodic statement |
| L^p translation continuity on the torus, 1≤p<∞ | IA Domains | Sibling `tendsto_eLpNormPer_translation_sub` `Periodic/Translation.lean:326` (300) |
| Periodic mollification and its L^p convergence | IA Domains | Sibling `Periodic/Mollifier.lean` (794), `BumpKernelPeriodization.lean` (905). Depends on the sup norm per `LP_INVENTORY.md`. Mathlib's `Lp.dense_hasCompactSupport_contDiff` is non-periodic |
| Weak derivative on the torus, uniqueness | IA Sobolev | Sibling `HasWeakDerivPer`; `unique` `Periodic/WeakDerivative.lean:1062` (1,135). Mathlib `ae_eq_zero_of_integral_contDiff_smul_eq_zero` may help |
| W^{1,p}(𝕋^d) and its Banach form | IA Sobolev | Sibling `MemSobolevPer`, `SobolevPerLp` in `Periodic/Sobolev.lean` (849). The latter is the ambient product L^p×(L^p)^d, not the graph. Mathlib's `TemperedDistribution.MemSobolev` is a Bessel-potential space of tempered distributions on the whole space, so it doesn't apply |
| Weak limits keep the weak-gradient relation | IA Sobolev | Sibling `hasWeakDerivPer_of_weak_limit` `Periodic/Sobolev.lean:202` |
| Smooth periodic functions dense in W^{1,p}, 1≤p<∞ | IA Sobolev | Sibling `SmoothPeriodic.denseInSobolevPer` `Periodic/Sobolev.lean:375` |
| Poincaré–Wirtinger on the torus, W^{1,p}, 1≤p<∞ | IA Sobolev | Sibling `poincareWirtinger` `Periodic/SobolevPoincare.lean:2741`, `_AEPeriodicRep` `:3254` (1,992+196). Needs periodic representatives and a proved instance `AxisMixMeasureHypothesis`. Not found in Mathlib |
| Rellich, Sobolev embeddings, Aubin–Lions, Schauder | IA/IB | **Not needed.** No mention in the paper or the sibling. Minty plus weak compactness replaces strong compactness |
| Convex function continuous in finite dimension | IA Convex | Mathlib `ConvexOn.continuousOn` and neighbours |
| Continuous subgradient field ⇒ C¹ | IA Convex | Sibling `hasFDerivAt_of_continuous_subgradient_field` `Theorems/InfimalConvolution/Envelope.lean:68`, `HasSubgradientAt` `Kernel.lean:225`. Subgradients not found in Mathlib |
| FTC along lines from a continuous gradient | IA Convex | Sibling `ftc_slice_of_hasFDerivAt_continuous_gradient` `Envelope.lean:166` (177 for the file) |
| Infimal convolution, attainment, minimizer continuity | IA Convex or III | Sibling `Hdelta` `InfConv.lean:40`, `qStar` `:752` (1,109), `Kernel.lean` (1,202). Not found in Mathlib. Stated for the paper's hypotheses, so extracting a general theorem is new work |
| Monotone, coercive, hemicontinuous operators on a set | IA Monotone | Sibling `Monotone/{Operator,Coercive,CoerciveBound,Hemicontinuous}.lean` (79). Not found in Mathlib, whose `Hemicontinuous` concerns set-valued maps |
| Finite-dimensional VI on a polytope (Debrunner–Flor case) | IA Monotone | Sibling `finiteConvexHullWeakVI` `Monotone/FiniteConvexHullWeakVI.lean:466` (372+37), proved from Mathlib's `Sion.exists_isSaddlePointOn` |
| `thm:monotone.abstract-weak` | IA Monotone | Sibling `monotone_abstract_weak` `Monotone/AbstractWeak.lean:160` (254) |
| Hemicontinuity upgrade (`rmk:hemicontinuous-upgrade`) | IA Monotone | Sibling `hemicont_upgrade` `Monotone/HemicontUpgrade.lean:84` (166 file lines). Outside the closure, but the book would want it |
| γ-Laplacian pairing: monotone, hemicontinuous | IB Elliptic or IA Monotone | Sibling `gateauxWpPair` `Solutions/Regularized.lean:90` (825 for the file's closure, with the regularized operator) |
| Extending a weak identity from smooth tests to W^{1,p} | IB FokkerPlanck | Sibling `integralIdentity_extend_to_W1gamma_via_smooth_density` `Periodic/DensityApprox.lean:367` (462) |
| Lasry–Lions consequences: H antitone in m, convex in p, D_pH monotone | II Systems | Sibling `antitone_in_m`, `dpH_monotone_in_p` `Hamiltonian/Monotone.lean`; `Hamiltonian/PaperRegularity.lean` (175) |
| Strong and weak solutions; the MFG operator | II Systems, II Weak | Sibling `Solutions/{Strong,PaperStrong,Weak,MFGOperator}.lean` (about 800). Stated with this paper's right-hand side, so the placement is a judgement call |
| Strong ⇒ weak under extra integrability (`subs:solutions`) | II Weak | Sibling `isWeakSolution_of_extraIntegrability` `Solutions/StrongImpliesWeak.lean:378`. Outside the closure |
| Boundary continuity at m=0 | III | Sibling `Hamiltonian/BoundaryContinuity{Power,Convex}.lean` (215). This fills a step the paper leaves implicit |
| Growth estimates `lem:ADFGU`, `lem:ADFGU.congestion` | III | Sibling `Hamiltonian/Estimates.lean` (2,750), `Hamiltonian/Congestion.lean` (1,356) |
| The three proof chains | III | Sibling `Theorems/`: SimplePower 66,686; Congestion 26,562; InfimalConvolution 25,431 |

In Lean4MFG today, only L^p material exists: 949 lines under `lean/`, with `PDEBase`, `MFG` and `Papers` empty. Everything from "Unit cube" down is missing here.

Note that `plan.md` section 14 lists the Periodic files for L^p only. This paper additionally needs `WeakDerivative`, `Sobolev`, `DensityApprox`, `Poincare` and `SobolevPoincare`, about 4,600 declaration lines.

## 3. Port assessment

**Directories in dependency order.** "Import" is the union of the three endpoints' import closures.

| Directory | Files' lines | Import | Proof closure | Goes to |
|---|---:|---:|---:|---|
| `Monotone/` | 2,105 | 2,105 | 866 | IA Monotone |
| `Periodic/` | 17,445 | 17,445 | 9,936 | IA Lp (about 2,400, mostly replaced by L^p targets), IA Domains, IA Sobolev, a little IB |
| `Hamiltonian/` | 11,231 | 11,231 | 6,654 | Under 300 to II Systems; the rest III |
| `Solutions/` | 3,883 | 3,048 | 1,629 | II Systems, II Weak, III |
| `Theorems/SimplePower/` | 127,540 | 127,540 | 66,686 | III; hemicontinuity and Banach lifts could yield some general lemmas |
| `Theorems/Congestion/` | 62,502 | 55,622 | 26,562 | III |
| `Theorems/InfimalConvolution/` | 39,871 | 39,867 | 25,431 | III; `Envelope` and parts of `Kernel`, `InfConv` to IA Convex |
| `Examples/` | 384 | 0 | 0 | III, needed as non-vacuity evidence |
| **Total** (with 71 lines of top-level stubs) | 265,032 | 256,867 | 137,764 | About 11,000 IA/IB, under 2,000 II, the rest III |

**Closure per theorem:**

| Target | Declarations | Declaration lines |
|---|---:|---:|
| T1 alone | 2,453 | 73,439 |
| T2 alone | 1,687 | 48,268 |
| T3 alone | 1,705 | 59,059 |
| T2 ∪ T3 | 2,704 | 90,962 |
| T1 not in T2 ∪ T3 | 1,475 | 46,802 |
| T3 not in T2 | 1,017 | 42,694 |

**The main saving.** T2 is the cheapest theorem, not T1. Mathematically, A2 implies A3 with τ=0: use J = m D_pH extended by 0, and at τ=0 the lower bound only halves the coefficient. So T1 should follow from T2 by a thin corollary, avoiding 46,802 lines, mostly `SimplePower`. I checked this implication by hand against the two statements, not in Lean. T2 also takes `hVPer`, which T1 doesn't, so the corollary needs a periodization step or a change to T2.

**Import structure needs untangling.** `Periodic` and `Monotone` import each other's modules (`Monotone/WeakTopology` imports `Periodic/Reflexive`, `Periodic/WeakCompactness` imports `Monotone/WeakTopology`), and `Periodic/Reflexive` pulls in `Sobolev`. `Hamiltonian/{Congestion,PaperCoerciveExtension}` import `Theorems/Congestion/PaperCore`. Lean4MFG's gates forbid some of this layering, so these move during the split.

**Encoding issues.**

1. **`MemLp` changed underneath the code.** In v4.35.0, `MemLp f p μ` is just `eLpNorm f p μ < ∞`, and `eLpNorm` is ∞ for a function that isn't a.e. strongly measurable. At v4.30.0-rc2 it was the conjunction. `eLpNorm_add_le` also lost its measurability arguments. So `⟨hm, hf⟩`, `.1`, and `Iff.rfl` proofs break. The sibling has 7,689 `MemLpPer` uses in 74 files and 1,316 `aestronglyMeasurable` uses. `LP_INVENTORY.md` doesn't mention this, and LpSpaces probably has the same exposure, so it's relevant to the current L^p port too.
2. **`Fin d → ℝ` against `EuclideanSpace`.** 29,001 textual occurrences, plus 4,245 of the coordinate dot product. A find-and-replace won't work: `fun i => Du i x` must become `toLp`, `volume` on the cube uses the product structure for Fubini (`Poincare`, `SobolevPoincare`, `Mollifier`), and the mollifier uses sup-norm balls. Direct pi-norm lemma uses are few (122 hits), which is encouraging. `K(q)` already goes through a local `toEucl`, because sup-norm K isn't strictly convex.
3. **Bridge rather than rewrite, at least first.** Mathlib has `PiLp.volume_preserving_toLp` and `ofLp`, and growth constants absorb norm equivalence, since ‖p‖∞ ≤ ‖p‖₂ ≤ √d‖p‖∞. I recommend Part III internals stay on `Fin d → ℝ`, with a transfer theorem to a Euclidean `Spec/` statement. The cost is a coordinate torus layer alongside the Euclidean one IA wants. Section 14's torus trial should decide this before any Sobolev port.
4. **Bare functions.** The sibling works with bare functions and bridges locally to `Lp` for the Banach argument. `MemLpPer` is barred by section 14, and it's literally `MemLp` on the restricted measure, so a mechanical rename should do. The bare/`Lp` bridging is much of the bulk in `SimplePower/Banach*`; that's my reading of samples, not a measurement.
5. **File size.** 49 files in the import closure exceed 1,000 lines. The largest is `Banach/RegularizedSequence.lean` at 42,571, with 24,920 in the closure across 628 declarations. Closure extraction comes first, then splitting. There are 16 `maxHeartbeats` overrides, none set to 0.

**Probes at v4.35.0**, each one concatenated scratch file with imports stripped:

| Probe | Size | Result |
|---|---:|---|
| All of `Monotone/`, with `IsReflexiveNormedSpace` stubbed | 2,152 lines | 25 s. **One error**, a stuck typeclass in a one-line continuity proof at `continuous_samplePayoff_right`, not yet fixed; my first replacement also failed. No deprecations |
| `Basic` + `Periodic/{Basic,UnitCube,Integral,Lp,LpInclusion,TestFunctions,WeakDerivative}` | 3,366 lines | **About 30 errors**, 12 deprecation warnings. Those I read are the `MemLp` change, except for one `Finset.inf'` rewrite. Later errors may be hidden behind these |

These are the only cost evidence. The other 130,000-odd lines haven't been elaborated at v4.35.0.

## 4. Fidelity issues

**Read:** `formalization.yaml`, `docs/PAPER_FIDELITY_PLAN.md`, `formalization-appendix/audit-2026-10-18.md`, the challenge file, the three endpoints and the `Paper.*` hypotheses.

**Resolved in the sibling. Port the corrected versions only.**

- The audit's two major findings were that finite boundary values narrowed T2 and T3, and a hidden `J_zero_at_zero` field excluded nonzero limiting flux. Both are gone from the `*_faithful` endpoints. The separating example H = p⁴/m − m, J = 4p³ is proved to be covered (`Examples/SingularCongestion.lean`, `PaperApplications.lean`).
- Don't carry over `thm_main_*_paper` or `Congestion/Main.lean` as statements. The old bundles (`Hamiltonian.HypothesisPowerGrowth`, `HypothesismDpHat0` with zero flux, `hH0`) survive inside the proofs via internal representatives (`finiteExtension`, `coerciveExtension`). They're acceptable as internals, but must not reach `Spec/`.
- The signatures I read match the paper's hypotheses and the challenge, apart from the items below. All six conclusion clauses are present, including the weak-gradient tie and L^{γ̄} bound on Du, which `MemSobolevPer` alone doesn't give.

**Must be redone or decided in Lean4MFG.** Comparator acceptance doesn't transfer, and it never certified fidelity anyway.

1. **Norm and ambient space.** The sibling explains sup norm against Euclidean norm in prose only. Here it should be a Lean theorem or a Euclidean statement.
2. **Measurability.** The sibling reads "measurable" as Borel on the positive-mass subtype, and says Lebesgue coverage would need a separate representative argument, which doesn't exist. Your call as author: state Borel and disclose it, or prove the bridge. This is the one remaining difference from the paper's wording that could exclude admissible data.
3. **Junk integrals in `def:weak`.** `0 ≤ ∫ …` holds trivially if the integrand isn't integrable, since Lean's integral is then 0. The audit argues in prose that integrability holds for every test pair. I found no Lean lemma stating it, by searching for integrability near `IsWeakSolution`; only `isWeakSolution_of_extraIntegrability` turned up, and that's a different statement. Add one, since Theorem 3 is otherwise exposed to exactly the vacuity the plan guards against. The strong transport clause does assert integrability.
4. **Test densities.** The `Spec` uses an everywhere-positive representative; the paper uses ess inf > 0. `Solutions/WeakRepresentative.lean` (117 lines) proves equivalence but is outside the closure. Either port it or state the a.e. form directly.
5. **`hVPer`.** The library's T2 assumes V periodic, while T1 and T3 don't; the challenge assumes it in all three. It's harmless as V lives on the torus, but pick one convention.
6. **Non-periodic returned functions.** `m`, `u` are only cube representatives, not periodic (audit Issue 5.1). Periodizing them should be stated once in the Spec's note, or proved.
7. **"Sobolev reflexivity".** `sobolevPer_isReflexive` is about the ambient product, not the graph (audit Issue 4.5). A book statement needs reflexivity of the actual subspace, by closedness in a reflexive space. No closed-subspace reflexivity lemma turned up in my Mathlib searches, though I didn't search for it specifically.
8. **Spec clean-up.** Remove `let _ := V; let _ := u` from the transport clause. Consider making α, β, C, τ explicit parameters rather than fields of the hypothesis structures. Fold m ≥ 0 and integrability into the solution definition, as `def:strong` does.
9. **Source version.** The audit notes that the arXiv version behind this tex is unidentified. Record it in `paper_registry`.

**Where the Lean proof departs from the paper.** These matter for the book's proof notes.

- `lem:inf-conv-props`(ii) proves measurability of q^ε by inverting a map, which needs invariance of domain. The sibling's notes record this as blocked by a Mathlib gap. `qStarSelectorFam` (`Properties.lean:4534`) is described as avoiding global injectivity; I didn't trace how T3 gets measurability from there.
- Joint continuity of H at m=0 is used in the paper's hemicontinuity argument without proof. It's supplied by the boundary continuity results.
- `docs/memory` records that one intermediate route for congestion (`mε_pos_apriori`) was mathematically false and was removed.

**Stale text to distrust.** `challenges/MainTheorems.lean` still says no completed proof is claimed, while the yaml says all three are accepted. Nine files mention `sorry`; the 30 hits I read are all in comments. The yaml reports zero, with kernel axioms only, but I didn't rerun that check. Some of the audit's "current" statements are historical, as its banner says.

## 5. Suggested milestones and the hardest parts

These assume the L^p milestone in section 14 lands first, because reflexivity and duality are upstream of everything except M1.

1. **M1: IA Monotone.** Definitions, polytope VI, `thm:monotone.abstract-weak`, hemicontinuity upgrade. About 900–2,100 lines, one known compile error, no torus or L^p dependency. It also needs a reflexivity predicate shared with the L^p chapter. A good first target, and a candidate for Mathlib.
2. **M2: `MemLp` migration note and the torus trial.** Fix the `MemLp` pattern on `Periodic/Lp`, and use `WeakDerivative` as a test for the trial's Fin-versus-Euclidean decision. The decision on bridging against rewriting belongs here.
3. **M3: IA Sobolev on the torus.** Weak derivative, W^{1,p}, weak-limit closure, density, Poincaré–Wirtinger. About 5,000 lines. Useful well beyond this paper. Prefer to first see whether `poincareWirtinger`'s hypotheses can be simplified.
4. **M4: Statements only.** `Papers/FerreiraGomesUcer2025` `Spec/`, challenges and notes for the three theorems, with the section 4 decisions made. Stating them needs only Mathlib and the torus definitions. Also port the non-vacuity examples' statements.
5. **M5: Theorem 2** (48,268 lines), then **Theorem 1 as a corollary**, then **Theorem 3** (a further 42,694).

**Hardest parts:**

- The sheer `Theorems/` volume, particularly `RegularizedSequence`, `BanachBridge` and `StrongIsStrong`. These are machine-grown, with long explicit hypothesis threading, so porting them is mostly build-loop labour but will be slow and memory-hungry.
- The Fin/Euclidean decision, since it affects everything downstream.
- The T2 strong-solution lemma (`lem:weak.is.strong`): `StrongIsStrong` plus `MuIntegrability` and `MuRe`. It's the real mathematics of the paper and the largest single statement-level risk if anything is restructured.

**A real alternative.** Rather than port `Theorems/` at all, reprove T2 and T3 on top of M1–M3, using the sibling as a guide. Paper Sections 3–5 are about 1,100 lines of LaTeX, and a design that defines A_ε directly on `Lp` might avoid much of the bare-function bridging. Section 14 favours porting, and I have no evidence on which is cheaper. A pilot would settle it: port `lem:ADFGU` and the coercivity proposition both ways.

**Uncertain or unmeasured:**

- Port cost beyond the two probes, including how many errors are hidden, and build time and memory of the large files.
- Whether the closure figures shrink further. They count declarations as they stand, and many duplicate or wrapper declarations are likely, but I didn't measure that.
- The T1-from-T2 corollary in Lean, and how far general lemmas can be extracted from `InfConv`, `Kernel`, and the Banach lifts.
- The split between Parts IA and II is my judgement, since `book/structure.toml` doesn't yet exist to settle it.

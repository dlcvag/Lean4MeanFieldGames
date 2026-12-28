# L^p inventory

Scout report for section 14 of `plan.md`. Read-only research: nothing here has been ported.

Sources: `LpSpaces/LpSpaces/*.lean` (Lean v4.29.0) and the seventeen listed files of `StationaryMFG/Periodic` (Lean v4.30.0-rc2). Comparison target: Mathlib at Lean v4.35.0, revision `56a005855ea1`.

Throughout, `E` is the sources' local notation for `EuclideanSpace ℝ (Fin d)`, with `[NeZero d]` in every LpSpaces file that uses it. `LpOn p Ω` is `Lp ℝ p (volume.restrict Ω)`, and `LpPer p d` is `Lp ℝ p (volume.restrict (UnitCube d))` on `Fin d → ℝ`.

## Summary

**The two questions the table leaves open.**

1. `LpOn.isReflexive` proves reflexivity for **real scalars, `1 < p < ∞`, and `volume Ω < ⊤` in `ℝ^d`**. `Lp.isReflexive_two` adds `p = 2` for an arbitrary measure on an arbitrary measurable space. The file's opening docstring says only `p = 2` is reachable; that docstring is out of date, and the statements below it prove more.
2. **No file goes beyond finite measure or `1 < p` for duality**, with one exception: at `p = 2`, the Hilbert-space argument works on an arbitrary `Ω` (LpSpaces) or measure. For `p = 1`, the construction of an `L¹` representer already works and is stated for `1 ≤ p`, but nothing proves the `L^∞` bound.

**The two duality developments do overlap.** `Periodic/LpDuality*` is a specialization of LpSpaces to the unit cube, with one real mathematical improvement: it removes the `2 ≤ p` hypothesis from the saturation lemma. I checked the consequence directly (see [Duality](#duality)): the Radon–Nikodym route alone proves all of `1 < p < ∞`, so the separate `L²` route for `p ≤ 2`, about 1,200 lines in LpSpaces, is unnecessary.

**Main corrections to the table** are collected under [Corrections](#corrections-to-the-table). The most useful are:

- Removing `UnifIntegrable` from Kolmogorov–Riesz needs no new mathematics if the hypothesis is stated as tails outside balls, as the table does.
- Separability for weak compactness is already proved in the finite-measure settings.
- Torus and subset compactness have no existing statement, but the subset case is a corollary of the `ℝ^d` theorem.

**Mathlib.** Searches at v4.35.0 did not find Clarkson, `L^p` uniform convexity, `L^p` reflexivity, the `L^p` dual as an equivalence, Young in `eLpNorm` form, Minkowski's integral inequality or Kolmogorov–Riesz. Density of smooth compactly supported functions **is** in Mathlib, for a general measure and vector-valued functions, so `Density`, `CcDense` and `SuperSimple` need not be ported.

**Classification counts**, over the rows of the per-file tables. A row is one main declaration or one tight family of them.

| Class | LpSpaces | Periodic | Total |
|---|---:|---:|---:|
| `in Mathlib` | 37 | 4 | 41 |
| `port` | 32 | 28 | 60 |
| `generalize` | 23 | 8 | 31 |
| `drop` | 28 | 15 | 43 |
| Total | 120 | 55 | 175 |

Of the 60 `port` rows, 15 are deferred analysis (Marcinkiewicz and neighbours), 19 depend on the torus trial, and 6 belong to the Sobolev or MFG stages. The other 20 are current `L^p` work.

**How this was checked.**

- Statements were read from the source text, not from docstrings. A script dumped every signature, and the proofs behind the important claims were read.
- The compiled `.olean` files were loaded read-only under each project's own toolchain, and `collectAxioms` was run on every public theorem and definition: 464 in LpSpaces, 322 in the Periodic modules loaded (which include `Sobolev` and `WeakDerivative` as dependencies). **All depend only on `propext`, `Classical.choice` and `Quot.sound`.**
- Private helpers aren't listed unless they matter, but they are covered transitively by the axiom check.
- Wrapper claims marked "compiled" were checked by compiling a short scratch example against v4.35.0.

**Could not determine, or not checked.** Each of these is also marked where it arises.

- **Porting cost at v4.35.0.** No source proof was elaborated against v4.35.0, only under its own toolchain. API drift is unmeasured. One deprecation was seen (`eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm`).
- **Abstract finite measure.** I read the Radon–Nikodym route and believe it uses only `IsFiniteMeasure`, since the cube copy needed nothing else. It hasn't been elaborated for an abstract `μ`.
- **`LebesgueDifferentiation.lean`** is newer than its `.olean` by file time, so its axiom result comes from a possibly older build. The file is a thin wrapper, so little depends on this.
- **Mathematical gaps** described as "new work" (σ-finite exhaustion, the `p = 1` bound, `1 < p < 2` uniform convexity) are my assessment from standard proofs. None was attempted.

## Target table analysis

### Duality

**Target:** real, σ-finite, `1 ≤ p < ∞`, isometric equivalence.

**Best sources.**

| Declaration | Setting | Conclusion |
|---|---|---|
| `LpDualityFinitePQ.exists_representer_norm_eq` | `ℝ^d`, `volume Ω < ⊤`, `1 < p < ∞`; `Ω` need not be measurable | `∃ g : LpOn q Ω`, `φ f = ∫ g f`, `‖g‖ = ‖φ‖` |
| `Periodic.exists_representer_norm_eq` | Unit cube, `1 < p < ∞` | `∃ g`, `MemLp g q`, `φ f = ∫ f g`, `eLpNorm g q = ofReal ‖φ‖` |
| `Periodic.LpDuality.representer_memLq_and_norm_le` | Cube, `1 < p < ∞`, no `2 ≤ p` | Saturation: a bounded-function representer lies in `L^q` with norm at most `‖φ‖` |
| `LpOn.norm_toDual_eq` (`WeakConvergence`) | `ℝ^d`, finite, `1 < p < ∞` | `g ↦ (f ↦ ∫ g f)` is isometric |
| `LpDualityRNConstruction.phi_simpleFunc_eq_integral`, `exists_L1_representer_indicator` | `1 ≤ p < ∞`, finite | `L¹` representer on simple functions and indicators. **Includes `p = 1`** |
| `phi_eq_integral_of_bounded_simple_hyp` (both projects) | `1 ≤ p < ∞`, finite | Extends the identity to bounded `L^p` functions. **Includes `p = 1`** |

**Exact remaining gap.**

1. *Abstract measure.* Everything is stated for `volume.restrict Ω` or the cube. Restate for a finite `μ`.
2. *`p = 1`.* The `L¹` representer exists and represents `φ` on bounded functions. Missing: `g ∈ L^∞` with `‖g‖_∞ ≤ ‖φ‖`, then extension from bounded functions to `L¹` by density. New but short, testing on `{g > ‖φ‖ + ε}`.
3. *σ-finite.* Nothing exists. Needs an exhaustion by finite-measure sets, with consistency of the representers on overlaps and passage to the limit. This is the largest piece of new work in the row.
4. *Packaging.* No `≃ₗᵢ` onto a dual exists for `p ≠ 2`. The parts are all there: `lpPairing` from Mathlib, `norm_toDual_eq`, and surjectivity from the representer (`lpPer_toDual_surjective` is the cube form). Assembly only.

**Do the two developments overlap?** Yes.

| Evidence | Detail |
|---|---|
| Same declarations | `phiSet`, `phiSignedMeasure`, `phiRepresenter`, `phi_simpleFunc_eq_integral`, `phi_eq_integral_of_bounded_simple_hyp`, `representer_memLq_and_norm_le`, and the saturators, renamed `saturatorRN` to `satRN` |
| Same token sequences, comments removed | 80% of `LpDualityRNConstruction` reappears in `Periodic/LpDualityRN`; 65% of `LpDualityRN` and 67% of `LpDualityFinitePQ` reappear in `Periodic/LpDuality` |
| Different | The cube version removes `2 ≤ p` from saturation, adds uniqueness (`ae_eq_zero_of_integral_bounded_zero`, `unique_representer_ae`), and returns a function with `MemLp` rather than an `Lp` element |
| Only in LpSpaces | Arbitrary finite-measure `Ω`, `norm_toDual_eq` |
| Exponents | The same in both: `1 < p < ∞` in the final theorems |

**The `L²` route is unnecessary.** Both projects dispatch on `p ≤ 2` (via `L²`) and `2 ≤ p` (via Radon–Nikodym). In LpSpaces, `2 ≤ p` is genuinely used in `LpDualityRN.representer_memLq_and_norm_le` (lines 478–488, to get `q ≤ 2`). In the cube version the same lemma has no such hypothesis, and `exists_representer_norm_eq_of_two_le_p` carries it only as the unused `_hp_ge_two`. I copied `Periodic/LpDualityRN.lean` to the scratch directory, deleted that hypothesis, and compiled it under v4.30.0-rc2: it succeeds. So the Radon–Nikodym route alone gives all of `1 < p < ∞` on the cube.

**Recommendation for the port.** Take one generic finite-measure development: construction from either project, saturation from the cube version. Drop `LpDualityFinite` and the `p ≤ 2` half of `Periodic/LpDuality`.

### Uniform convexity

**Target:** `1 < p < ∞`.

**Best source.** `Clarkson.Lp.uniformConvex_of_two_le`: any measure on any measurable space, real scalars, `2 ≤ p < ∞`. Conclusion: for `ε > 0` there is `δ > 0` with `‖F‖, ‖G‖ ≤ 1` and `ε ≤ ‖F − G‖` implying `‖F + G‖ ≤ 2 − δ`.

**Exact remaining gap.**

1. New proof for `1 < p < 2`. The source's `..._p_le_two` results have constant `2`, not Clarkson's second inequality, and the source correctly says they don't yield uniform convexity.
2. Package as an instance of `UniformConvexSpace (Lp ℝ p μ)`. The source has no instance. Deriving the class from the source's `ε`–`δ` form takes a few lines (compiled).

The row in the plan is accurate. The measure hypothesis is already absent, so this row needs no finite-measure work.

### Reflexivity

**Target:** `1 < p < ∞`.

**Best sources.** `LpOn.isReflexive` (finite `Ω ⊆ ℝ^d`, `1 < p < ∞`), `Periodic.lpPer_isReflexive` (cube, same range), `Lp.isReflexive_two` (any measure, `p = 2`), `Hilbert.isReflexive`.

**Exact remaining gap.** Only the removal of finite measure, which follows from duality by the same two-application argument. No Milman–Pettis is needed, and uniform convexity is not upstream of reflexivity. Mathlib has no normed reflexivity predicate by these searches, so either state it as `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)` or port the source's one-line `IsReflexiveNormedSpace`.

### Weak compactness

**Target:** for `1 < p < ∞`, bounded sequences have weakly convergent subsequences, on `ℝ^d`, subsets and the torus.

**Best sources.**

| Declaration | Setting | Hypotheses and conclusion |
|---|---|---|
| `LpOn.exists_subseq_tendstoWeakly_of_isBounded` | Finite `Ω`, `1 < p < ∞` | `[SeparableSpace (LqOn q Ω)]`, bounded range, gives a subsequence converging against every `g ∈ L^q` |
| `LpOn.separableSpace_LqOn` | Any `Ω`, `1 ≤ q < ∞` | Discharges the hypothesis above |
| `Periodic.weakSeqCompact_of_bounded_reflexive` | General real normed `X` | Reflexive, `[SeparableSpace (StrongDual ℝ X)]`, limit in `WeakSpace ℝ X` |
| `Periodic.lpPer_strongDual_separable` | Cube, `1 < p < ∞` | Discharges the hypothesis above |
| `LpOn.weak_isCompact_closure_of_isBounded` | Finite `Ω`, `1 < p < ∞` | Bounded subsets have weakly compact closure |

**Exact remaining gap.** Not separability, which is proved in every setting where duality is proved. Mathlib already gives `SecondCountableTopology (Lp ℝ q (volume.restrict Ω))` by instance search (compiled). The gap is:

1. Duality and reflexivity for infinite measure, which this row inherits.
2. A choice between the two forms of conclusion: pairing against `L^q`, or convergence in `WeakSpace`.
3. The torus statement, once the trial decides the encoding.

### Kolmogorov–Riesz

**Target:** `ℝ^d`, `1 ≤ p < ∞`, boundedness, tails outside balls, translation equicontinuity.

**Best sources.**

- `totallyBounded_of_unifTight_of_uniformTranslationEquicontinuous`: real `p` with `1 < p`; a family `f : ι → E → ℝ`, each in `L^p`; uniform bound; `UnifTight`; `UnifIntegrable`; `UniformTranslationEquicontinuous`. Conclusion: the image in `Lp` is totally bounded.
- Forward direction, which the table omits: `unifTight_of_totallyBounded` and `uniformTranslationEquicontinuous_of_totallyBounded`, both for `1 ≤ p < ∞`.
- `uniform_eLpNorm_normedConvolution_sub_le`: uniform mollifier convergence, for `1 ≤ p`.

**Exact remaining gap.**

1. *`UnifIntegrable`.* `h_uintg` is used once (line 1771), only by the private `unifBallTight_of_unifTight`, to turn `UnifTight` into tails outside closed balls. If the theorem assumes ball tails directly, as the table says, this step and the hypothesis disappear. **No new mathematics is needed.** Only a statement with `UnifTight` in place of ball tails would need more.
2. *`p = 1`.* `1 < p` enters only through the conjugate exponent in `enorm_convolution_le_eLpNorm_mul_eLpNorm`, `sup_norm_convolution_le` and `convolution_uniformContinuous_on_ball`, and their callers. For `p = 1`, `q = ∞`. Mathlib's `MeasureTheory.enorm_convolution_le` already allows Hölder conjugates in `ℝ≥0∞`, and `L^∞` translation continuity of a fixed bump is uniform continuity. New but small; `Lemma 3` is the one that must change.
3. *Forward direction with ball tails.* The source concludes `UnifTight`. A ball-tail conclusion needs a short direct argument from the finite net.
4. *Cosmetic.* Use `p : ℝ≥0∞`, and remove `[FiniteDimensional ℝ E]`, which is automatic.

### Torus and subset compactness

**Target:** separate statements, using translations on the torus and explicit zero extension on subsets.

**Best sources.** No statement exists. A search of the listed Periodic files finds no `TotallyBounded`. "Rellich" appears nowhere in `StationaryMFG/Periodic`. The ingredients are:

| Declaration | What it gives |
|---|---|
| `Periodic.tendsto_eLpNormPer_translation_sub` | Translation continuity for one function, `1 ≤ p < ∞` |
| `Periodic.eLpNormPer_pow_mollifiedApprox_sub_le_bare` | `‖k_ε * f − f‖_p^p ≤ ∫ k_ε(t) ‖f(· − t) − f‖_p^p dt`: uniform over a family once translations are equicontinuous |
| `Periodic.mollifiedApprox_contDiff_of_locallyIntegrable`, `mollifiedApprox_periodic` | Smooth periodic mollifications |
| `Periodic.eLpNormPer_convolution_bumpKernel_le` | Young with an `L¹` kernel on the cube, up to the measurability hypothesis |
| `BoundedContinuousFunction.arzela_ascoli` (Mathlib) | The compactness step |

**Exact statements, proposed for review.**

- *Torus.* For `1 ≤ p < ∞` and a family in `L^p(𝕋^d)`: uniform bound, and `sup_i ‖τ_h f_i − f_i‖_p → 0` as `h → 0`, imply totally bounded. No tail hypothesis. This is new, though it should be simpler than the `ℝ^d` proof because the domain is compact. Its encoding depends on the trial.
- *Subset.* For measurable `Ω`, `1 ≤ p < ∞`, and a family `f_i`: if the zero extensions `Ω.indicator f_i` are bounded in `L^p(ℝ^d)`, have small tails outside balls and are translation equicontinuous, then the family is totally bounded in `L^p(volume.restrict Ω)`. This is a corollary of the `ℝ^d` theorem, since restriction is 1-Lipschitz and uniformly continuous images of totally bounded sets are totally bounded. Mathlib's `memLp_indicator_iff_restrict` and `eLpNorm_indicator_eq_eLpNorm_restrict` handle the bookkeeping. For bounded `Ω` the tail hypothesis holds trivially.

### Corrections to the table

| Row | Column | Correction |
|---|---|---|
| Duality | Source | Add the cube development, `norm_toDual_eq`, and the `L¹` construction, which already covers `p = 1` |
| Duality | Gap | "`p = 1`" means only the `L^∞` bound and extension. "Packaging" is assembly only. σ-finiteness is the main work |
| Duality | Statement | From memory, not checked against a source: for `1 < p < ∞`, duality holds for an arbitrary measure, and σ-finiteness is needed only at `p = 1`. Consider whether the target should say so |
| Uniform convexity | Gap | Add the `UniformConvexSpace` instance. Note that no measure hypothesis is needed |
| Reflexivity | Source | `LpOn.isReflexive`: real, finite-measure `Ω ⊆ ℝ^d`, `1 < p < ∞`. `Lp.isReflexive_two`: any measure, `p = 2` |
| Reflexivity | Gap | Infinite measure only, which follows from duality |
| Weak compactness | Source | Add `exists_subseq_tendstoWeakly_of_isBounded` and `separableSpace_LqOn`. `WeakConvergence`'s own docstring says sequential compactness is deferred, but line 653 proves it |
| Weak compactness | Gap | Replace "Prove separability" with: inherited infinite-measure duality, choice of conclusion, torus encoding |
| Kolmogorov–Riesz | Gap | Removing `UnifIntegrable` is a restatement given ball tails. `p = 1` is a local change. Add the forward direction, which exists for `1 ≤ p` in `UnifTight` form |
| Torus and subset | Source | "No statement exists." Ingredients as listed above |
| Settings table | New definitions | A reflexivity predicate is needed if a name is wanted, since Mathlib has none by these searches |
| Sources list | Periodic | `WeakCompactness` also depends on `StationaryMFG/Monotone/WeakTopology.lean` (`inclusionInDoubleDualWeak_surjective_of_reflexive`), which isn't on the list |
| Sources list | Periodic | Excluding `Sobolev` isn't clean at the import level. `Reflexive`, `LpReflexive`, `Separability` and `DensityApprox` import `Sobolev` directly, `LpDuality` through `Reflexive`, and `BumpKernelPeriodization` imports `WeakDerivative`. The `L^p` theorems don't use them mathematically, but the `SobolevPerLp` statements in those files must be separated |
| Sources list | LpSpaces | `SuperSimple`, listed "to be classified": `drop`. It is used only by `CcDense` and `Translation`, both replaceable from Mathlib. `Common`: `drop`. `LebesgueDifferentiation`: thin wrapper |

Two further points for whoever ports these:

- LpSpaces uses `EuclideanSpace ℝ (Fin d)`, while Periodic uses `Fin d → ℝ` with its sup norm (`bumpKernel_eq_zero_of_norm_ge` depends on that norm). The torus trial's conversion step touches this.
- Duality's `Ω` isn't assumed measurable. The sources' `MemLpOn` and `LpOn` are plain abbreviations for `volume.restrict Ω`, so restating is mechanical.

## Mathlib search results

Mathlib v4.35.0. Three kinds of search were used:

- **Text:** `grep` over the source tree.
- **Name scan:** a Lean program under `import Mathlib` matching substrings in the lower-cased names of all constants, which also catches generated names.
- **Shape scan:** a Lean program listing constants whose *statement* mentions all of a given set of constants, which doesn't depend on naming.

Limits: results in files outside `import Mathlib` aren't seen. A shape scan misses a result stated through a different encoding from the one searched. Absence below means **not found by these searches**, not that it's absent.

| Topic | Result | Searches |
|---|---|---|
| Clarkson's inequalities | **Not found by these searches** | Text and names: `clarkson`, `hanner`. Text: `norm_add_rpow.*norm_sub`, `eLpNorm.*add.*sub.*rpow`, `add_rpow_add_sub`, `parallelogram.*(Lp\|rpow)`. `Analysis/Convex/Uniform.lean` lists Hanner's inequalities under TODO |
| Uniform convexity of `L^p` | **Not found by these searches** | Shape: `UniformConvexSpace` with `Lp`, and with `MemLp` (0 hits); `StrictConvexSpace` with `Lp` (0). Text: instances of `UniformConvexSpace` are only `InnerProductSpace.toUniformConvexSpace` and `InnerProductSpaceable.to_uniformConvexSpace`. The class itself exists |
| Reflexivity of `L^p` | **Not found by these searches** | Names: `isreflexive`, `reflexivespace`, `reflexivenormed`, `milman`, `pettis`, `eberlein`, `smulian`, `smuljan`, which find only the algebraic `Module.IsReflexive` and category theory. Shape: `inclusionInDoubleDual` or `inclusionInDoubleDualLi` with `Function.Surjective` (0); `inclusionInDoubleDual` with `Lp` (0). Milman–Pettis is a TODO in `Analysis/Convex/Uniform.lean` |
| Dual of `L^p` as an isometric equivalence | **Not found by these searches**. Only the easy direction exists: `ContinuousLinearMap.lpPairing` in `MeasureTheory/Function/Holder.lean`, any measure, Hölder conjugate `p, q` | Text: `toDualCLM`, `Lp.toDual`, `lpDual`, `dualLp`, `LpDual`, `Lp.dual`, `StrongDual ℝ (Lp`, `Lp .* ≃ₗᵢ`. Shape: `StrongDual` with `Lp` (11 hits, all `StrongDual.toLp`, the opposite construction); `LinearIsometryEquiv` with `Lp` (10 hits: Fourier, Bessel potential, `lpMeasToLpTrim`); `Lp` with `Function.Surjective` (0); with `Function.Bijective` (0). The case `p = 2` follows from `InnerProductSpace.toDual` |
| Young's convolution inequality, `eLpNorm` form | **Not found by these searches**. Present: `MeasureTheory.enorm_convolution_le` (the pointwise `r = ∞` endpoint, Hölder conjugate in `ℝ≥0∞`), `eLpNorm_convolution_integrand_le`, `ConvolutionExists.of_memLp_memLp`, `Integrable.integrable_convolution` | Names: `young_convolution`, `convolution_young`, `eLpNorm_convolution`, `memlp_convolution`, `lp_convolution`. Text: `(eLpNorm\|Lp\|MemLp).*convolution` and reverse; lintegral form `∫⁻ f y * g (x - y)`. Shape: `convolution` with `eLpNorm` (only `enorm_convolution_le`), with `MemLp` (0), with `Lp` (0) |
| Minkowski's integral inequality | **Not found by these searches**. Only the two-function `ENNReal.lintegral_Lp_add_le` and finite sums | Text and names: `minkowski` (read every hit), `minkowski_integral`, `eLpNorm_integral`, `eLpNorm_lintegral`, `lintegral_rpow_lintegral`, `Lp_lintegral`, `(∫⁻ x, (∫⁻`. Shape: a power of a `lintegral` whose integrand contains another `lintegral` (23 hits, judged by name and known statement: Hölder variants, unfoldings of `eLpNorm`, and the Gagliardo–Nirenberg grid-line lemmas); `eLpNorm` of an integral (only `strong_law_Lp`, a false positive) |
| Kolmogorov–Riesz | **Not found by these searches**. Present: `UnifTight`, and Vitali in the form `tendsto_Lp_of_tendsto_ae` | Text and names: `kolmogorov.?riesz`, `riesz.?kolmogorov`, `fréchet.?kolmogorov`, `kolmogorov.?fréchet`, `rellich`, `aubin`. Shape: `TotallyBounded` with `Lp` (0), with `eLpNorm` (0); `IsCompact` with `Lp` (0); `Equicontinuous` with `eLpNorm` (0) |
| Density of `C_c^∞` in `L^p` | **Found.** `MeasureTheory.Lp.dense_hasCompactSupport_contDiff` and `MemLp.exist_eLpNorm_sub_le` in `Analysis/Normed/Lp/SmoothApprox.lean`: finite-dimensional real `E`, Borel, `IsFiniteMeasureOnCompacts μ`, `F`-valued, `1 ≤ p < ∞`. Also `SchwartzMap.denseRange_toLpCLM` and `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` | Shape: `ContDiff`, `HasCompactSupport`, with `Lp` and with `eLpNorm`. Text: `dense.*Lp` variants |

Also searched, because the classification needed them:

| Topic | Result |
|---|---|
| Egorov | Found: `MeasureTheory.tendstoUniformlyOn_of_ae_tendsto`, `MeasureTheory/Function/Egorov.lean` |
| Translation continuity | Not found in `eLpNorm` form. Present in Lp form: `Lp.instContinuousSMulDomMulAct` (and its additive version), `Filter.Tendsto.compMeasurePreservingLp` |
| Separability of `L^p` | Found: `MeasureTheory.Lp.SecondCountableTopology`, given `IsSeparable μ` |
| Sequential Banach–Alaoglu | Found: `WeakDual.isSeqCompact_closedBall`, requires separability of the predual |
| Banach–Alaoglu for `WeakSpace` | Found: `NormedSpace.isCompact_closure_of_isBounded`, with a range hypothesis that reflexivity supplies |
| Lebesgue differentiation | Found: `IsUnifLocDoublingMeasure.ae_tendsto_average`, `..._norm_sub`, `VitaliFamily.ae_tendsto_average` |
| Weak `L^p`, Lorentz, maximal function, Marcinkiewicz | Not found by `HasWeakType`, `HasStrongType`, `wnorm`, `maximalFunction`, `Marcinkiewicz`, `hardy.littlewood`, `Lorentz`, `MemWLp`, `WeakLp` |
| Scheffé; Lusin in the measure sense | Not found by `scheffe`, `Scheff`, `lusin` (only Lusin–Souslin and Lusin schemes) |

## Classification tables

**Columns.** *Row* names the target it serves: Dual, UC, Refl, Weak, KR, Comp (torus and subset), or — for none.

**Classes.**

- `in Mathlib`: Mathlib states it, at the strength noted.
- `port`: carry over, restated in `MemLp`, `eLpNorm`, `Lp`. Tags: *deferred* (section 14), *trial* (depends on the torus trial), *later* (Sobolev or MFG stage).
- `generalize`: as `port`, with the named extension.
- `drop`: wrapper or superseded.

Results stated with `MemLpOn`, `MemLpGlobal` or `MemLpPer` are restated in any case, and aren't dropped for that reason alone.

### LpSpaces

**Set and global layer**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `LpOnSet.MemLpOn`, `eLpNormOn` (44, 48) | Abbreviations for `volume.restrict Ω` | `drop` | Rejected encoding | — |
| `LpOnSet.memLpOn_{const,congr,add,neg,sub,const_smul}`, `eLpNormOn_add_le`, `eLpNormOn_eq_zero_iff` | Closure properties | `drop` | `MemLp.*`, `eLpNorm_add_le`, `eLpNorm_eq_zero_iff` | — |
| `LpOnSet.young_inequality{,_nnreal,_ennreal}` (130–142) | Real, `ℝ≥0`, `ℝ≥0∞` Young | `in Mathlib` | `Real.young_inequality_of_nonneg`, `NNReal.young_inequality_real`, `ENNReal.young_inequality`. Same | — |
| `LpOnSet.lintegral_mul_le_Lp_mul_Lq` (151) | Hölder on `Ω` | `in Mathlib` | `ENNReal.lintegral_mul_le_Lp_mul_Lq`. Stronger | — |
| `LpOnSet.eLpNormOn_{bilin_le,smul_le,smul_le_top}`, `memLpOn_mul` (165–201) | Hölder triple on `Ω` | `in Mathlib` | `eLpNorm_le_eLpNorm_mul_eLpNorm`, `eLpNorm_smul_le_mul_eLpNorm`, `MemLp.mul`, `MemLp.smul`. Check bilinear form against the current signature | — |
| `LpOnSet.eLpNormOn_restrict`, `memLpOn_restrict` (211, 219) | Monotone in `Ω` | `in Mathlib` | `eLpNorm_mono_measure`, `MemLp.mono_measure`. Same | — |
| `LpOnSet.chebyshev_markov` (229) | `p ≠ 0, ⊤` | `in Mathlib` | `mul_meas_ge_le_pow_eLpNorm'`. Same | — |
| `LpOnSet.memLpOn_mono_exponent`, `eLpNormOn_mono_exponent` (242, 251) | `p ≤ q`, finite measure for membership | `in Mathlib` | `MemLp.mono_exponent`, `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`. Same | — |
| `LpOnSet.memLpOn_of_bound` (264) | Bounded on finite set | `in Mathlib` | `MemLp.of_bound`. Same | — |
| `LpOnSet.memLpOn_of_tendsto`, `ae_eq_of_tendsto` (279, 301) | `1 ≤ p`; `L^p` limits | `drop` | Short from `eLpNorm_sub_le`, `tendstoInMeasure_of_tendsto_eLpNorm` | — |
| `LpOnSet.fatou_eLpNormOn` (340) | a.e. limit | `in Mathlib` | `Lp.eLpNorm_lim_le_liminf_eLpNorm`. Same | — |
| `LpOnSet.cauchy_complete`, `cauchy_to_limit` (354, 380) | Bare-function completeness | `in Mathlib` | `Lp.cauchy_complete_eLpNorm`, `Lp.instCompleteSpace` | — |
| `LpOnSet.vitali_convergence` (465) | `1 ≤ p < ∞`, finite `Ω`, `UnifIntegrable`, a.e. limit | `in Mathlib` | `tendsto_Lp_finite_of_tendsto_ae`. Same; `tendsto_Lp_of_tendsto_ae` adds infinite measure | — |
| `LpOnSet.dominated_convergence` (487) | `1 ≤ p < ∞`, finite `Ω`, `‖f_n‖ ≤ ‖h‖`, `h ∈ L^p`, a.e. limit | `generalize` | Finite measure isn't needed. Not found under this form | — |
| `LpGlobal.MemLpGlobal`, `eLpNormGlobal` and closure lemmas | `volume` on `ℝ^d` | `drop` | Rejected encoding | — |
| `LpGlobal.eLpNormGlobal_comp_smul` (138) | `p ≠ 0, ⊤`, `c ≠ 0`; scaling law `\|c\|^(-d/p)` | `generalize` | Restate for `eLpNorm`, Haar measure. Needed for mollifier scaling. Not found by name | — |
| `FiniteMeasureSet` (45) and constructors | Bundled finite-measure set | `drop` | Plan: finite measure is an explicit hypothesis | — |
| `FiniteMeasureSet.volume_lt_top_of_isBounded` (82) | Bounded implies finite | `in Mathlib` | `Bornology.IsBounded.measure_lt_top`. Stronger | — |
| `LpSubmodule.LpOnSubmodule` and lemmas | Submodule of bare functions | `drop` | `Lp` is the type | — |
| `LpType.LpOn`, `MemLpOn.toLpOn`, `LpOn.norm_eq`, completeness | Abbreviation and bridges | `drop` | `Lp`, `MemLp.toLp`, `Lp.norm_def`, `Lp.instCompleteSpace` | — |
| `Common.E` (24) | Abbreviation | `drop` | | — |

**Inequalities**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `MultilinearHolder.multilinear_young{,_nnreal}` (37, 44) | Weighted AM–GM | `in Mathlib` | `Real.geom_mean_le_arith_mean_weighted`, `NNReal...`. Same | — |
| `MultilinearHolder.multilinear_holder_lintegral{,_mixed}` (55, 68) | On `Ω`, weights sum to 1 | `in Mathlib` | `ENNReal.lintegral_prod_norm_pow_le`, `lintegral_mul_prod_norm_pow_le`. Stronger | — |
| `MultilinearHolder.multilinear_holder_eLpNorm` (90) | `Fin k`, `∑ 1/p_i = 1`, each `p_i` finite and nonzero, on `Ω` | `generalize` | General `μ` and `∑ 1/p_i = 1/r`, using `eLpNorm`. Plan step 3 | — |
| `MinkowskiIntegral.lintegral_Lp_lintegral_le` (160) | σ-finite `μ, ν`, real `p ≥ 1`, jointly measurable `F : α → β → ℝ≥0∞`; `(∫(∫F dν)^p dμ)^{1/p} ≤ ∫(∫F^p dμ)^{1/p} dν` | `port` | Not found. Already general; add an `eLpNorm`/Bochner corollary | — |
| `Jensen.jensen_setAverage_le` (58) | `g` convex, continuous, closed domain, `0 < \|Ω\| < ∞`, integrable | `in Mathlib` | `ConvexOn.map_set_average_le`. Stronger | — |
| `Jensen.integral_abs_pow_le_...`, `abs_integral_pow_le_...` (73, 136) | `p ≥ 1`, `0 < \|Ω\| < ∞`: `(∫\|f\|)^p ≤ \|Ω\|^{p−1}∫\|f\|^p` | `generalize` | Any finite `μ`, Bochner statement of `eLpNorm_le_eLpNorm_mul_rpow_measure_univ` | — |
| `YoungConvolution.lintegral_convolution_Lp_le`, `..._of_L1_right` (70, 149) | Measurable `f, g : E → ℝ≥0∞`, real `p ≥ 1`; `‖f*g‖_p ≤ ‖f‖_1‖g‖_p` and symmetric | `port` | Cases of the next row | — |
| `YoungConvolution.lintegral_convolution_Young_of_finite` (402) | `ℝ≥0∞`-valued measurable on `ℝ^d`, real `p, q, r ≥ 1`, `1 + 1/r = 1/p + 1/q`. Lintegral form | `generalize` | Mathlib gap. Add: `eLpNorm` form, a.e. measurability, real or vector values through a bilinear `L`, endpoint `r = ∞` from `enorm_convolution_le`, general unimodular group if wanted | — |
| `LpInterpolation.eLpNorm_lyapunov`, `MemLp.interp` (73, 187) | Any `μ`, `F`, `p_0, p_1, p_θ` nonzero and finite, `θ ∈ [0,1]`, exponent relation | `port` | Already `eLpNorm`. Not found. Consider adding `⊤` | — |
| `LpInterpolation.eLpNormOn_lyapunov`, `memLpOn_interp`, `eLpNormGlobal_lyapunov`, `memLpGlobal_interp` (215–261) | Specializations | `drop` | Rejected encodings; corollaries with `μ` | — |

**Approximation**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `Density.cc_dense_in_Lp_global` (53) | `p ≠ ⊤`, `MemLp f p volume`; continuous compact support approximant | `in Mathlib` | `MemLp.exists_hasCompactSupport_eLpNorm_sub_le`. Stronger (compiled) | — |
| `Density.ccSmooth_dense_in_Lp_global` (67) | `1 ≤ p < ∞`; `C_c^∞` approximant | `in Mathlib` | `MemLp.exist_eLpNorm_sub_le`. Stronger (compiled) | — |
| `Density.schwartz_dense_in_Lp_global` (84) | `1 ≤ p < ∞`; Schwartz approximant | `in Mathlib` | `SchwartzMap.denseRange_toLpCLM`. Bundled form | — |
| `Density.cc_not_dense_in_Linfty` (103) | `HasCompactSupport g`: `1 ≤ ‖1 − g‖_∞` | `port` | Small and optional. Guards a `p ≠ ⊤` hypothesis | — |
| `CcDense.Cc_dense_in_Lp` (81) | `1 ≤ p < ∞`, `\|Ω\| < ∞` | `in Mathlib` | `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` with `Measure.Regular.restrict_of_measure_ne_top` (compiled) | — |
| `CcDense.superSimple_approx_by_Cc`, `IsSuperSimple.memLp` (42, 59) | Support of the above | `drop` | Superseded | — |
| `SuperSimple.box`, `IsSuperSimple`, `superSimple_dense`, `measurableSet_approx_by_boxes`, `indicator_approx_by_superSimple` | Boxes and finite box step functions; density | `drop` | Used only by `CcDense` and `Translation`. Superseded by Mathlib density | — |
| `Mollification.eLpNorm_convolution_L1_le` (72) | Measurable `η, f`, real `p ≥ 1`: `‖η*f‖_p ≤ ‖η‖_1‖f‖_p` | `drop` | Superseded by Young once generalized | — |
| `Mollification.eLpNorm_normedConvolution_le` (126) | Bump `φ`, `p ≥ 1`, `f ∈ L^p` | `port` | Plan step 3. Use `p : ℝ≥0∞` | KR, Comp |
| `Mollification.tendsto_eLpNorm_normedConvolution_sub` (226) | Bumps with `rOut → 0`, `p ≥ 1`, `f ∈ L^p`: mollifications converge in `L^p` | `port` | Not found in this form | KR |
| `Mollification.measurePreserving_sub_right`, `measurePreserving_const_sub` | Translation preserves volume | `in Mathlib` | `measurePreserving_sub_right`, `Measure.measurePreserving_sub_left` | — |
| `Translation.eLpNorm_translation_eq` (64) | Translation invariance on `ℝ^d` | `in Mathlib` | `eLpNorm_comp_measurePreserving`. Stronger | KR |
| `Translation.translation_continuous_Lp` (263) | `1 ≤ p < ∞`, `f ∈ L^p(ℝ^d)`: `‖f(· + h) − f‖_p → 0` | `generalize` | Keep the statement. Re-prove from `Lp.instContinuousSMulDomMulAct` or `Filter.Tendsto.compMeasurePreservingLp`, avoiding `SuperSimple`. Derivation not attempted | KR, Comp |
| `Translation.translation_continuous_superSimple`, `box_symmDiff_translate_tendsto_zero` | Steps for the above | `drop` | Superseded | — |
| `Truncation.truncate` and lemmas (33–72) | Clamp at `±M`; membership and pointwise limit | `port` | Small. Restate with `MemLp` | — |
| `BLT.unique_of_dense_eqOn`, `eq_of_dense_eqOn` (108, 121) | Two CLMs agreeing on a dense set | `in Mathlib` | `DenseRange.equalizer`, `ContinuousLinearMap.ext_on`. Existence: `ContinuousLinearMap.extend` | — |

**Convergence**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `Convergence.fatou_lintegral` (45) | Fatou on `Ω` | `in Mathlib` | `lintegral_liminf_le'`. Same | — |
| `Convergence.monotone_convergence_lintegral_iSup`, `monotone_convergence_lintegral` (57, 67) | Monotone convergence | `in Mathlib` | `lintegral_iSup`, `lintegral_tendsto_of_tendsto_of_monotone`. Same | — |
| `Convergence.antitone_convergence_lintegral` (81) | Antitone, finite first integral | `in Mathlib` | `lintegral_tendsto_of_tendsto_of_antitone`. Same | — |
| `Convergence.{monotone,antitone}_convergence_integral` (97, 109) | Bochner | `in Mathlib` | `integral_tendsto_of_tendsto_of_{monotone,antitone}`. Same | — |
| `Convergence.dominated_convergence_lintegral` (124) | Dominated | `in Mathlib` | `tendsto_lintegral_of_dominated_convergence`. Same | — |
| `EgorovLusinScheffe.egorov_on_finite_measure` (59) | Strongly measurable, finite measurable `Ω`, a.e. limit, real `ε` | `in Mathlib` | `tendstoUniformlyOn_of_ae_tendsto`. Stronger (compiled) | — |
| `EgorovLusinScheffe.tendstoInMeasure_of_tendsto_eLpNormOn`, `tendsto_ae_of_tendsto_eLpNormOn` (77, 92) | `p ≠ 0` | `in Mathlib` | `tendstoInMeasure_of_tendsto_eLpNorm`, `TendstoInMeasure.exists_seq_tendsto_ae` | — |
| `EgorovLusinScheffe.scheffe_lemma` (115) | Nonnegative integrable, a.e. limit, integrals converge; any `μ` on `E` | `generalize` | Not found. Any measurable space | — |
| `EgorovLusinScheffe.lusin_weak` (223) | `f ∈ L¹`, finite measurable `Ω`: continuous `g`, `K ⊆ Ω`, `\|f − g\| ≤ ε` a.e. on `K`. Weaker than Lusin | `drop` | Short from density and Markov. Port only if needed | — |
| `LpSmallSets.eLpNormOn_indicator_eq_restrict`, `eLpNormOn_indicator_le_eLpNormOn`, `memLpOn_indicator` | Indicators | `in Mathlib` | `eLpNorm_indicator_eq_eLpNorm_restrict`, `eLpNorm_indicator_le`, `MemLp.indicator` | — |
| `LpSmallSets.eLpNormOn_indicator_small'` (67) | `1 ≤ p < ∞`; absolute continuity | `in Mathlib` | `MemLp.eLpNorm_indicator_le`. Stronger | — |
| `LpSmallSets.eLpNormOn_indicator_small` (55) | Concerns a constant; `hf` unused | `drop` | Odd statement, no downstream need | — |
| `LpSmallSets.tendsto_eLpNormOn_indicator_of_tendsto_measure` (91) | Absolute continuity along a filter | `drop` | Short from `MemLp.eLpNorm_indicator_le` | — |
| `LpInftyLimit.eLpNormOn_le_eLpNormEssSup_mul` (42) | `p > 0` | `in Mathlib` | `eLpNorm'_le_eLpNormEssSup_mul_rpow_measure_univ`. Same | — |
| `LpInftyLimit.eLpNormOn_tendsto_eLpNormEssSup` (81) | `\|Ω\| < ∞`, a.e. measurable: `‖f‖_p → ‖f‖_∞` | `generalize` | Any finite `μ`. Not found | — |

**Duality**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `LpDuality.LqOn`, `realMulCLM`, `LpOn.dualPairing`, `toDual`, `*_apply_apply` | Conjugate `p, q`, any `Ω`: pairing | `in Mathlib` | `ContinuousLinearMap.lpPairing`, `lpPairing_eq_integral`. Stronger | Dual |
| `LpDuality.LpOn.abs_integral_mul_le`, `norm_toDual_le` (172, 239) | Any `Ω`, conjugate `p, q`, including endpoints | `drop` | From Mathlib's Hölder and `norm_holderL_le` | Dual |
| `LpDualityRNConstruction.phiSet`, `phiSet_*`, `phiSignedMeasure`, `..._absolutelyContinuous`, `phiRepresenter`, `integrable_phiRepresenter` | `1 ≤ p < ∞`, `\|Ω\| < ∞`: `A ↦ φ(1_A)` is a signed measure, absolutely continuous; RN derivative is in `L¹` | `generalize` | Abstract finite `μ`. Essentially the same as Periodic; port one | Dual |
| `LpDualityRNConstruction.phi_indicator_eq_setIntegral`, `phi_smul_indicator_eq_integral`, `phi_simpleFunc_eq_integral`, `exists_L1_representer_indicator` | Same range, including `p = 1` | `generalize` | Abstract finite `μ` | Dual |
| `LpDualityFinitePQ.phi_eq_integral_of_bounded_simple_hyp` (73) | `1 ≤ p < ∞`, `\|Ω\| < ∞`, integrable `g`, identity on simple functions: identity on bounded `h ∈ L^p` | `generalize` | Abstract finite `μ` | Dual |
| `LpDualityRN.saturatorRN`, `saturatorRNTruncated` and lemmas | Saturators | `generalize` | Abstract `μ`; same as `satRN` | Dual |
| `LpDualityRN.representer_memLq_and_norm_le` (448) | `2 ≤ p < ∞`, `\|Ω\| < ∞`, bounded-function representer `g` | `drop` | Superseded by Periodic's version without `2 ≤ p` | Dual |
| `LpDualityRN.lqRepresenterRN`, `norm_...`, `exists_representer_norm_eq_of_two_le_p_given_L1` | Conditional packaging | `drop` | Superseded | Dual |
| `LpDualityRN.inclusionL2*` | `L^p ⊂ L²` for `2 ≤ p` | `drop` | `MemLp.mono_exponent`; not needed | — |
| `LpDualityFinitePQ.exists_representer_norm_eq_of_two_le_p` (215) | `2 ≤ p < ∞`, `\|Ω\| < ∞` | `drop` | Superseded by the next row | Dual |
| `LpDualityFinitePQ.exists_representer_norm_eq` (299) | `1 < p < ∞`, `\|Ω\| < ∞` in `ℝ^d`, `φ`; `g : LpOn q Ω`, `φ f = ∫ g f`, `‖g‖ = ‖φ‖` | `generalize` | Abstract finite `μ`, then σ-finite; add `p = 1`; bundle as `≃ₗᵢ` | Dual |
| `LpDualityFinite.exists_unique_representer_L2` (293) | `p = 2`, any `Ω` | `in Mathlib` | `InnerProductSpace.toDual` with `L2.innerProductSpace` | Dual |
| `LpDualityFinite.exists_representer_norm_eq_of_p_le_two`, `exists_representer_of_p_le_two`, `l2Representer*`, `lqRepresenter*`, `phi_eq_representFunc*`, `saturator*`, `inclusionLp*`, `l2RestrictFunctional*` | `1 < p ≤ 2`, `\|Ω\| < ∞`: `L²` route | `drop` | Superseded: the RN route covers this range (compiled, cube form) | Dual |
| `LpDualityFinite.holderConjugate_toReal_mul_sub_one` (519) | `p(q − 1) = q` | `port` | Small helper; check for a Mathlib equivalent | Dual |

**Banach structure**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `Clarkson.scalar_clarkson_p_ge_two`, `enorm_clarkson_p_ge_two` (59, 129) | `p ≥ 2`: `\|a+b\|^p + \|a−b\|^p ≤ 2^{p−1}(\|a\|^p + \|b\|^p)` | `port` | Not found | UC |
| `Clarkson.eLpNorm_add_pow_add_eLpNorm_sub_pow_le` (178) | Any `μ`, `2 ≤ p < ∞`, a.e. measurable real `f, g` | `port` | Already general | UC |
| `Clarkson.Lp.norm_add_rpow_add_norm_sub_rpow_le` (231) | Any `μ`, `2 ≤ p < ∞` | `port` | Already general | UC |
| `Clarkson.Lp.uniformConvex_of_two_le` (301) | Any `μ`, `2 ≤ p < ∞`; closed-ball `ε`–`δ` | `generalize` | Add `1 < p < 2` (new) and the `UniformConvexSpace` instance | UC |
| `Clarkson.*_p_le_two*` (447–608) | `1 ≤ p ≤ 2`, constant `2`. Not Clarkson's second inequality | `drop` | Doesn't yield uniform convexity, as the source says. Keep only if the new proof uses it | UC |
| `L2Hilbert.L2On` and all lemmas | Hilbert structure, projection, Riesz, uniform convexity on `L²(Ω)` | `drop` | `L2.innerProductSpace`, `InnerProductSpace.toDual`, `toUniformConvexSpace` | — |
| `Operators.LpOperator`, `LpFunctional` and lemmas | Abbreviations for CLMs | `drop` | `→L[ℝ]`, `le_opNorm`, `opNorm_comp_le`, `mkContinuous` | — |
| `LpOrder.*` | `sup`, `inf`, `abs`, parts, monotonicity | `in Mathlib` | `MemLp.sup`, `.inf`, `.abs`, `.pos_part`, `.neg_part`, `eLpNorm_mono_ae` | — |
| `LpReflexive.IsReflexiveNormedSpace`, `.equiv`, `.coe_equiv` (74–90) | Surjectivity of `inclusionInDoubleDual`; bundled equivalence | `port` | Not found. Can be a plain statement | Refl |
| `LpReflexive.Hilbert.isReflexive` (115) | Real complete inner product space | `port` | Not found | Refl |
| `LpReflexive.Lp.isReflexive_two` (177) | Any measure, `p = 2` | `port` | Corollary | Refl |
| `LpReflexive.L2On.isReflexive*`, `L2On.reflexiveEquiv` | Specializations | `drop` | Corollaries | — |
| `LpReflexive.LpOn.isReflexive`, `reflexiveEquiv` (213, 270) | `1 < p < ∞`, `\|Ω\| < ∞` in `ℝ^d` | `generalize` | Follows from generalized duality | Refl |
| `WeakConvergence.LpOn.norm_toDual_eq` (78) | `1 < p < ∞`, `\|Ω\| < ∞`: isometry | `generalize` | Abstract `μ` | Dual |
| `WeakConvergence.LpOn.TendstoWeakly` and `.add`, `.const_smul`, `tendstoWeakly_const` | Pairing convergence | `generalize` | Decide against `WeakSpace` before porting | Weak |
| `WeakConvergence.LpOn.iSup_integral_mul_le_norm`, `norm_le_iSup_integral_mul`, `norm_eq_iSup_integral_mul` (265–426) | `≤` for any `Ω`; `=` for `1 < p < ∞`, finite | `generalize` | Abstract `μ` | Weak |
| `WeakConvergence.LpOn.norm_le_liminf_of_tendstoWeakly` (453) | `1 < p < ∞`, finite, sequences | `generalize` | Abstract `μ` | Weak |
| `WeakConvergence.LpOn.weakDual_isCompact_closedBall`, `weakDual_isCompact_polar` (536, 545) | Banach–Alaoglu | `in Mathlib` | `WeakDual.isCompact_closedBall`, `isCompact_polar` | Weak |
| `WeakConvergence.LpOn.weak_isCompact_closure_of_isBounded` (595) | `1 < p < ∞`, finite | `generalize` | From `NormedSpace.isCompact_closure_of_isBounded` and reflexivity | Weak |
| `WeakConvergence.LpOn.exists_subseq_tendstoWeakly_of_isBounded` (653) | `1 < p < ∞`, finite, separable `L^q` | `generalize` | Infinite measure, after duality | Weak |
| `WeakConvergence.LpOn.separableSpace_LqOn` (765) | `1 ≤ q < ∞`, any `Ω` | `in Mathlib` | `Lp.SecondCountableTopology`; instance found (compiled) | Weak |

**Compactness**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `KolmogorovRiesz.UniformTranslationEquicontinuous` (116) | `∀ε ∃δ`, `‖h‖ < δ` implies `‖f_i(· + h) − f_i‖_p ≤ ε` for all `i` | `port` | | KR |
| `KolmogorovRiesz.unifTight_of_totallyBounded` (161) | `1 ≤ p < ∞`; forward direction, `UnifTight` | `generalize` | Add a ball-tail conclusion | KR |
| `KolmogorovRiesz.uniformTranslationEquicontinuous_of_totallyBounded` (274) | `1 ≤ p < ∞`; forward direction | `port` | | KR |
| `KolmogorovRiesz.sup_norm_convolution_le` (541) | Real conjugate `p, q`, measurable | `drop` | `enorm_convolution_le`, which includes the endpoint | KR |
| `KolmogorovRiesz.uniform_eLpNorm_normedConvolution_sub_le` (616) | `p ≥ 1`, translation equicontinuity: uniform mollifier error | `port` | | KR |
| `KolmogorovRiesz.totallyBounded_of_unifTight_of_uniformTranslationEquicontinuous` (1707) | `1 < p`, real; bounded, `UnifTight`, `UnifIntegrable`, equicontinuous | `generalize` | Ball tails replace `UnifTight` and `UnifIntegrable`; add `p = 1`; `p : ℝ≥0∞` | KR, Comp |

**Deferred and unclassified**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `DistributionFunction.distribFun` and basic lemmas | `μ{t < ‖f‖ₑ}`; monotone, measurable, subadditive | `port` | *deferred*. Not found | — |
| `DistributionFunction.eLpNorm_rpow_eq_integral_distribFun` (195) | `p > 0`: layer cake | `port` | *deferred*. Short from `lintegral_rpow_eq_lintegral_meas_lt_mul` | — |
| `DistributionFunction.distribFunGlobal*`, `WeakLp.*Global*`, `Lorentz.*Global*` | `ℝ^d` copies | `drop` | Corollaries | — |
| `WeakLp.eLpNormWeak`, `MemWeakLp` (63, 68) | Weak `L^p` quasi-norm, any `μ` | `port` | *deferred*. Not found | — |
| `WeakLp.eLpNormWeak_le_eLpNorm`, `MemLp.toMemWeakLp`, `eLpNormWeak_add_le`, `eLpNormWeak_const_smul` | `p ≠ 0, ⊤`; `p ≥ 1` for the quasi-triangle | `port` | *deferred* | — |
| `Lorentz.eLpNormLorentz`, `MemLorentz`, `eLpNormLorentz_top_eq`, `eLpNormLorentz_of_ne_top`, `eLpNormLorentz_self` | `L^{p,q}`; `L^{p,p} = L^p` for `1 ≤ p < ∞` | `port` | *deferred*. Not found | — |
| `Marcinkiewicz.HasWeakType`, `HasStrongType`, `SublinearOn`, `HasStrongType.hasWeakType` | Same `α` both sides; `T` on real functions; subadditivity is conditional on the split | `port` | *deferred*. Unusual `SublinearOn` | — |
| `Marcinkiewicz.marcinkiewiczSplit*` | Truncation split; bounds and membership | `port` | *deferred* | — |
| `MarcinkiewiczMain.eLpNorm_marcinkiewiczSplit{High,Low}_rpow_le` (189, 263) | Exponent changes for the split | `port` | *deferred* | — |
| `MarcinkiewiczMain.lintegral_enorm_rpow_eq_layerCake_*` (351–1062) | Layer-cake identities; `SFinite` for `low` | `port` | *deferred* | — |
| `MarcinkiewiczMain.marcinkiewicz_diagonal_finite` (1964) | `SFinite μ`, `1 ≤ p₀ < p < p₁ < ∞`, weak types, `SublinearOn`, plus `T f` a.e. measurable and a.e. finite; explicit constant | `port` | *deferred*. Diagonal only, same `μ` both sides | — |
| `MarcinkiewiczMain.marcinkiewicz_diagonal_finite_top` (2518) | As above with `p₁ = ∞`, `A₁ > 0` | `port` | *deferred* | — |
| `HardyLittlewood.maximalFunctionENN`, `maximalFunction` and measurability (47–300) | Closed balls, **rational radii only**, `ℝ^d` | `port` | *deferred*. Not found | — |
| `HardyLittlewood.maximalFunctionENN_hasWeakType_{top,one}` (326, 528) | Constants `1`, `5^d`; Vitali covering | `port` | *deferred* | — |
| `HardyLittlewood.maximalFunction{,ENN}_hasStrongType_pp` (897, 955) | `1 < p`; constant `hardyLittlewoodConst p d` | `port` | *deferred* | — |
| `HardyLittlewood.isLpLebesguePoint_ae{,_one}` (1028, 1233) | `f ∈ L^p`, `p > 1` or `p = 1`: `L^p` Lebesgue points | `port` | *deferred* | — |
| `LebesgueDifferentiation.lebesgueDifferentiation`, `isLebesguePoint_ae`, `MemLpGlobal.lebesguePoint_ae` (49, 69, 86) | Locally integrable; closed balls, `r → 0⁺` | `in Mathlib` | `IsUnifLocDoublingMeasure.ae_tendsto_average`, `..._norm_sub`. The source is a short specialization, which can be a thin corollary | — |

### StationaryMFG/Periodic

Everything here is real-valued unless stated, on `Fin d → ℝ` with no `NeZero d`. *Trial* means that its form depends on the torus trial.

**Periodic functions and integration**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `Basic.IsPeriodic` and closure lemmas | `f(x + k) = f x`, all `k ∈ ℤ^d`; any codomain | `port` | *trial*. `Function.Periodic` is only one-dimensional | Comp |
| `UnitCube.UnitCube`, `volume_unitCube`, `exists_int_translate_mem_unitCube`, `unique_int_translate_of_mem_unitCube` | `[0,1)^d`. Note Mathlib's torus bridge uses `Ioc` | `port` | *trial* | Comp |
| `Integral.periodicIntegral` and linearity | `∫` over the cube | `port` | *trial*. May become the torus integral | — |
| `Integral.unitCube_isAddFundamentalDomain` (105) | The cube is a fundamental domain for `ℤ^d` | `port` | *trial*. `ZSpan.isAddFundamentalDomain` nearby | Comp |
| `Integral.periodicIntegral_translate` (187) | Periodic: invariant under real translation. `_hfint` unused | `port` | *trial* | Comp |
| `Integral.lintegral_unitCube_translate_eq_{add,sub}` (246, 260) | `ℝ≥0∞`-valued periodic, measurability not assumed | `port` | *trial* | Comp |
| `TestFunctions.SmoothPeriodic`, `Module` instance, `mul`, `partialDeriv`, `const` | Bundled smooth periodic functions | `port` | *trial* | Comp |

**Periodic `L^p`**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `Lp.eLpNormPer`, `lpNormPer`, `MemLpPer` and basic lemmas (40–223) | Abbreviations on the cube | `drop` | Rejected encoding | — |
| `Lp.MemLpPer.norm_toLp_rpow_eq`, `lpNormPer_le_of_apriori` (243, 317) | Norm as an integral; `L^p` bound from integral bound | `drop` | `MemLp.eLpNorm_eq_integral_rpow_norm`. Short | — |
| `Lp.MemLpPer.integrable_mul`, `rpow_closure`, `mul_holderTriple` (423–485) | Hölder on the cube | `drop` | `MemLp.mul`, `MemLp.integrable_mul`, `MemLp.norm_rpow_div` | — |
| `Lp.AEPeriodicRep`, `AEPeriodic`, `ofPeriodic`, `AEPeriodicRep_of_MemLpPer`, `bareCoeFnOfLpPer`, `aePeriodicRepOfMemLpPer`, `periodicMeasurableRep` (521–790) | Periodic representative of an `Lp(cube)` class | `port` | *trial*. Unneeded if the torus is canonical | Comp |
| `Lp.MemLpPer.memLp_restrict_shiftedUnitCube`, `integrableOn_shiftedUnitCube` (866, 900) | Periodic: `L^p` on each translate | `port` | *trial* | Comp |
| `Lp.MemLpPer.locallyIntegrable_of_periodic` (1049) | `1 ≤ p`, periodic, `L^p` on the cube | `port` | *trial*. Key bridge to `ℝ^d` convolution | Comp |
| `LpInclusion.eLpNormPer_mono_exponent`, `lpNormPer_mono_exponent`, `MemLpPer.mono_exponent_finite`, `of_top_finite` | Unit measure: norm monotone in `p` | `in Mathlib` | `eLpNorm_le_eLpNorm_of_exponent_le`, needs probability measure | — |
| `LpInclusion.exists_ae_vector_norm_bound` (101) | Vector bound from `L^∞` components | `port` | *later*, or inline | — |
| `Translation.tendsto_eLpNorm_translate_sub` (56) | `1 ≤ p < ∞`, `g ∈ L^p(Fin d → ℝ)`: `‖g(· − y) − g‖_p → 0` | `drop` | Same as `translation_continuous_Lp` on another space; state once for finite-dimensional `E` | KR |
| `Translation.tendsto_eLpNormPer_translation_sub` (326) | `1 ≤ p < ∞`, periodic, `L^p` on the cube | `port` | *trial*. Torus: from Mathlib's Lp continuity. Not attempted | Comp |

**Mollifiers and density**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `Mollifier1D.periodicMollifier1D` and lemmas | `0 < ε < 1/2`: smooth, nonnegative, 1-periodic, integral 1 on `[0,1)` | `port` | *trial* | Comp |
| `Mollifier.periodicMollifier`, `..._smooth`, `periodicIntegral_periodicMollifier` (54–114) | Product of 1D kernels, `0 < ε < 1/2` | `port` | *trial* | Comp |
| `Mollifier.bumpKernel` and support, smoothness, integral lemmas (238–1098) | Product bump on `ℝ^d`, any `ε > 0`, sup norm support | `drop` | `ContDiffBump.normed` is the choice in `ℝ^d`. Keep only if the trial needs a product kernel | Comp |
| `Mollifier.mollifiedApprox`, `_eq_convolution`, `_periodic`, `_contDiff_of_locallyIntegrable`, `_hasFDerivAt` | Convolution on `ℝ^d` with `bumpKernel`; smooth for locally integrable `f` | `port` | *trial*. `HasCompactSupport.contDiff_convolution_*` underlies it | Comp |
| `Mollifier.mollifiedApprox_smooth` (380) | Duplicate of `_contDiff_of_locallyIntegrable` | `drop` | | — |
| `Mollifier.eLpNormPer_convolution_bumpKernel_le{,_l1}` (450, 678) | `f` measurable, periodic, `1 ≤ p < ∞`: Young with `L¹` kernel on the cube. `_hf_mem` unused | `port` | *trial*. Relax `Measurable` | Comp |
| `Mollifier.eLpNormPer_pow_mollifiedApprox_sub_le{,_bare}` (1231, 1390) | `1 ≤ p < ∞`, locally integrable: `‖k_ε * f − f‖^p ≤ ∫k_ε(t)‖f(· − t) − f‖^p dt` | `port` | *trial*. Key inequality for torus Kolmogorov–Riesz; `_bare` drops `Measurable` | Comp |
| `Mollifier.tendsto_lpNormPer_mollifiedApprox_sub{,_bare}` (1491, 1603) | `1 ≤ p < ∞`, periodic, `L^p` | `port` | *trial* | Comp |
| `Mollifier.SmoothPeriodic.exists_eLpNormPer_sub_le`, `exists_lpNormPer_sub_le` (1750, 1809) | `1 ≤ p < ∞`, periodic: smooth periodic approximant | `port` | *trial*. Mathlib's `C_c^∞` density needs a vector space, so doesn't apply to `UnitAddTorus` directly | Comp |
| `Mollifier.partialDeriv_mollifiedApprox_eq_convolution_partialKernel` (977), `partialKernel*` | Derivative falls on the kernel | `port` | *later* | — |
| `BumpKernelPeriodization.bumpKernelPer` and lemmas (113–423) | `0 < ε < 1/2`: periodized kernel is smooth and periodic | `port` | *later*; also *trial* | — |
| `BumpKernelPeriodization.convolution_partialKernel_eq_convolution_weakDeriv` (1016) | Weak derivative hypothesis `HasWeakDerivPer`; imports `WeakDerivative` | `port` | *later*, Sobolev stage | — |
| `DensityApprox.abs_periodicIntegral_mul_le_lpNormPer_mul`, `abs_periodicIntegral_mul_sub_le` (57, 112) | Hölder on the cube | `drop` | Mathlib Hölder | — |
| `DensityApprox.periodicIntegral_pairing_eq_zero_of_smooth_dense` (168) | Vanishing extends by density | `drop` | Short, and an abstract consequence of continuity | — |
| `DensityApprox.transportFunctional`, `integralIdentity_extend_*`, `abs_transportFunctional_sub_le` | Weak identity extended from smooth to `W^{1,p}` | `port` | *later*, MFG stage. Imports `Sobolev` | — |

**Duality, reflexivity, compactness**

| Declaration (line) | Hypotheses and conclusion | Class | Mathlib or action | Row |
|---|---|---|---|---|
| `LpDuality.LpPer` (61) | Abbreviation | `drop` | Rejected encoding | — |
| `LpDuality.exists_unique_representer_L2` (74) | `p = 2`, cube | `in Mathlib` | `InnerProductSpace.toDual` | Dual |
| `LpDuality.satRN`, `satRNTruncated` and lemmas (175–353) | Saturators | `generalize` | Abstract `μ`. Port one copy | Dual |
| `LpDuality.representer_memLq_and_norm_le` (403) | `1 < p < ∞`, no `2 ≤ p`; cube; a.e. measurable `g` representing `φ` on bounded functions; `g ∈ L^q`, `‖g‖_q ≤ ‖φ‖` | `generalize` | Abstract finite `μ`. **Preferred source for saturation** | Dual |
| `LpDuality.phi_eq_integral_of_bounded_simple_hyp` (717) | `1 ≤ p < ∞`, cube | `generalize` | Same as LpSpaces. Port one | Dual |
| `LpDuality.ae_eq_zero_of_integral_bounded_zero`, `unique_representer_ae` (867, 1106) | `1 < p < ∞`, cube: representer unique a.e. | `generalize` | Abstract `μ`. Only here | Dual |
| `LpDuality.inclusionL2ToLp`, `l2RestrictFunctional`, `exists_representer_norm_eq_of_p_le_two` (1186–1287) | `1 < p ≤ 2`: `L²` route | `drop` | Superseded (compiled) | Dual |
| `LpDualityRN.phiSet`, `phiSignedMeasure`, `phiRepresenter` and lemmas (52–633) | `1 ≤ p < ∞`, cube; same as LpSpaces | `generalize` | Port one copy | Dual |
| `LpDualityRN.exists_representer_norm_eq_of_two_le_p` (749) | `1 < p < ∞`, cube; `2 ≤ p` unused | `generalize` | Deleting the hypothesis compiles. Becomes the main theorem | Dual |
| `LpDualityRN.exists_representer_norm_eq` (975) | `1 < p < ∞`, cube | `drop` | Dispatcher, superseded | Dual |
| `LpReflexive.LpPer.toDual` (59) | Pairing | `in Mathlib` | `lpPairing` | Dual |
| `LpReflexive.lpPer_isReflexive` (82) | `1 < p < ∞`, cube | `drop` | Corollary of generalized reflexivity | Refl |
| `LpReflexive.sobolevPer_isReflexive`, `lpSobolev_product_isReflexive` (160, 173) | `SobolevPerLp 1 p d`; product with `LpPer` | `port` | *later* | — |
| `Reflexive.IsReflexiveNormedSpace`, `equiv`, `Hilbert.isReflexive` | Same as LpSpaces | `drop` | Duplicate; port the LpSpaces copy | Refl |
| `Reflexive.IsReflexiveNormedSpace.prod`, `.pi` (116, 170) | General real normed spaces; finite products | `port` | Only here. Needed for `W^{1,p}` | Refl |
| `Reflexive.lpPer_isReflexive_two`, `sobolevPer_isReflexive_two`, `lpSobolev_product_isReflexive_two` | `p = 2` | `drop` | Superseded | — |
| `Separability.lpPer_secondCountable`, `lpPer_separable`, `instIsSeparableRestrictUnitCube`, `pi_fin_separable` | `1 ≤ p < ∞` | `in Mathlib` | `Lp.SecondCountableTopology`, standard instances | Weak |
| `Separability.lpPer_toDual_surjective` (102) | `1 < p < ∞`, cube | `generalize` | Abstract `μ`. Becomes part of the `≃ₗᵢ` | Dual |
| `Separability.lpPer_strongDual_separable` (132) | `1 < p < ∞`, cube | `generalize` | Follows from surjectivity | Weak |
| `Separability.prodStrongDualSurj`, `strongDual_prod_separable`, `piStrongDualSurj`, `strongDual_pi_separable` | General spaces | `port` | Needed for product spaces | Weak |
| `Separability.sobolevPerLp_separable`, `sobolevPerLp_strongDual_separable`, `lpSobolev_product_strongDual_separable` | Sobolev | `port` | *later* | — |
| `WeakCompactness.weakSeqCompact_of_bounded_reflexive` (84) | General real normed `X`, reflexive, separable strong dual, bounded sequence; subsequence converges in `WeakSpace` | `port` | Depends on `Monotone/WeakTopology.lean`, not on the plan's list. From `WeakDual.isSeqCompact_closedBall` | Weak |
| `WeakCompactness.norm_inclusionInDoubleDual_le` (58) | Bound transfer | `drop` | One line from `inclusionInDoubleDualLi` | — |

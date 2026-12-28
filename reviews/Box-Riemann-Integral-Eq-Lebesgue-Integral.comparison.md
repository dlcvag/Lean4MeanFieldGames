# Fidelity comparison: Box-Riemann-Integral-Eq-Lebesgue-Integral

Auditor: codex (OpenAI); 2026-11-24.

## Source premises reconstructed first

Source inspected before opening Lean or challenge: `literature/books/foundations/Friedman1982.pdf`, §2.11, Theorem 2.11.2, printed p.62, with proof pp.64–65 (PDF leaves 35–36). Citation metadata and citation-bearing sentences were used to locate the passage.

For every finite closed interval [a,b], a<b, and every bounded real-valued function f on it that is Riemann-integrable, f is Lebesgue-integrable and its two integrals agree. Lebesgue measurability is proved, not assumed; completeness of Lebesgue measure absorbs the null discontinuity set. The two integrals are finite. This is proper integrability on a finite interval, not an improper integral. The source prints no multidimensional version. The box extension should retain boundedness as a consequence of proper Riemann integrability, use the closed-box restriction of volume, and establish integrability before identifying integrals; no dimension- or function-dependent constant occurs.

## Comparison and verdict

Verdict: PASS

Friedman's proper scalar interval integral comparison is generalized to nondegenerate finite coordinate boxes. The note explicitly discloses that the source prints the interval version only and that the box form is a generalization. Its geometry, closed domain, scalar target and proper integrability are stated plainly. This useful Euclidean extension is permitted by plan.md section 14 and verified independently below. The absence of a separately printed box theorem is not disguised as a citation to such a theorem.

The two-part conclusion in `lean/AnalysisBase/Lp/RiemannLebesgue.lean:397` is identical to `Challenges/AnalysisBase/Lp/RiemannLebesgue.lean:51` and to the note: first Lebesgue integrability on `Box.Icc I`, then equality of the two integrals. No measurability or Lebesgue integrability is assumed in advance. Dropping the source's redundant boundedness assumption is legitimate because Riemann convergence over all tag choices forces boundedness on the whole closed box. The theorem does not concern an improper integral or an arbitrary box-additive integrator.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `ι` | typing | Type bookkeeping only. |
| `ι : Type*` | ruled | Coordinate index for the finite-box extension, plan.md section 14; proof below. |
| `[Fintype ι]` | ruled | Finite-dimensional Euclidean domain, plan.md section 14; proof below. |
| `I : BoxIntegral.Box ι` | ruled | Coordinate box instead of one interval, plan.md section 14. |
| `I.lower : ι → ℝ` | ruled | Lower endpoints in that section 14 extension. |
| `I.upper : ι → ℝ` | ruled | Upper endpoints in that section 14 extension. |
| `I.lower_lt_upper : ∀ i, I.lower i < I.upper i` | standing | The source's strict finite interval endpoints in every coordinate. |
| `i` in `I.lower_lt_upper` | typing | Coordinate of the endpoint condition. |
| `f : (ι → ℝ) → ℝ` | ruled | Scalar function on the finite box, plan.md section 14. |
| `hf : BoxIntegral.Integrable I Riemann f volume` | source | Proper Riemann integrability, the source's substantive premise. |
| Existential integral value inside `hf` | source | Finite limit of tagged Riemann sums. |
| `x` in the concluding set integral | typing | Integration variable on the closed box. |

There are no project-defined structures or predicate bundles. The upstream `Box` fields have nevertheless been expanded. `IntegrationParams.Riemann` has uniform-mesh true, closed-subbox tags true, and distortion restrictions false, matching the source's ordinary tagged-sum convention.

## Independent proof of the generalization and dependence

First derive boundedness by fixing a sufficiently fine finite partition and varying just one tag: differences of sums give `|J|·|f(y)−f(z)|≤2`, hence boundedness on each closed subbox and on their union. The oscillation argument for the scalar Lebesgue criterion gives relative continuity outside a null set. Extend f by zero outside the closed box. It is continuous off the union of the null discontinuity set and the box boundary, hence Lebesgue measurable after completion. Its absolute value is bounded and supported in a finite-volume set, so it is Lebesgue-integrable. Upper and lower step functions from fine partitions enclose f on the box; their Lebesgue integrals are the corresponding Darboux sums. Those sums squeeze the Lebesgue integral to the Riemann value. This proves the finite-dimensional extension and supplies the integrability assertion before any comparison of totalized values. In dimension zero both integrals simply evaluate the function on the mass-one singleton.

There is no quantitative constant or existential function in the conclusion. The common integral depends only on f restricted to the closed box and the box I. The formal proof takes a zero extension, applies upstream `MeasureTheory.AEContinuous.hasBoxIntegral`, and uses uniqueness of the tagged-sum limit, consistent with this argument.

## Definitions and adversarial checks

Definition body: PASS. `BoxIntegral.Integrable` is existence of an actual tagged-sum limit and `IntegrableOn` is finite Bochner integrability for restricted volume. `BoxIntegral.integral` returns a chosen limit if integrable and zero otherwise; the first branch is forced by `hf`. Carrier/type: PASS, real values in finite-dimensional coordinate space. Representative independence: PASS. The Lebesgue value is invariant under a.e. modification; the Riemann premise still uses pointwise values and need not survive arbitrary null-set changes. If two integrable representatives agree a.e., the conclusion correctly identifies their integrals. Characterization: PASS, the result asserts both existence and the comparison, not merely equality of potentially meaningless zeros. Arbitrary choice: PASS, Hausdorff uniqueness of the tagged-sum limit makes the `Classical.choose` in the upstream integral irrelevant once `hf` is supplied.

The Bochner zero fallback is excluded by the explicit `IntegrableOn` conjunct, which is proved from Riemann integrability. The box zero fallback is excluded by `hf`. On a positive-volume box, f=1 yields the positive volume on both sides, so the theorem is not an identity of forced zeros; f=0 is another satisfiable example. The closed/half-open discrepancy is a finite union of null faces, so the source's endpoint convention is preserved. Strict endpoints guarantee positive finite volume; the zero-dimensional point case is correct rather than discarded. No derivative or division occurs in the theorem. The target is scalar real, so no missing vector-target completeness assumption is present. Compact-support-on-restricted-measure, L-infinity duality and L¹ weak compactness are not used. This is the full stated proper integral comparison, in standard mathematical language.

## Mechanical warnings and scope of verification

The parent auditor ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because generated book/status editions were stale, with three unrelated GPSM task warnings and a global notice concerning 388 undocumented upstream declarations. It printed no warning specific to this statement and no zero-argument `Prop` warning for its closure. This is not a claim that the whole coherence gate passed. The source, statement, challenge, relevant definitions, and proof text were inspected; this audit did not rebuild Lean or record an approval.

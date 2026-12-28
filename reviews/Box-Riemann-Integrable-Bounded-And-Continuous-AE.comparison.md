# Fidelity comparison: Box-Riemann-Integrable-Bounded-And-Continuous-AE

Auditor: codex (OpenAI); 2026-11-24.

## Source premises reconstructed first

Source inspected before opening Lean or challenge: `literature/books/foundations/Friedman1982.pdf`, §2.11, printed pp.61–64 (PDF leaves 34–36), especially the definition preceding Theorem 2.11.1 and its necessity proof. Citation metadata and citation-bearing sentences were used to locate the passage.

Friedman works on a finite closed interval [a,b], a<b, with a real bounded function and ordinary tagged Riemann sums. The necessity direction says every such Riemann-integrable function is continuous almost everywhere for Lebesgue measure. In the source, boundedness is already required by the setup, not separately derived from a filter definition of integrability. The desired box-level boundedness theorem for arbitrary normed targets is consequently a project extension; no printed source for that vector-valued statement has been identified. Tags include the closed boundary, so boundedness must include every boundary value. Finite dimension of the integration domain, no target completeness, and no initial measurability are the anticipated mathematical setting for this extension.

## Comparison and verdict

Verdict: PASS

These are the necessity ingredients of the source's criterion, generalized to finite boxes; the boundedness ingredient is additionally stated for arbitrary real normed targets. The note discloses both the lack of a separately printed companion theorem and the different target spaces. The source's definition starts with bounded scalar f, whereas the Lean filter definition must derive this property. The section 14 generalizations are valid by the direct proofs below and serve the complete box criterion and integral comparison. They do not claim an infinite-dimensional vector version of the a.e.-continuity result. This substantive relationship to the printed criterion is what supports the review, rather than an uncited theorem claim.

`lean/AnalysisBase/Lp/RiemannLebesgue.lean:114` and `:193` match `Challenges/AnalysisBase/Lp/RiemannLebesgue.lean:21` and `:30`. The note's two prose conclusions match both signatures. Its generated display shows only the first declaration; the second was inspected directly in both files, and is correctly listed in the note's `lean` array. No integrability, completeness, separability, measurability, or dimension condition on the target is silently added.

## Binder and hypothesis table

The shared rows occur in both declarations unless marked otherwise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe of `ι` (both declarations) | typing | Type-level bookkeeping only. |
| `ι : Type*` (both) | ruled | Finite coordinate-box extension, plan.md section 14; proved below. |
| `[Fintype ι]` (both) | ruled | Finite-dimensional Euclidean domain, plan.md section 14; proved below. |
| Universe of `E` (boundedness only) | typing | Type-level bookkeeping only. |
| `E : Type*` (boundedness only) | ruled | Normed target extension, plan.md section 14; proved below. |
| `[NormedAddCommGroup E]` (boundedness only) | ruled | Norm and subtraction used to compare tagged sums; plan.md section 14 and proof below. |
| `[NormedSpace ℝ E]` (boundedness only) | ruled | Real-volume weights on Riemann sums; plan.md section 14 and proof below. |
| `I : BoxIntegral.Box ι` (both) | ruled | Nondegenerate coordinate box, plan.md section 14. |
| `I.lower : ι → ℝ` (both) | ruled | Lower endpoints of the section 14 box extension. |
| `I.upper : ι → ℝ` (both) | ruled | Upper endpoints of the section 14 box extension. |
| `I.lower_lt_upper : ∀ i, I.lower i < I.upper i` (both) | standing | Strict interval ordering in each coordinate. |
| `i` in `I.lower_lt_upper` (both) | typing | The coordinate of the order condition. |
| `f : (ι → ℝ) → E` (boundedness only) | ruled | Vector-valued form, plan.md section 14; proof below uses only normed-space operations. |
| `f : (ι → ℝ) → ℝ` (continuity only) | ruled | Scalar function on the box, plan.md section 14; source remains scalar. |
| `hf : BoxIntegral.Integrable I Riemann f volume` (both) | source | Proper tagged Riemann integrability, the substantive hypothesis. |
| Existential limit value in `hf` (both) | source | A finite limit of tagged sums in the target. |
| Bound existentially implicit in `IsBounded` (boundedness conclusion) | source | Ordinary boundedness; no universal bound is asserted. |
| `x` in the restricted-volume a.e. quantifier (continuity conclusion) | source | Continuity at almost every point of the closed box. |
| Approaching points in `ContinuousWithinAt` (continuity conclusion) | source | Relative continuity within the closed domain. |

The fields of upstream `Box` are expanded to make nondegeneracy explicit. There is no project-defined bundle or predicate in either statement. The fixed upstream Riemann parameters require uniform mesh and tags in closed subboxes, with no distortion restriction; they implement the source's convention.

## Independent proof of the generalizations and dependence

Riemann convergence gives a finite partition P such that all tag choices have sums within 1 of the limiting integral. Fix J in P and choose one fixed tag z in its closed box. Vary only J's tag to an arbitrary y in that closed box. The difference of the sums is exactly |J|·(f(y)−f(z)), with norm at most 2. Since |J|>0, `‖f(y)‖≤‖f(z)‖+2/|J|`. Take the maximum of these finitely many bounds. Closed subboxes cover the original closed box, including boundary points. This requires no compactness or completeness of E: existence of the integral is already given, and only subtraction, scalar multiplication, and norms are used. It is therefore a legitimate normed-space generalization under section 14, useful also for Bochner-valued integration.

For scalar continuity, fix η>0. On each subbox whose interior meets a point of relative oscillation greater than η, choose two tags with scalar values differing by more than η and choose their signs consistently as high and low. Comparing the two sums bounds η times the total volume of these bad subboxes by the prescribed Riemann-sum error. The finite partition boundary has measure zero. Let the error tend to zero, then take the countable union over η=1/k. The discontinuity set is null. This proves the multidimensional scalar extension under section 14, and explains why the conclusion is not asserted for arbitrary E.

The boundedness witness can depend on f, I, E and the integrability proof through the chosen partition; the property itself is independent of proof choices. No dimension-only estimate or common bound for all f is claimed. Continuity supplies a null exceptional set depending on f and I, with no additional uniformity promise.

## Definitions, vacuity, junk values, and traps

Definition body: PASS. `Integrable` means existence of a tagged-sum limit, `Bornology.IsBounded` is ordinary metric boundedness, and `ContinuousWithinAt` is actual relative continuity. Carrier/type: PASS, vector values only for boundedness and real values for continuity. Representative independence: PASS for equality on the closed box; neither conclusion falsely treats arbitrary a.e.-equal representatives as interchangeable for pointwise Riemann integrability. Characterization: PASS, the statements claim exactly the two necessary properties and the note expressly presents them as companions, not as the full criterion. Arbitrary choice: PASS, no selected or totalized integral appears in either conclusion; the proof's selections satisfy explicit estimates.

Constant functions are nonvacuous examples in every real normed target, including incomplete targets. Nondegenerate boxes have positive finite volume; thus the proof's division by a subbox volume is justified and cannot become division by zero. In zero coordinate dimension the domain is a singleton, so the image is bounded and continuity automatic. The source and formal signatures include the boundary in boundedness, which is important because tags may lie on it. The real-valued restriction on a.e. continuity avoids the well-known vector-valued Riemann-integrability pitfall. There is no differentiability, integration fallback, L¹ compactness, L-infinity duality, or compact-support hypothesis in the statements. The hypotheses are standard and the companion targets are explicitly named as such.

## Mechanical warnings and scope of verification

The parent auditor ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because generated book/status editions were stale, with three unrelated GPSM task warnings and a global notice concerning 388 undocumented upstream declarations. It printed no warning specific to this statement and no zero-argument `Prop` warning for its closure. This is not a claim that the whole coherence gate passed. The source, statement, challenge, relevant definitions, and proof text were inspected; this audit did not rebuild Lean or record an approval.

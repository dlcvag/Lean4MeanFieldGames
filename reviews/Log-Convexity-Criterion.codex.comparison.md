# Fidelity comparison: Log-Convexity-Criterion

Auditor: codex.

## Premises first — source reconstruction

Written before opening the full note, its Lean module, or its challenge. The citation metadata says `sources: []`. There is no cited printed source from which to reconstruct premises, quantifiers, standing assumptions, or conventions. The citation/fidelity search identifies this as a project lemma, not a transcription of a published theorem. No source premise will be inferred from the implementation or attributed to a paper. The applicable route is the project-lemma ruling in plan.md section 7: inspect the disclosure and supply an independent mathematical proof sketch. The reconstruction of the proposed lemma below is explicitly a reconstruction of the project claim, not of an unavailable source.

## Project claim and comparison

For every real T≥0, every open I⊆ℝ containing [0,T], and every F:ℝ→ℝ which is C² and strictly positive on I, assume F′(t)²≤F(t)F″(t) for each t∈(0,T). The conclusion is convexity of log∘F on the closed interval [0,T]. No unstated global differentiability, connectedness of I, or strict positivity of T is assumed.

The note carries `sources: []` and `project-lemma` and explicitly disclaims a printed source. Its private provenance supplies no independently verifiable paper citation, but the section 7 project-lemma route applies. The mathematical Statement agrees with `lean/AnalysisBase/Convex/PowerLogCriteria.lean:123` and `Challenges/AnalysisBase/Convex/PowerLogCriteria.lean:44`; their full signatures match after whitespace normalization. The hypothesis is on the open interval, the conclusion on the closed interval, and the open-neighborhood regularity is identical.

## Binder and hypothesis table

The mathematical data are universally quantified. Since no printed source is cited, the proposed mathematical assumptions are classified under the project-lemma ruling, not as source assumptions.

| Binder or hypothesis | Classification |
|---|---|
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `_hT : 0 ≤ T` | ruled (plan.md section 7, project-lemma ruling) |
| `I : Set ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hI : IsOpen I` | ruled (plan.md section 7, project-lemma ruling) |
| `hIT : Set.Icc 0 T ⊆ I` | ruled (plan.md section 7, project-lemma ruling) |
| `F : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hF_cd : ContDiffOn ℝ 2 F I` | ruled (plan.md section 7, project-lemma ruling) |
| `hF_pos : ∀ t ∈ I, 0 < F t` | ruled (plan.md section 7, project-lemma ruling) |
| `hineq : ∀ t ∈ Set.Ioo 0 T, (deriv F t)^2 ≤ F t * deriv (deriv F) t` | ruled (plan.md section 7, project-lemma ruling) |
| bound `t : ℝ` in `hF_pos`, `hineq` and the conclusion function | typing |
| bound membership `t ∈ I` in `hF_pos` | ruled (plan.md section 7, project-lemma ruling) |
| bound membership `t ∈ Set.Ioo 0 T` in `hineq` | ruled (plan.md section 7, project-lemma ruling) |

## Independent proof and semantic checks

At each t∈I, openness gives a whole neighborhood where F is positive and C². The ordinary chain and quotient rules yield

(log F)″(t) = (F(t)F″(t)−F′(t)²)/F(t)².

The denominator is strictly positive. The hypothesis makes this nonnegative on (0,T). Hence (log F)′ is nondecreasing there and log F is convex there by the mean-value theorem. Continuity of log F on I extends the convexity inequality to both endpoints of [0,T]. For T=0 the interval is a singleton and convexity holds directly. This proves the entire stated project claim, rather than just a pointwise second-derivative fact.

Definitions: `ContDiffOn ℝ 2` means C² on I, and openness converts within-set differentiability into ordinary differentiability at every relevant point. `deriv (deriv F)` is therefore the actual second derivative, not Lean's zero fallback. Strict positivity makes `Real.log` the ordinary real logarithm and prevents its zero/negative-base extension from influencing the result. Mathlib's `ConvexOn` is convexity of the domain plus the full two-point convex-combination inequality, including arbitrary nonnegative weights adding to one. Its body and carrier characterize the stated notion, independently of representatives and arbitrary choices. There are no custom definitions or structures.

Nonvacuity: choose T=1, I=ℝ and F(t)=exp(t). Both sides of the assumed inequality are exp(2t), and the conclusion says t↦t is convex. Choosing F(t)=exp(t²) gives a strict second-derivative test, so the claim is not confined to constant or affine conclusions. T=0 is retained. No integral or division occurs in the theorem; the proof's division is by F²>0.

There are no existential constants or witnesses: convexity is asserted for exactly the given F and interval. The standard real-variable assumptions are readable; I need not itself be convex because the target interval is. None of the compact-support, L∞ duality, L¹ weak-compactness or missing vector-target assumptions applies.

Verdict: PASS
The logarithm and derivatives are genuine, endpoint continuity is supplied, and the note, challenge and Lean express the same true project lemma.

## Mechanical warnings and scope of validation

`mfg.py coherence` reported an out-of-date `docs/ledger.csv` (1641 notes, one problem), plus claimed-task warnings for Power-Convexity-Criterion and Trace-Product-Square-Dimension-Bound. No statement-specific warning was printed. The global notice that 379 upstream declarations lack notes is a documentation backlog, not an extra premise. No argument-free project `Prop` warning occurred. The existing export contains only the target theorem in each local statement closure; direct inspection agrees that there are no project-defined bundles or hidden hypothesis fields. These modules import Mathlib only. No other auditor’s comparison was read. This is a fidelity audit, not a new build or kernel replay. The comparison is checked with `mfg.py audit-form`.

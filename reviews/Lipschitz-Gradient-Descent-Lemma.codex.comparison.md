# Fidelity comparison: Lipschitz-Gradient-Descent-Lemma

## Premises recorded before reading Lean or challenges

All eight requested notes have `sources: []` and the `project-lemma` tag. No printed source is identified, and `literature/` is absent in this checkout. Thus no paper premises or citations can honestly be certified. The corresponding harvest task is provenance, not a substitute for a checked printed source. The mathematical baseline below is reconstructed from the note as a proposed project lemma under plan.md section 7, “Restricted statements and project lemmas”; it was written before opening the implementation or challenge.

For every real normed space G, real-valued f with a Fréchet derivative field D everywhere, and real L satisfying the global operator-norm Lipschitz inequality, every x,y obey the absolute tangent error bound L/2 times squared distance. The Hilbert-space version replaces D by a gradient field. No positivity of L is needed in a zero-dimensional space.

Verdict: PASS

Both exact L/2 bounds agree with the note, and the global derivative hypotheses exclude derivative fallback values.

## Binder classification

Because these are source-free project lemmas, mathematical premises are classified under the explicit project-lemma ruling, not falsely attributed to a printed source. Shared-context rows apply separately to each theorem in that context. Quantifiers inside hypotheses are spelled out in their rows. There are no project-defined structures or bundles hiding additional premises.

### abs_sub_tangent_le_of_lipschitz

| Binder or hypothesis | Classification |
|---|---|
| G : Type* | typing |
| NormedAddCommGroup G | ruled (plan.md section 7, project-lemma ruling) |
| NormedSpace ℝ G | ruled (plan.md section 7, project-lemma ruling) |
| f : G → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| D : G → StrongDual ℝ G | ruled (plan.md section 7, project-lemma ruling) |
| L : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hD : ∀ z : G, HasFDerivAt f (D z) z | ruled (plan.md section 7, project-lemma ruling) |
| hlip : ∀ z₁ z₂ : G, ‖D z₁ - D z₂‖ ≤ L * ‖z₁ - z₂‖ | ruled (plan.md section 7, project-lemma ruling) |
| x : G | ruled (plan.md section 7, project-lemma ruling) |
| y : G | ruled (plan.md section 7, project-lemma ruling) |

### abs_sub_inner_le_of_lipschitz_gradient

| Binder or hypothesis | Classification |
|---|---|
| E : Type* | typing |
| NormedAddCommGroup E | ruled (plan.md section 7, project-lemma ruling) |
| InnerProductSpace ℝ E | ruled (plan.md section 7, project-lemma ruling) |
| CompleteSpace E (Hilbert convention) | ruled (plan.md section 7, project-lemma ruling) |
| f : E → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| gf : E → E | ruled (plan.md section 7, project-lemma ruling) |
| L : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hgrad : ∀ z : E, HasGradientAt f (gf z) z | ruled (plan.md section 7, project-lemma ruling) |
| hlip : ∀ z₁ z₂ : E, ‖gf z₁ - gf z₂‖ ≤ L * ‖z₁ - z₂‖ | ruled (plan.md section 7, project-lemma ruling) |
| x : E | ruled (plan.md section 7, project-lemma ruling) |
| y : E | ruled (plan.md section 7, project-lemma ruling) |

## Mathematical comparison and independent check

The Fidelity section explicitly identifies a project lemma. No source theorem is cited, and the absence claim about prior library availability is historical context, not a mathematical premise audited here.

The statements at lean/AnalysisBase/Convex/GradientQuadraticBounds.lean:97 and :267 match Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean, including absolute value, operator norm, global quantifiers and coefficient 1/2. The general note's angle brackets mean evaluation of a continuous functional, not an unmentioned inner product. `StrongDual ℝ G` is the continuous linear dual. `HasGradientAt` means `HasFDerivAt` with the functional obtained by inner product against gf; it does not merely postulate a chosen vector called a gradient. Completeness matches the note's Hilbert setting.

Independent proof: put w=y-x and e(t)=f(x+tw)-f(x)-tD(x)w. The chain rule gives e′(t)=(D(x+tw)-D(x))w and the operator norm bound gives |e′(t)|≤Lt‖w‖² for 0≤t≤1. The derivatives of (L/2)t²‖w‖²±e(t) are nonnegative, so both functions are nondecreasing on [0,1]. Endpoint evaluation yields the two desired inequalities. Only real one-dimensional calculus is used, so normed-space generality requires no Banach assumption. The Hilbert version follows from the isometric inner-product-to-dual identification.

There is no integration predicate or junk integral, and the derivative is explicitly witnessed everywhere. If G has two distinct points, `hlip` forces L≥0; in a singleton space all displacements and errors are zero even when L<0. Hence omission of an explicit L≥0 is correct. Constant f with D=0 and L=0 supplies a witness, and f(t)=Lt²/2 on ℝ for L≥0 attains the constant. The conclusion uses the same universally supplied L, without a dimension-, point-, or function-dependent existential enlargement. No convexity is required or smuggled into the target. The complete two-sided error bound is established.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. For this note it reports that the task points to an empty note, names a different challenge (the task challenge field is empty), and remains claimed although the proof is present. It also reports a stale ledger globally. These are record synchronization issues, not additional mathematical hypotheses; none were repaired in this comparison-only task. It emits no argument-free `Prop` warning for these targets. The global upstream-note backlog is 370 declarations; it is not a claim that the targets assume a hidden theorem. Direct inspection finds only standard Mathlib predicates in these signatures and no local predicate wrapper.

The challenge imports Mathlib only and does not import its implementation. Target signatures were compared as text, including surrounding section variables; no kernel replay or new build is claimed. No other system's comparison or seeded-test answer was read. The compact-support/restricted-measure, L-infinity duality, L1 compactness and vector-valued integration traps do not occur: these are real scalar functions and finite-dimensional operators or explicit derivative pairings.

Source availability follow-up: the main checkout has the shared `literature/` collection. A filename search there for the three harvest arXiv identifiers and distinctive title words found no matching source file. No bibliography reference appears in this note, so no claim of verified paper correspondence is made.

Validation: `mfg.py audit-form` accepted this comparison's verdict line and binder tables. Only the requested comparison files were written; no audit record or Git write was made.

# Fidelity comparison: Convex-Negative-Power-Product

## Premises recorded before reading Lean or challenges

All eight requested notes have `sources: []` and the `project-lemma` tag. No printed source is identified, and `literature/` is absent in this checkout. Thus no paper premises or citations can honestly be certified. The corresponding harvest task is provenance, not a substitute for a checked printed source. The mathematical baseline below is reconstructed from the note as a proposed project lemma under plan.md section 7, “Restricted statements and project lemmas”; it was written before opening the implementation or challenge.

For every real a,b ≤ 0, the positive-quadrant function x^a y^b is convex. For every finite index set and every nonpositive real exponent family, the analogous product on the positive orthant is convex. Positive bases use exp(a log x); zero exponents and the empty family are included.

Verdict: PASS

The positive-base convexity claims are true and covered by both implementation and challenge. This is a project lemma, not certification of an Epstein–Zin paper theorem.

## Binder classification

Because these are source-free project lemmas, mathematical premises are classified under the explicit project-lemma ruling, not falsely attributed to a printed source. Shared-context rows apply separately to each theorem in that context. Quantifiers inside hypotheses are spelled out in their rows. There are no project-defined structures or bundles hiding additional premises.

### convexOn_rpow_mul_rpow

| Binder or hypothesis | Classification |
|---|---|
| a : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| b : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| ha : a ≤ 0 | ruled (plan.md section 7, project-lemma ruling) |
| hb : b ≤ 0 | ruled (plan.md section 7, project-lemma ruling) |

### convexOn_prod_rpow_pi

| Binder or hypothesis | Classification |
|---|---|
| ι : Type* | typing |
| s : Finset ι (finite set of factors) | ruled (plan.md section 7, project-lemma ruling) |
| a : ι → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| ha : ∀ i : ι, a i ≤ 0 | ruled (plan.md section 7, project-lemma ruling) |

## Mathematical comparison and independent check

The Fidelity section explicitly calls this a project lemma. No bibliography citation or printed premise is supplied. The harvested application is motivational and is not counted as proved by this note.

At lean/AnalysisBase/Convex/PowerProduct.lean:28 and :58 the two signatures match Challenges/AnalysisBase/Convex/PowerProduct.lean. The finite-family prose is obtained by taking `s = Finset.univ` on a finite index type. Lean additionally permits a finite set of factors in an arbitrary ambient index type. The ambient positivity and exponent hypotheses range over every coordinate, even those outside s; this does not exclude any finite-family instance asserted in the note. The unused coordinates are harmless, though documenting `s` explicitly would make the prose closer to the general signature. This algebraic generality is justified by the following proof, with no topology or finite-dimensional argument needed.

Independent proof: the orthant is convex and nonempty (all coordinates equal to one). For every positive vector let H(x)=Σ(i∈s) a_i log(x_i). Concavity of each coordinate logarithm, multiplied by a_i≤0, makes H convex. Monotonicity and convexity of exp give exp(H(tx+uy))≤exp(tH(x)+uH(y))≤t exp(H(x))+u exp(H(y)) for all nonnegative t,u summing to one. On positive bases exp(H) is exactly the product. The two-coordinate case follows with two factors. This proves the actual generalized signature, not just its finite-dimensional instance.

`ConvexOn` includes convexity of the domain and the inequality at all its points and all weights. `Real.rpow` has totalized values elsewhere, but no evaluation relevant to the assertion leaves the positive orthant. No logarithm at zero or negative base is used. Zero exponents give factors one; an empty product is the constant one. There are no existential constants or chosen witnesses. The result does not assert strict convexity or a boundary extension; singular negative powers explain the positive open domain. The note proves its complete advertised convexity claim, not the whole aggregator application.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. For this note it reports that the task points to an empty note, names a different challenge (the task challenge field is empty), and remains claimed although the proof is present. It also reports a stale ledger globally. These are record synchronization issues, not additional mathematical hypotheses; none were repaired in this comparison-only task. It emits no argument-free `Prop` warning for these targets. The global upstream-note backlog is 370 declarations; it is not a claim that the targets assume a hidden theorem. Direct inspection finds only standard Mathlib predicates in these signatures and no local predicate wrapper.

The challenge imports Mathlib only and does not import its implementation. Target signatures were compared as text, including surrounding section variables; no kernel replay or new build is claimed. No other system's comparison or seeded-test answer was read. The compact-support/restricted-measure, L-infinity duality, L1 compactness and vector-valued integration traps do not occur: these are real scalar functions and finite-dimensional operators or explicit derivative pairings.

Source availability follow-up: the main checkout has the shared `literature/` collection. A filename search there for the three harvest arXiv identifiers and distinctive title words found no matching source file. No bibliography reference appears in this note, so no claim of verified paper correspondence is made.

Validation: `mfg.py audit-form` accepted this comparison's verdict line and binder tables. Only the requested comparison files were written; no audit record or Git write was made.

# Fidelity comparison: Mathlib-Unif-Integrable

## Source premises reconstructed before reading the note body or Lean definition

The front matter identifies Mathlib as upstream and has `sources: []`.
There is no paper or book citation to verify in `literature/`; this is an
upstream-definition audit under plan.md section 14. The source read first
was only the module documentation of
`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/UniformIntegrable.lean`,
under “Main definitions”; no declaration bodies had been opened.

That documentation specifies a family of functions on a measure space,
an Lp exponent, and the following quantifier order: for every positive
tolerance epsilon, there exists a positive measure threshold delta such
that, for every set of measure smaller than delta and every family index,
the Lp seminorm restricted to that set is smaller than epsilon. Delta may
depend on the family, exponent, measure and epsilon, but not on the set or
index. The module calls this the measure-theoretic notion. It separately
describes `UniformIntegrable`, the probability-theoretic notion, as adding
measurability and uniform boundedness of the Lp norms. These additions must
not be silently imposed on `UnifIntegrable`.

The prose does not specify the exact type of the exponent, the target
space structure, whether sets must be measurable, or strict versus
nonstrict comparisons at the thresholds. Those points remain to be checked
against the upstream declaration rather than guessed from the name. It
states no finite-measure, nonempty-family, integrability, completeness, or
positive-exponent assumption. Its word “sequence” describes an indexed
family; the actual index type is to be checked below.

## Verdict and source identification

Verdict: PASS

The Statement is an exact mathematical description of the pinned upstream
predicate, including its extended-valued seminorm convention. It neither
adds global measurability or boundedness hypotheses nor confuses this
predicate with `UniformIntegrable`. No challenge is claimed or required
for this upstream definition. The comparison uses Mathlib revision
`074063781836922cb02701cd12943c9f51731afa`, recorded in
`lake-manifest.json`, and these local source locations:

- `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/UniformIntegrable.lean:67`:
  definition of `UnifIntegrable`.
- The same file, line 78: `unifIntegrable_iff`, the exact epsilon–delta
  characterization; line 192: its measurable-set variant; line 201:
  invariance under almost-everywhere equality.
- `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:92`:
  `eLpNorm`, including its measurability guard and endpoint branches.

No other system's comparison was read. Only this comparison was written.

## Binder and hypothesis accounting

Here `source` refers to the pinned upstream definition and its stated
characterization. There is no project-defined structure or bundle in the
statement, so there are no hidden project fields to classify.

| Binder or hypothesis | Classification | Account |
| --- | --- | --- |
| Universe levels `u_1`, `u_2`, `u_3` | typing | Sizes of the three arbitrary types; no cardinality restriction. |
| `α : Type u_1` | source | Underlying measure space. |
| `β : Type u_2` | source | Codomain of each function. |
| `ι : Type u_3` | source | Arbitrary index set, not necessarily countable or inhabited. |
| `[NormedAddCommGroup β]` | source | Exactly the codomain structure in the upstream declaration and note. |
| `{x : MeasurableSpace α}` | source | The sigma algebra denoted by Sigma in the note. |
| `f : ι → α → β` | source | Arbitrary family of actual functions; no measurability premise. |
| `p : ENNReal` | source | Any exponent in `[0, ∞]`, including zero and infinity. |
| `μ : Measure α` | source | Arbitrary measure on that sigma algebra; no finiteness assumption. |
| Limit parameter `t : ENNReal` tending to zero | source | Small-set measure threshold in the defining supremum. |
| Supremum index `i : ι` | source | All members of the family. |
| Supremum set `s : Set α` | source | All subsets, not just measurable ones. |
| Supremum condition `μ s ≤ t` | source | Includes the boundary of the threshold. |
| Characterization tolerance `ε : ENNReal` | source | Universally quantified before the threshold witness. |
| Characterization condition `0 < ε` | source | Strictly positive tolerances. |
| Witness `δ : ENNReal` | source | Existential, depending on the family and tolerance. |
| Witness condition `0 < δ` | source | Strictly positive measure threshold. |
| Characterization index `i : ι` | source | Universally quantified after choosing delta. |
| Characterization set `s : Set α` | source | Universally quantified after choosing delta. |
| Characterization hypothesis `μ s ≤ δ` | source | Sole condition on the tested set. |

The output is `Prop`. The comparison inequality is the required property,
not an additional hypothesis. There are no `excess` binders and no
unrecorded generalization needing a ruling. Section 14's general-measure
setting is also appropriate to the note's identified Lp applications.

## Source against note; note against Lean

At `vault/AnalysisBase/Lp/Mathlib-Unif-Integrable.md:15`, all ambient data
match the declaration. At line 17 the iterated supremum is exactly Lean's
supremum over indices, sets and proofs of the measure inequality. Empty
suprema in `[0, ∞]` are zero, as required for an empty family.

Lean uses `Tendsto F (𝓝 0) (𝓝 0)` on `ENNReal`, whereas the note writes a
right-hand limit. This is equivalent here: zero is the left endpoint, and
`F 0 = 0` because every eligible set is null, its restricted measure is
zero, and `eLpNorm` for zero measure is zero even for arbitrary functions.
Consequently including the endpoint does not change the limit.

Line 19 matches `unifIntegrable_iff` literally. The informal upstream
“smaller than” wording and the nonstrict inequalities are equivalent by
shrinking positive tolerances and thresholds. Positive finite real
tolerances suffice by cofinality near zero in `ENNReal`; an infinite
tolerance adds no requirement. Delta can likewise be made finite. Its
dependence is on `f`, `p`, `μ`, and epsilon, never on `i` or `s`.

The use of all subsets is intentional. Mathlib's measure and restriction
are defined on arbitrary sets; the measurable-set characterization at
line 192 confirms that this has the intended strength. A measurable
superset of the same outer measure and monotonicity of the restricted
seminorm give the converse direction. No measurable-set premise has
been silently dropped.

The Fidelity paragraph's power-integral explanation is the usual
finite positive exponent interpretation: for `0 < p < ∞`, raising a
small seminorm bound to the positive power `p` gives precisely uniform
smallness of the nonnegative extended integrals, and conversely taking
roots gives the seminorm bound. This uses extended nonnegative integrals,
not Lean's totalized real-valued Bochner integral. The paragraph would
be clearer with `0 < p < ∞` written explicitly; its formula is not an
infinity-exponent definition. The Statement itself uses `eLpNorm`
throughout, and the Behaviour section explicitly treats both exceptional
endpoints, so no endpoint is omitted or incorrectly formalized.

## Separate definition verdicts

- **Body: PASS.** The limit and its quantified characterization agree
  with the definition, not just with a consequence of it.
- **Carrier/type: PASS.** A predicate on arbitrary indexed functions to a
  normed additive commutative group is exactly the upstream carrier. No
  completeness, vector-space structure, or global `MemLp` hypothesis is
  being assumed or promised.
- **Independence of representatives: PASS.** Although functions are
  supplied as representatives, changing each one on a `μ`-null set
  preserves its restricted seminorm for every set. Restricted measures
  preserve the almost-everywhere equality. This is also established by
  `unifIntegrable_congr_ae`, with `eLpNorm_congr_ae` in
  `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Basic.lean:563`.
- **Characterization: PASS.** The note defines uniform absolute continuity
  of restricted seminorms. It does not substitute global Lp boundedness,
  tail tightness, or convergence for the actual predicate. Its distinction
  from `UniformIntegrable` is correct.
- **Arbitrary choice and junk values: PASS.** No chosen representative or
  witness determines the predicate. Classical decidability in `eLpNorm`
  does not introduce a choice-dependent value. The guard returns infinity
  for functions that are not almost-everywhere strongly measurable under
  the restricted measure; the note explicitly explains that convention.
  The zero-exponent branch is also explicitly disclosed. There is no
  derivative or potentially nonintegrable Bochner integral in the body,
  and the finite-exponent reciprocal is used only off zero and infinity.

## Boundary cases, vacuity, and adversarial examples

The zero family satisfies the predicate for every measure and exponent;
all restricted seminorms vanish. Empty index types and zero measures are
legitimate vacuous cases, confirmed by `unifIntegrable_of_isEmpty` and
`unifIntegrable_zero_meas` in the upstream file at lines 206 and 208.
These do not make the definition vacuous in general: on `[0,1]`, the
family `f_n = n * 1_(0,1/n)` has restricted L1 seminorm one on sets whose
measures tend to zero, so it fails the predicate despite bounded L1 norms.
This also checks the familiar boundedness-versus-equi-integrability trap.

At `p = 0`, a globally almost-everywhere strongly measurable function
remains so under restriction, and its `eLpNorm` is zero. This proves the
note's qualified assertion. It does not assert that arbitrary
nonmeasurable functions have zero seminorm.

At `p = ∞`, the note's sigma-finite nonatomic assertion is sound. Small-set
control with any finite tolerance first forces local almost-everywhere
strong measurability. In a sigma-finite nonatomic space, split a countable
finite-measure cover into countably many measurable pieces smaller than
the resulting positive threshold. This yields global almost-everywhere
strong measurability. If a function is nonzero on a positive-measure set,
some norm superlevel set with positive level has positive measure. Take
the tolerance below that level and use nonatomicity and sigma-finiteness
to choose a subset of arbitrarily small positive measure. Its essential
supremum contradicts the asserted bound. This argument also handles the
fact that global measurability was not an initial hypothesis.

For the note's nonsigma-finite example, take the full power-set sigma
algebra on an uncountable set and assign zero to countable sets and
infinity to uncountable sets. This is a countably additive measure. Every
uncountable set splits into two uncountable sets, so it has no atoms;
all sufficiently small sets are null. Thus the constant one passes even
at infinity without being zero almost everywhere. The weighted atomic
example is also correct: with singleton mass `2^(-n)`, a set of mass at
most `2^(-N-1)` contains no index at most `N`, and `1/n` is bounded there
by `1/(N+1)`, which tends to zero.

The nonmeasurable sign-function example in the Fidelity section is valid.
If it passed at tolerance one, some positive threshold would make its
restriction to every smaller measurable interval almost-everywhere
strongly measurable. Partition `[0,1]` into finitely many such intervals;
gluing would make the function globally almost-everywhere strongly
measurable. For completed Lebesgue measure this makes its level set
measurable, contradicting the chosen nonmeasurable set. Its norm is
nevertheless identically one, whose small-set integrals tend uniformly
to zero. Thus the measurability guard makes a real difference.

Lack of a global bound is genuine, even on some finite measure spaces:
on a one-point probability space, the family of constants `f_n = n`
satisfies small-set control with delta less than one, but has unbounded
L1 norms. On the real line the constant one has small-set control at
`p = 1` and infinite global L1 norm and tails. These examples support,
and do not contradict, the note's carefully limited claims.

## Readability, weak targets, and mechanical checks

The title and the quantified statement are standard and readable; the
extended-valued notation is linked to its explanatory note. There is no
weak substitute for a theorem here: this is explicitly a definition.
No compact-support or boundary convention, scalar duality assertion, or
weak-subsequence conclusion is present. The target-space structure is
sufficient for exactly the seminorm property being defined.

`mfg.py coherence` completed with 1648 notes and two problems, both
unrelated to this statement: the built book edition and built status
edition are out of date. It printed no mechanical warnings, in particular
none about a zero-argument `Prop` in this statement's closure. It also
reported 380 upstream declarations without notes project-wide. No
records or generated outputs were rewritten.

Validation: `mfg.py audit-form reviews/Mathlib-Unif-Integrable.codex.comparison.md`.

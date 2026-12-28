# Fidelity comparison (codex)

## Source premises reconstructed before opening Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, bibliography key
`MR2001996` (sixth edition; the local PDF carries the later Springer printing).
Only citation metadata, including its summaries, was inspected before the source;
no note Statement, Lean implementation, challenge, or other auditor comparison
was read before this reconstruction was written.

Standing conventions: Chapter 2, pp. 8–11, uses Borel sigma-algebras on finite
Euclidean spaces, measurable coordinate random variables, and probability
measures of total mass one. It declares probability spaces complete on p. 8.
Finite-dimensional distributions concern all Borel rectangles, not just smooth
test functions. No smoothness or moment hypothesis may be silently substituted
for the theorem being asserted.

Theorem 2.1.5, p. 11: for a parameter set T and dimension n, a family
ν indexed by finite lists of times assigns probability measures on (ℝⁿ)^k.
For every permutation and all Borel rectangles it obeys (K1), with the inverse
permutation on the sets; for every appended list it obeys (K2), marginalization
over the added coordinates. The conclusion existentially chooses Ω,F,P and a
process X, all depending on the entire input family, with measurable X_t for
every t and precisely the prescribed finite-dimensional laws.

The printed statement does not explicitly require distinct times. Taken
literally this is false: independent standard normal product measures for every
list obey (K1) and (K2), yet assigning the list (t,t) a product law contradicts
the diagonal law of (X_t,X_t). For the rectangle [0,∞)² its probability would
be 1/4, while the singleton marginal requires 1/2. A correct reading must use
distinct times, or impose diagonal consistency for repetitions. This discrepancy
must be checked against the project's recorded correction, not concealed.

## Source against note and note against Lean

Verdict: PASS — the note explicitly discloses the necessary distinct-times
correction, and both targets faithfully state its corrected Euclidean theorem
and its justified standard Borel generalization.

Compared `vault/AnalysisBase/Stochastic/Kolmogorov-Extension-Theorem.md` with
`Challenges/AnalysisBase/Stochastic/KolmogorovExtension.lean:35` and
`Challenges/AnalysisBase/Stochastic/KolmogorovExtension.lean:49`. The original
premises and their defect are reconstructed above independently. The correction
is recorded in `paper_registry/misprints/Oksendal2003.md`, row 1, and
`paper_registry/Oksendal2003.toml`, finding `OKS-KOLMOGOROV-DISTINCT-TIMES`.
It is not a silent claim that the literal printed theorem is valid.

K1 has the correct inverse permutation: evaluating a rectangle at reordered
times t∘σ gives the original law on the rectangle F∘σ⁻¹. K2 restricts the
same injective list of k+m times using `Fin.castAdd m` and appends exactly m
unrestricted coordinates with `Fin.append`. The conclusion is the full joint
rectangle law for every injective list and all Borel rectangles, not merely
one-dimensional marginals. ν is syntactically defined on all lists, but its
values on noninjective lists occur in neither the operative hypotheses nor the
conclusion. Any choice there is immaterial.

## Binder table: projective-family target

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| Universes of `ι` and `X i` | typing | Set-size bookkeeping. |
| `ι : Type*` | source | Arbitrary parameter set; no countability restriction. |
| `X : ι → Type*` | ruled (plan.md section 14, measure-theory setting) | Standard Borel targets in place of fixed ℝⁿ; proof sketch below. |
| `[∀ i, MeasurableSpace (X i)]` | typing | Specifies each sigma-algebra. |
| Coordinate index `i : ι` in the space assumptions | source | All coordinates. |
| `[∀ i, StandardBorelSpace (X i)]` | ruled (plan.md section 14) | Precisely the target regularity used by the generalized proof. |
| `P : ∀ I : Finset ι, Measure (∀ i : I, X i)` | source | Finite-dimensional laws in finite-set notation. |
| Finite index set `I` in the family and probability assumption | source | Every finite collection of distinct indices. |
| Subtype coordinate `i : I` | typing | Membership supplies a well-typed dependent product coordinate. |
| `[∀ I, IsProbabilityMeasure (P I)]` | source | Every finite law has mass one, including the unique empty-product law. |
| `hP : IsProjectiveMeasureFamily P` | source | Marginal consistency, combining K1 and K2 independently of enumeration. |
| `I` in the unfolded `hP` | source | Larger finite index set. |
| `J` in the unfolded `hP` | source | Smaller finite index set. |
| `hJI : J ⊆ I` in `hP` | source | Selects a coordinate marginal. |
| `P J = (P I).map (Finset.restrict₂ hJI)` | source | Equality of those marginal measures. |
| Existential `μ : Measure (∀ i, X i)` | source | A global law on the full product. |
| `IsProbabilityMeasure μ` | source | Normalized global law. |
| `IsProjectiveLimit μ P` | source | Prescribes every finite marginal. |
| `I : Finset ι` inside `IsProjectiveLimit` | source | Universal finite marginal index. |
| Product's inferred measurable structure | standing | Product sigma-algebra, generated by coordinate cylinders. |

## Binder table: Euclidean process target

Repeated binders are listed by their scope, rather than silently identifying
quantifiers from different hypotheses.

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| Universe `u` and choice `Ω : Type u` | typing | A path space over T fits in this universe. |
| `T : Type u` | source | Parameter set. |
| `n : ℕ` | source | Euclidean dimension. |
| `ν` | source | Family of finite-dimensional measures; irrelevant repeated-list values are unrestricted. |
| `k : ℕ` in the type of ν | source | Number of observations. |
| `Fin k → T` argument of ν | typing | Representation of a finite ordered list. |
| `hν` | source | Finite laws are probability measures. |
| `k` in `hν` | source | Every finite length. |
| `t : Fin k → T` in `hν` | source | Every time list. |
| `Injective t` in `hν` | ruled (plan.md section 7, disclosed restriction; recorded source correction in paper_registry/misprints/Oksendal2003.md row 1) | Distinct-times correction justified above. |
| `hK1` | source | Permutation consistency. |
| `k` in `hK1` | source | Every length. |
| `t` in `hK1` | source | Time list. |
| `Injective t` in `hK1` | ruled (plan.md section 7; same recorded correction) | Distinct times. |
| `σ : Equiv.Perm (Fin k)` | source | Every permutation, with inverse on the sets. |
| `F : Fin k → Set ℝⁿ` in `hK1` | source | Every Borel rectangle. |
| `i : Fin k` in `hK1`'s measurability condition | source | Every factor of the rectangle. |
| `∀ i, MeasurableSet (F i)` in `hK1` | standing | Borel factors. |
| `hK2` | source | Marginal consistency. |
| `k` in `hK2` | source | Number of retained observations. |
| `m` in `hK2` | source | Number of extra observations. |
| `t : Fin (k+m) → T` in `hK2` | source | Full list before marginalization. |
| `Injective t` in `hK2` | ruled (plan.md section 7; same recorded correction) | Old and added times all distinct. |
| `F` in `hK2` | source | Sets for the retained k coordinates. |
| `i : Fin k` in `hK2`'s measurability condition | source | Every retained coordinate. |
| `∀ i, MeasurableSet (F i)` in `hK2` | standing | Borel factors. |
| Existential `Ω` | source | Sample space may depend on ν. |
| Existential measurable structure on Ω | source | Sample sigma-algebra. |
| Existential `P : Measure Ω` | source | Process law. |
| Existential `X : T → Ω → ℝⁿ` | source | Process realizing all prescribed marginals simultaneously. |
| `IsProbabilityMeasure P` | source | Total mass one. |
| `t : T` in `∀ t, Measurable (X t)` | source | Every coordinate random variable. |
| `Measurable (X t)` | standing | Source's convention for random variables. |
| `k` in final law assertion | source | Every finite length. |
| `t` in final law assertion | source | Every finite time list. |
| `Injective t` in conclusion | ruled (plan.md section 7; same recorded correction) | No law is prescribed independently at repeated times. |
| `F` in conclusion | source | Every Borel rectangle. |
| `i : Fin k` in the final measurability condition | source | Every observation coordinate. |
| `∀ i, MeasurableSet (F i)` in conclusion | standing | All factors Borel. |
| Event variable `ω` | typing | Sample-space argument of the event. |
| `i : Fin k` in the event | source | All k coordinates must lie in their assigned sets. |

## Generalization, definitions, and proof sketch

The standard Borel extension serves an identified use: it supplies the general
measure-theoretic existence result used for the Euclidean process and countable
Brownian construction. It is allowed by plan.md section 14; here is an
independent sketch rather than accepting the broader setting on assertion.
For a countable index set, enumerate the coordinates. Standard Borel spaces
admit regular conditional distributions, so disintegrate each finite joint law
against its preceding marginal. Iterating these probability kernels (equivalently
sampling them from a sequence of independent uniform variables) constructs the
countable product law with those marginals. For an arbitrary index set, define
content on finite-coordinate cylinders using P_I; projectivity makes this well
defined and finitely additive. A decreasing sequence of cylinders uses only
countably many coordinates. Its contents therefore equal probabilities under
the countable construction and tend to zero when its intersection is empty.
Nonempty coordinate spaces permit extension from that countable product to the
full product; they follow from the singleton probability laws. Carathéodory
then extends the content to the product sigma-algebra, with mass one.
This proves the claimed arbitrary-index standard Borel statement.

For the list version, enumerate each finite subset of T and transport the ν
measure to that subset's coordinate product. K1 gives independence of the
chosen enumeration; K2, after a permutation, gives projectivity. Borel
rectangles determine finite probability measures. Apply the preceding result
and take Ω=(ℝⁿ)^T with X_t(ω)=ω(t). Thus the existential space, sigma-algebra,
P and X may depend on the entire ν family, T and n, as in the source; none must
be uniform across different input families.

Definition checks for `IsProjectiveMeasureFamily` and `IsProjectiveLimit`:
body PASS (restriction pushforwards, as seen in
`.lake/packages/mathlib/Mathlib/MeasureTheory/Constructions/Projective.lean:45`
and `:115`); carrier PASS (finite dependent products/full product with their
product sigma-algebras); representatives PASS (no quotient); characterization
PASS (every finite marginal, not selected cylinders only); arbitrary-choice
check PASS (no chosen extension built into either predicate). They are upstream
predicates, not project bundles hiding extra hypotheses.

The source assumes complete probability spaces, but also explicitly describes
the process as a law on the cylinder sigma-algebra on p. 11. The target uses
that uncompleted product convention. It does not assert completeness. Completion
of the constructed measure preserves every measurable coordinate and all its
finite laws, and recovers the source's complete-space convention. Conversely,
restriction to the product sigma-algebra is all the target asks. Thus no
finite-dimensional law or existence obstruction is lost by the measure-space
setting permitted in plan.md section 14.

Vacuity and boundaries: point masses on a fixed path give compatible families;
for the Euclidean form, the constant zero process is an example in every n.
For empty T the sample path space is a singleton. Empty finite products force
the unique unit-mass measure; allowing k=0 or m=0 only adds normalization or a
tautology, and excludes no usual source data since those data extend uniquely
at k=0. Empty coordinate carriers admit no probability singleton marginal, as
they should. Dimension zero is again the one-point model. All pushforwards
used for restrictions are genuinely measurable. No integral, division, fderiv,
or arbitrary zero fallback appears. The conclusion is not weakened to
countable T, a special family, or only single-time laws. All target-space
regularity is explicit; none of the compact-support, duality or L-one
compactness traps is used. Readability passes after explaining finite sets
versus finite lists.

## Mechanical check and scope

`mfg.py coherence` completed against the current export: 1798 notes, two
problems, both unrelated stale built book editions. It printed no warning for
this note and no zero-argument `Prop` warning. Inspection of the statement and
its local specification closure found no hidden fixed proposition assumed as a
hypothesis. This does not certify the rest of the repository.

The requested declarations are currently challenge targets with `sorry`; the
corresponding solution modules under `lean/AnalysisBase/Stochastic/` are absent
in this checkout. This is a fidelity verdict on the statements, not a claim that
they have checked proofs. The note's generated status correctly says stated /
queued. Its proof narrative is not used as evidence of a checked implementation.
No other auditor's comparison or seeded-test fixture was read.

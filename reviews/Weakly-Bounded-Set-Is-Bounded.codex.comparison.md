# Fidelity comparison: Weakly-Bounded-Set-Is-Bounded

Auditor: codex. Date: 2026-11-23.

## Source premises recorded before reading the note body or Lean

Source: `literature/books/foundations/Brezis2011.pdf`, Corollaries 2.4 and 2.5
and their proofs, printed pp. 33–34 (PDF pp. 48–49). The bibliography entry
`brezisFunctionalAnalysisSobolev2010` identifies this 2011 Springer volume.

For every real Banach space G and every subset B of G, if for every continuous
linear functional f in G′ the scalar set f(B) is bounded, then B is norm
bounded (Corollary 2.4). The scalar bound may depend on f and B; the resulting
norm bound depends on B, not on its point b. Remark 4 explicitly describes the
equivalence with weak boundedness; the forward implication follows directly
from the operator-norm inequality.

For every subset B′ of G′, if for every x in G the scalar evaluation set
{f(x) : f in B′} is bounded, then B′ is operator-norm bounded (Corollary 2.5).
The pointwise bound may depend on x and B′; the resulting norm bound is
uniform in f. Neither set must be nonempty, closed, convex, or sequentially
compact. In the first proof the uniform boundedness principle acts on G′;
in the second it acts on G itself. Both printed statements assume G Banach.
No identification of G′ with an integral-function space is made.

These premises were written before opening the mathematical body of the note,
its Lean implementation, or its challenge. Only citation metadata had been
inspected to locate the source.


## Binder and hypothesis inventory

Implementation: `lean/AnalysisBase/FunctionalAnalysis/OpenMappingCorollaries.lean:123`.
Challenge: `Challenges/AnalysisBase/FunctionalAnalysis/OpenMappingCorollaries.lean:32`.
The signatures agree. The challenge imports only Mathlib. There is no
project-defined structure or bundle hiding any extra premise.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| Universe parameter `u_1` | typing | Size of the carrier. |
| `{E : Type u_1}` | source | Arbitrary space G of the two source corollaries. |
| `[NormedAddCommGroup E]` | source | The normed additive structure of a Banach space. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention of the source. |
| `[CompleteSpace E]` | source | Both printed corollaries explicitly assume a Banach space; needed for the dual-set implication. |
| `(B : Set E)` | source | Arbitrary subset in Corollary 2.4. |
| `(B' : Set (StrongDual ℝ E))` | source | Arbitrary subset of the continuous dual in Corollary 2.5. |
| `∀ f : StrongDual ℝ E` in the first equivalence | source | All continuous real linear functionals, with no bound fixed uniformly in f. |
| `Bornology.IsBounded (f '' B)` | source | Pointwise boundedness assumption of Corollary 2.4. |
| `Bornology.IsBounded B` | source | Conclusion of Corollary 2.4; its converse is explicitly recognized in Remark 4. |
| `∀ x : E` in the second equivalence | source | All evaluation vectors, with their bounds allowed to depend on x. |
| `f : StrongDual ℝ E` in the evaluation lambda | source | Variable functional whose values at x form the image of B′. |
| `Bornology.IsBounded ((fun f => f x) '' B')` | source | Pointwise boundedness assumption of Corollary 2.5. |
| `Bornology.IsBounded B'` | source | Conclusion of Corollary 2.5; the elementary converse is explained below. |

No nonemptiness, closedness, convexity, common scalar bound, reflexivity, or
finite dimensionality is assumed. The binders B and B′ are independent;
conjoining the equivalences does not couple the two sets.

## Source against note; proof and dependence of bounds

The Statement correctly combines the two source corollaries. Fidelity says
plainly that the immediate forward directions were added. This is an
equivalent characterization of exactly the printed boundedness properties,
not an unsupported project theorem attributed to Brezis. Source conventions,
completeness, continuous dual, and universal quantifiers are all retained.
The source on printed p. 34 was visually checked in the local PDF.

Independent proof: if B is norm bounded by M, then |f(b)|≤‖f‖M for each b in
B. If all f(B) are bounded, view each b as the continuous evaluation
J(b):E′→ℝ. Banach–Steinhaus on the Banach space E′ gives a uniform bound on
‖J(b)‖ for b in B; Hahn–Banach gives ‖J(b)‖=‖b‖. The first equivalence
actually holds even if E is incomplete, but keeping the source's Banach
assumption for the combined theorem is legitimate.

If B′ is bounded by M′ in operator norm, evaluations at x are bounded by
M′‖x‖. Conversely, the assumption makes the family B′ pointwise bounded on
the Banach space E, so Banach–Steinhaus supplies a common operator-norm bound.
Completeness of E is correctly retained for this second argument.

Unfolding boundedness, the scalar bound for f(B) may depend on f and B, while
the resulting M depends on B and the fixed normed setting, and is uniform in
b. The scalar bound on B′ evaluated at x may depend on x and B′; its resulting
M′ is uniform in f. `Bornology.IsBounded` existentially hides these bounds
inside each assertion, in the correct order. No shared bound between B and
B′ is required, and no bound is chosen after the individual point it controls.

## Note against Lean and definitions

`StrongDual ℝ E` is the full continuous linear dual `E →L[ℝ] ℝ`, with its
operator norm. `f '' B` is exactly the set of scalar values f(b), b in B;
`(fun f => f x) '' B'` is exactly the evaluation set at x. Both
`Bornology.IsBounded` instances on E and E′ are those induced by their norm
metrics; the scalar instance is the usual one on ℝ. No weak bornology has
silently replaced norm boundedness. In a normed space this predicate is
equivalent to containment in a finite-radius closed ball about zero, which
the proof uses explicitly.

Definition body: correct norm-boundedness and continuous evaluation.
Carrier/type: correct vector space, full dual, and arbitrary subsets.
Representative independence: the sets and functionals are actual objects,
not selected representatives. Characterization: exact boundedness conditions,
not merely sufficient regularity. Arbitrary choice: no choice-dependent
function or zero fallback occurs in the statement. There are no custom bundle
fields. Upstream definitions were inspected in Mathlib's
`Topology/Bornology/Basic.lean` and `ContinuousLinearMap/Basic.lean`.

## Vacuity, junk values, readability, and traps

The hypotheses are satisfied by E=ℝ and arbitrary subsets. Empty sets are
bounded on both sides and are a legitimate edge case, not the only model;
singletons and norm balls give nonempty examples. Taking B=ℕ⊂ℝ makes both
sides of the first equivalence false, detected by the identity functional;
integer multiples of the identity functional similarly test the second.
The zero Banach space also behaves correctly. This is a full biconditional
for each arbitrary set and not a finite-set or sequential substitute.

No integral, derivative, division, dimension fallback, or unproved fixed Prop
occurs in the statement. Bounds are in the norm topology. Boundedness is not
mistaken for weak sequential compactness: no L¹ subsequence is asserted. The
dual is not represented as L¹ when E=L∞. All functionals are scalar-valued,
so no omitted vector-valued representation hypothesis is involved. No
compact-support claim appears. Every formal premise translates directly to
standard functional-analysis language.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` produced no statement-specific warning and
no zero-argument Prop warning. Its global failure was the stale built book
edition. Three warnings concerned unrelated GPSM tasks, and the informational
count of upstream declarations without notes was 331 globally. Those do not
alter the statement's hypotheses. No rebuild or audit-recording command was
run and no other system's comparison was read. This comparison is not a fresh
kernel replay.

Verdict: PASS — the note and both identical formal signatures express the two
source boundedness criteria with the correct quantifiers, completeness, and
dependence of bounds; the added converse implications are immediate and
explicitly disclosed.

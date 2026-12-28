# Fidelity comparison: L1-Not-Reflexive

Auditor: codex (OpenAI), 2026-11-24. Independent comparison; no other comparison or audit fixture was read.

## Source premises reconstructed before the note and Lean

Source inspected: `literature/books/foundations/Friedman1982.pdf`, printed pp. 176–181 (section 4.14, especially Corollary 4.14.7 on p. 181), pp. 95–97 (the quotient definition of Lp), and Problem 4.14.2 on p. 184. These are PDF pages 92–94, 51–52, and 96, inspected as rotated page images because the scan has no text layer. The bibliography entry is `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`.

Before reading the note body or either Lean statement: Corollary 4.14.7 says that L1(Ω) is not reflexive. Its argument uses the nonseparability of Linfinity(Ω), its identification with the dual of L1(Ω), and separability of L1(Ω). Problem 4.14.2 specifies Ω as an open subset of R^n. Functions are identified modulo equality almost everywhere for Lebesgue measure; the chapter permits real and complex scalars (p. 176 expressly says the real proof is similar). The intended quantifiers are: for each positive integer n and each nonempty open Ω in R^n, the scalar Banach space L1(Ω) is not reflexive. The printed short corollary does not repeat nonemptiness or n > 0; these nondegeneracy conventions are necessary, since the zero space and the one-point L1 space are reflexive. No boundedness or finite-volume assumption occurs, no particular function is fixed, and no conclusion constant or witness is quantified.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | standing | Dimension of the Euclidean space in Friedman's notation. |
| `hn : 0 < n` | standing | Makes the usual positive-dimensional Euclidean convention explicit; see source p. 16, with coordinates numbered 1 through n. |
| `Ω : Set (EuclideanSpace ℝ (Fin n))` | source | The arbitrary Euclidean domain Ω in Problem 4.14.2 and Corollary 4.14.7. |
| `hΩ_open : IsOpen Ω` | source | Problem 4.14.2 explicitly assumes Ω open. |
| `hΩ_ne : Ω.Nonempty` | standing | The nondegenerate-domain convention needed for the corollary: the empty-domain reading is false and is explicitly excluded and explained in the note. |
| Real scalars and the Lebesgue restriction `volume.restrict Ω` | standing | The real case is explicitly allowed on source p. 176; L1(Ω) uses Lebesgue measure and equality almost everywhere. |
| The bidual element universally quantified inside `Function.Surjective` | source | Surjectivity ranges over every continuous bidual element; the resulting reflexivity assertion is negated. |
| The existential L1 preimage inside `Function.Surjective` | source | Each bidual element would have to be evaluation at an L1 element; the resulting reflexivity assertion is negated. |

There is no project-defined structure or bundle in this statement, hence no hidden project fields. `EuclideanSpace`, `Lp`, `StrongDual`, and the canonical double-dual inclusion are upstream constructions, not assumptions asserting the conclusion.

## Source against note; note against Lean

The note supplies the intended nonempty positive-dimensional case of the short printed corollary, and expressly explains why the two degeneracies cannot be admitted. It does not impose boundedness of Ω, finite measure, boundary regularity, or finite dimension of the L1 space. The source allows the real case; the note clearly names it. The source's alternative proof via dual nonseparability is not part of the theorem's premises.

The full theorem in `lean/AnalysisBase/Lp/L1NotReflexive.lean:158` and the independent target in `Challenges/AnalysisBase/Lp/L1NotReflexive.lean:21` have the same five binders and the same negation of surjectivity. The challenge imports Mathlib alone and cannot reach its solution. The note's canonical κ is precisely `NormedSpace.inclusionInDoubleDual ℝ`, the evaluation map into the continuous bidual. This is the complete non-reflexivity assertion, not a substitute separability lemma.

## Definitions and mathematical checks

- **Body and carrier: PASS.** `Lp ℝ 1 (volume.restrict Ω)` is the real L1 Banach space over Ω. Using ambient functions modulo restricted a.e. equality is equivalent to functions defined on Ω.
- **Representatives: PASS.** The norm, continuous dual, and evaluation map are defined on the L1 quotient. Altering values on a null set or outside Ω does not alter the statement.
- **Characterization: PASS.** The negation of surjectivity of the canonical Banach bidual embedding is non-reflexivity itself. It does not use an arbitrary isomorphism as a surrogate for the canonical map.
- **Choice dependence: PASS.** No chosen representative, `Classical.choose`, arbitrary junk value, or free functional enters the conclusion. Classical choices used to construct concentrating balls in the proof are immaterial.
- **Vacuity and degeneracies:** n=1 and Ω=R satisfy every assumption. For contrast, Ω=∅ gives the zero reflexive space, and n=0 with Ω=the whole one-point space gives a one-dimensional reflexive space. These justify the explicit nondegeneracy conditions. The Lean module even contains private proofs of these two edge cases.
- **Independent proof sketch:** Choose a ball B(x0,r) inside Ω and normalized indicators of B(x0,r/(k+1)). They have L1 norm and integral one. Reflexivity would give a weakly convergent subsequence. Testing against the constant one gives a limit of integral one; testing against the complements of each shrinking ball gives zero integral outside every such ball. Since the singleton {x0} is Lebesgue-null, dominated convergence gives integral zero for the limit, a contradiction. Every ball has positive finite measure, so normalization is genuine. The test functions are bounded and define valid continuous L1 functionals even for infinite-volume Ω.
- **Junk values:** No derivative or integral appears in the statement. The proof uses only integrable L1 representatives and positive finite-volume balls; neither totalized integrals nor division by zero can establish it accidentally.
- **Constants and witnesses:** There is no uniform estimate or existential constant in the conclusion. A witness to failure of surjectivity may depend on n and Ω, exactly as the source permits; the theorem does not incorrectly demand a common bidual element for all domains.
- **Readability and known traps:** The statement is standard Banach-space mathematics in the intended concrete domain. It asserts neither `(L∞)* = L1` nor weak subsequential compactness from L1 boundedness. The latter is used only under the contradicted reflexivity assumption. No compact-support or vector-valued regularity trap is involved.

## Mechanical warnings and evidence boundary

`python3 tools/mfg.py coherence` was run read-only by the coordinating auditor. It produced no warning for this statement or any argument-free `Prop` in its closure. Its exit status 1 came from two stale generated book editions; unrelated warnings concerned three GPSM task statuses. The statement closure here has no project-defined predicate at all. This comparison inspected source, note, declaration, challenge, and proof; it did not rebuild or record an audit.

Verdict: PASS — The note and independent Lean target faithfully state the real, nonempty positive-dimensional L1 non-reflexivity result, with all necessary nondegeneracy conditions explicit and no excess hypothesis.

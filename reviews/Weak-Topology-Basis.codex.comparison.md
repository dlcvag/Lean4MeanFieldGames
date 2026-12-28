# Fidelity comparison: Weak-Topology-Basis

Audit system: codex. Date: 2026-11-23. Source reconstructed before reading the note body, Lean statement, or challenge. Only citation metadata was consulted first. Source: `literature/books/foundations/Brezis2011.pdf`, checked against bibliography key `brezisFunctionalAnalysisSobolev2010` (the bibliography correctly records publication year 2011 despite the key suffix). No other comparison was read.

## Source premises and quantifiers (recorded first)

Brezis §3.1, printed pp.55–56 (construction preceding and following Lemma 3.1), considers an arbitrary set X, topological spaces Y_i, and maps φ_i:X→Y_i for every i in an index set. The coarsest topology making all φ_i continuous consists of arbitrary unions of finite intersections of preimages φ_i⁻¹(U_i), with U_i open in Y_i. Therefore those finite intersections form a topological basis; the empty intersection is X. Lemma 3.1 itself states closure under finite intersections of the family of arbitrary unions, rather than directly naming a weak-space basis. Section 3.2, p.57 specializes to a real Banach space E, continuous dual E′, Y_i=ℝ and φ_f(x)=f(x). The basis consists of every finite intersection of inverse images of real open sets under continuous linear functionals. It contains arbitrary finite families, not merely one functional. Neither completeness nor separation is required for the initial-topology construction.

## Source against note; note against Lean

The stated basis is exactly the basis constructed in Brezis §3.1 and specialized to the weak topology in §3.2. The label “Lemma 3.1” is shorthand for the construction surrounding that lemma: the numbered lemma alone concerns closure of unions under finite intersection. The surrounding source explicitly gives the basis, so this is not a citation of an absent result. The production declaration `lean/AnalysisBase/FunctionalAnalysis/WeakTopologyBasics.lean:42` matches its challenge and the Statement. It quantifies an assignment of real open sets and an arbitrary finite set of tests; only sets at selected tests must be open. Assigning arbitrary values outside the finite set changes no basic set.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe level needed to represent the source space in Lean. |
| `E : Type u_1` | source | The arbitrary underlying vector space E of the source specialization. |
| `[SeminormedAddCommGroup E]` | ruled | Plan.md section 14 permits the structure the argument requires; the initial-topology proof below needs neither separation nor completeness. |
| `[NormedSpace ℝ E]` | standing | Real scalar structure and compatible seminorm; source uses real linear evaluations. |
| `S : Set (WeakSpace ℝ E)` | source | Arbitrary candidate basic set. |
| `U : StrongDual ℝ E → Set ℝ` | source | Assignment of scalar sets to the functionals; only finitely many are used. |
| `F : Finset (StrongDual ℝ E)` | source | Finite family of continuous linear functionals. |
| `f` in `∀ f ∈ F, IsOpen (U f)` | source | Every selected functional. |
| `f ∈ F` in the openness condition | source | Only selected scalar sets need be open. |
| `IsOpen (U f)` | source | The scalar preimage sets are open. |
| `S = ⋂ f ∈ F, (fun x => f x) ⁻¹' U f` | source | The defining finite-intersection formula. |
| `f` in the bounded intersection | source | Intersection runs through the finite test family. |
| Membership index `f ∈ F` in the bounded intersection | source | Restriction to the chosen finite tests. |
| `x : WeakSpace ℝ E` in each preimage map | source | Arbitrary point evaluated by the test functional. |

`IsTopologicalBasis` is upstream, not a project bundle. Its inspected fields assert local intersection refinement (`exists_subset_inter`), coverage (`sUnion_eq`), and equality with the generated topology (`eq_generateFrom`). Thus the conclusion is the full topological-basis assertion, not just an arbitrary family of open sets. There are no project-defined fields to classify.

## Independent proof and dependence

For any real seminormed E, map x to the product point `(f ↦ f(x))` in ℝ^{E′}. The weak topology is the topology induced by this map. Finite coordinate cylinders form a product-topology basis; their inverse images form a basis of the induced topology, with exactly the formula in the theorem. Repeated uses of one functional are merged by intersecting its finitely many scalar open sets. No injectivity of the evaluation map is needed. This proves the seminormed and incomplete generalization under plan.md section 14 and serves explicit weak-topology arguments in the book.

For each represented basic set S, the witnesses U and F may depend on S and E. A local basic neighborhood may depend on the point and its containing open set; nothing fixes a globally bounded cardinality or common choice. There are no numerical estimates with undeclared dependencies.
## Definitions and semantic checks

`StrongDual ℝ E` is the upstream abbreviation `E →L[ℝ] ℝ`, not the algebraic dual. `WeakBilin` retains its carrier and equips it with the topology induced by the evaluation map into a product of real lines. `WeakSpace ℝ E` uses the flipped dual pairing, and `WeakDual ℝ E` uses the dual pairing itself. The conversion maps are identity linear equivalences, not chosen representatives. These definitions were inspected in Mathlib's `ContinuousLinearMap/Basic.lean` and `Spaces/WeakDual.lean`, `Spaces/WeakBilin.lean`.

Definition-body check: correct evaluation pairing. Carrier/type check: the correct primal or continuous-dual carrier with only the topology changed. Representative-independence check: no quotient representatives occur. Characterization check: the initial topology is exactly the source topology. Arbitrary-choice check: there is no fallback value or `Classical.choose` in the objects determining this statement. There is no project-defined structure or bundle whose fields hide further assumptions.

Nonvacuity: F=∅ gives the whole carrier, so the family covers even the zero space. On E=ℝ, F consisting of the identity and U=(-1,1) yields the usual interval. For a nonseparated seminormed space all evaluations may identify points, but inverse images still give precisely its weak topology. No separation is silently assumed. No integral, derivative, division, infimum fallback, or arbitrary choice appears. Compact-support, L∞ duality, vector target, and L¹ sequential compactness traps do not arise. The statement is readable and supplies the claimed full basis.

## Mechanical warnings

The centrally run `python3 tools/mfg.py coherence` completed with exit 1 because the built book edition is out of date. Its only named warnings concerned unrelated open tasks `GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, and `GPSM16-Lemma-Parameters`; its global informational inventory lists 331 upstream declarations without notes. It printed no warning for this statement and no zero-argument `Prop` warning. The target files import Mathlib directly and introduce no project-defined statement bundle or fixed `Prop` assumption. No build, audit-record command, or git write was run.

Verdict: PASS
The surrounding source construction, note, Lean, and challenge agree. The proof above justifies the seminormed-space setting without weakening the basis conclusion.

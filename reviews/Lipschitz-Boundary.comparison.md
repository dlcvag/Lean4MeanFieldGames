# Lipschitz-Boundary — fidelity comparison

Audit by codex (OpenAI), 3 December 2026. Independent review; no other comparison or seeded-test fixture was read.

## Source premises (recorded before opening the note body or Lean)

The cited books were read in the shared checkout at `literature/books/foundations/`; this worktree has no literature directory. Bibliography keys and editions were checked against `bibliography/mfgv10_nn.bib`.

EvansGariepy2015.pdf, Definition 4.4, pp. 150–151: U⊂R^d is open; for every x∈∂U there exist r>0 and a globally Lipschitz γ:R^{d−1}→R such that, after rotating and relabeling axes, U∩Q(x,r)={y:γ(y′)<y_d}∩Q(x,r). The witnesses may depend on x; no uniform radius or Lipschitz constant is asserted. Boundedness is added in the following approximation theorem, not in Definition 4.4. Evans2010.pdf, Appendix C.1, printed p. 710 (PDF page 719, inspected visually): U is open and bounded, k≥1; ∂U is C^k if every x∈∂U has a radius r>0 and a C^k graph γ:R^{d−1}→R with the same strict epigraph identity on a ball, after reorientation. For C^1 take k=1. This is a condition on the occupied side of the boundary, not just an equality of boundary graphs. There is no global uniform derivative bound in Evans's definition.

## Binder and hypothesis inventory

Repeated n parameters have the same classification in all declarations. Constructor arguments and all six fields of the project-defined chart are explicitly included. Projection `self` arguments do not impose further properties. There is no challenge.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Ambient: n : ℕ | standing | Finite Euclidean dimension. |
| ChartSpace: n : ℕ | standing | Tangential dimension; the ambient dimension is n+1. |
| graphRegion: universe and E : Type | typing | A set comprehension needs only a type for its tangential coordinate; no abstract-space analytic claim is made. |
| graphRegion: φ : E → ℝ | source | The scalar graph function. |
| graphRegion: x : WithLp 2 (ℝ × E), bound in the comprehension | source | Arbitrary point (normal coordinate, tangential coordinate). |
| graphRegion membership φ(x.snd) < x.fst | source | The strict epigraph; the occupied side matters. |
| LipschitzChart and mk: n : ℕ | standing | The source's dimension d is n+1. |
| LipschitzChart.motion / mk motion | source | Affine isometric bijection expressing reorientation and translation. |
| LipschitzChart.graph / mk graph | source | Globally defined real graph on the tangential Euclidean space. |
| LipschitzChart.lip / mk lip : ℝ≥0 | source | A recorded finite nonnegative Lipschitz bound. |
| LipschitzChart.radius / mk radius : ℝ | source | Local neighborhood radius. |
| LipschitzChart.lipschitz / mk lipschitz | source | The graph obeys that Lipschitz bound at every pair of points. |
| LipschitzChart.radius_pos / mk radius_pos | source | Radius strictly positive. |
| Each of the six projections: implicit n | typing | Recovers the dimension of the supplied chart. |
| Each of the six projections: self : LipschitzChart n | typing | A chart argument; its fields are listed above. |
| Fits: implicit n | standing | Ambient dimension n+1. |
| Fits: c : LipschitzChart n | source | The chart whose local epigraph identity is being tested. |
| Fits: Ω : Set (Ambient (n+1)) | source | The region to be described locally. |
| Fits: x : Ambient (n+1) | source | Center of the local neighborhood. Fits alone does not assert x is a boundary point. |
| Fits: equality of the two sets in the ball | source | Source's local epigraph identity, transported by the rigid motion. |
| HasLipschitzBoundary / HasC1Boundary: implicit n | standing | Finite positive ambient dimension, including d=1 when n=0. |
| HasLipschitzBoundary / HasC1Boundary: Ω : Set (Ambient (n+1)) | ruled | plan.md section 14: local Euclidean definition on arbitrary sets, with equivalence and automatic openness checked below. No geometry theorem is generalized to arbitrary closed sets. |
| Each boundary predicate: ∀ x | source | Every boundary point, not a single chart. |
| Each boundary predicate: x ∈ frontier Ω | source | The points at which a chart is required. |
| Each boundary predicate: ∃ c : LipschitzChart n | source | Chart and all its constants may depend on x. |
| Each boundary predicate: c.Fits Ω x | source | Local one-sided graph representation. |
| HasC1Boundary: ContDiff ℝ 1 c.graph | source | C^1 regularity of the graph. |
| HasC1Boundary: global Lipschitz field in the same chart | ruled | plan.md section 14, equivalent local Euclidean representation; cutoff construction below verifies no strengthening of the boundary class. |
| HasC1Boundary: no boundedness binder | ruled | plan.md section 14: the local predicate is used on Euclidean open sets; locality argument below justifies extending the definition beyond Evans's standing boundedness convention. |

The affine isometry and Euclidean/WithLp types are upstream bundles, not project-defined hidden hypotheses. They encode a genuine bijective distance-preserving affine change of coordinates; neither a non-surjective embedding nor a degenerate linear map is accepted. `LipschitzChart.mk` is exactly the constructor with the six displayed arguments; `motion`, `graph`, `lip`, `radius`, `lipschitz`, and `radius_pos` simply return the corresponding fields.

## Source against note; note against Lean

I inspected `lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean` in full. `Ambient n` is EuclideanSpace ℝ (Fin n). `ChartSpace n` uses WithLp 2 on ℝ×ℝ^n, so the product has the Euclidean norm, not the ordinary product supremum norm. `graphRegion` uses a strict inequality with the first coordinate normal. `Fits` is precisely the image of Ω intersected with the ball, equal to the strict epigraph intersected with the image of that same ball. In particular it does not only describe the frontier or forget which side is occupied. The two predicates place the chart existential inside the universal boundary-point quantifier. There is no uniform radius or uniform Lipschitz constant assumption.

Both directions of the ball/cube equivalence hold: restrict a cube identity to an inscribed ball, and restrict a ball identity to an inscribed cube, in the same coordinates. Translation is absorbed by translating the graph and its height, and moving the normal coordinate first is a coordinate permutation. Allowing reflections preserves the set of graphs obtained by reorienting axes. No source boundary class is lost.

Proof of the C^1/global-Lipschitz equivalence: near a fixed tangential point choose a smooth compactly supported cutoff χ equal to 1 on a smaller neighborhood. Replace the source graph γ by χγ (or a translated-height version). This is globally C^1; its derivative is bounded on a compact support and is zero outside it, hence the function is globally Lipschitz. Shrink the ambient ball until its tangential projection lies in the χ=1 neighborhood. The original local set identity survives. Conversely a fitting globally C^1 Lipschitz graph is already a source C^1 chart. The extra Lipschitz field therefore does not discard a source C^1 domain, even one whose originally chosen graph has unbounded derivative.

Openness is actually forced by either boundary predicate. If x∈Ω is not interior, it is in frontier Ω. A fitting chart gives a neighborhood of x in which Ω is the inverse image of a continuous strict epigraph, hence is relatively open. Since x belongs to that epigraph and the chart radius is positive, x has an ambient neighborhood contained in Ω, a contradiction. Thus omitting an explicit IsOpen binder is not a relaxation permitting closed balls or arbitrary non-open domains. `Fits` by itself may be tested on an arbitrary set, as the note says.

Evans's boundedness is a standing assumption for the appendix, whereas this definition is local. Its extension to unbounded open sets asserts exactly the same local graph condition at every boundary point; the preceding equivalences do not use compactness or a finite chart cover. In particular a half-space is admitted. A theorem needing a finite chart cover must separately require boundedness, as the note does. This generalization serves the Euclidean domains in the project and is justified under plan.md section 14.

## Separate definition judgments

- Body: PASS for Ambient, ChartSpace, graphRegion, the chart constructor/projections, Fits, and both boundary predicates. The code implements the displayed mathematics.
- Carrier/type: PASS. Ambient and model dimensions agree, motion is an affine isometric equivalence, graph and radius have the appropriate scalar types, and radius positivity is part of the chart.
- Independence of representatives: PASS. These are actual points, sets and functions, not a.e. quotients. A change of chart or shrinking of the neighborhood changes the witness but not the existential boundary property.
- Characterization: PASS. The ball/cube and C^1 cutoff arguments establish equivalence to the source classes, including occupied side, not merely consistency with them.
- Arbitrary choice: PASS. Charts are explicitly supplied data and existential witnesses. No selected chart, fallback radius, or Classical.choose value defines the boundary predicate.

## Vacuity, junk values, readability, and traps

Flat half-spaces give a concrete nontrivial model: after the canonical Euclidean splitting, take graph 0, lip 0 and any positive radius. At n=0 the tangential space is a singleton and the condition reduces to the correct local half-interval condition in ℝ. Empty space and the whole space have empty frontier, so the universal boundary condition is correctly vacuous. A closed ball of positive radius cannot fit at a boundary point, because it contains that point but the local strict epigraph would make it interior. A slit domain with occupied points on both sides of the slit is likewise rejected.

Neither zero radius nor an infinite NNReal Lipschitz constant can mask a boundary defect. The definitions contain no integrals, no division, and no evaluation of a totalized derivative at a nonsmooth function. ContDiff is an actual regularity proposition. The compact-support, L∞ duality, vector-valued completeness and L1 weak-compactness traps are not invoked. The six data/proof fields have ordinary geometric meanings. These targets define a class of domains; they do not purport to prove extension or trace theorems. The chart witnesses may depend on n, Ω and x, exactly as in the source; no uniform quantitative theorem is smuggled into the bundle.

## Mechanical warning check and scope

The full coherence command was blocked at `~/WorkLocal/lean4mfg/memory.lock` by filesystem permissions. Streaming the existing production export for every requested declaration found no non-theorem local-closure item marked `prop: true`. Current source inspection also finds no nullary proposition assumed inside the chart or boundary predicates. In particular `lipschitz` and `radius_pos` are parameterized chart proof fields, not unproved fixed claims. The stored-export check is not a fresh build or successful full coherence run. No other comparison was read.

Verdict: PASS

The definitions characterize the cited local graph classes. The norm, strict occupied side, quantifier order, positive radius, and all structure fields agree with the note; the changes of chart presentation and local setting are justified above.

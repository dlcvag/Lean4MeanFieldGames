# Fidelity comparison: Mesh-Cube-Integral-Sum-Cells

Auditor: codex.

## Premises reconstructed before reading the note or Lean

The metadata source lists are empty. The relevant contextual source is an unpublished manuscript, “Meshes and finite element spaces”, lines 894–919. This is context for auxiliary geometry, not a claim that the paper prints this lemma. For arbitrary dimension d, a mesh is a finite periodic simplicial subdivision of the closed unit cube in real coordinate space. Every element is a closed full-dimensional simplex (d+1 affinely independent vertices); elements cover the cube and distinct interiors are disjoint. Matching means distinct boundaries intersect in the convex hull of a possibly empty subset of either element's vertices. Periodic boundary matching is a standing convention. For every element K, h_K is its Euclidean diameter; the global size is the maximum over elements. The paper subsequently assumes a nested, uniformly shape-regular sequence with size tending to zero; these sequence conditions are not needed for single-mesh geometry.

The geometric consequences to test are universally quantified over a mesh and its cells, and over both points in a cell for the distance estimate. Intersection results concern distinct cells. Almost-everywhere uniqueness concerns Lebesgue measure restricted to the cube, not all of real space. Finite additivity over cells requires their intersections to be null; for a real-valued integral the function must be integrable on the cube, whereas a nonnegative extended integral may be infinite. These are deductions to verify independently, rather than additional printed theorems.

## Source verification and scope

Checked the local book literature/books/foundations/ErnGuermond2021.pdf against bibliography/proposed.bib, key ernFiniteElementsApproximation2021 (Finite Elements I, 2021, DOI 10.1007/978-3-030-56341-7). Definition 7.1, p.75, starts with d ≥ 1 and d+1 vertices whose differences form a basis, and defines the closed simplex as their convex hull. Definitions 7.4 and 7.7 and Proposition 7.9, pp.75–77, give faces, barycentric coordinates and the affine parametrization. Definition 8.4, pp.91–92, assumes a finite mesh of a Lipschitz domain with nonempty mutually disjoint cell interiors and exact coverage. Page 92 defines h_K as the maximum Euclidean distance over K×K and h as the maximum of h_K. Definition 8.10, p.93, explicitly identifies distinct-cell intersections with boundary intersections. Definition 8.11 and the discussion after Proposition 8.12, p.94, describe matching intersections as common faces/edges/vertices. Chapter 11, pp.123–124, uses Euclidean diameters; the basic maximum definition is actually in Chapter 8.

The periodic cube is the explicit setting of the note and the contextual paper, not the full general-domain framework of the book. These notes do not establish the paper's approximation or convergence results. The source's shape regularity, nestedness and refinement limits play no role here. Zero dimension extends the book's d ≥ 1 convention; this is justified below, not silently attributed to Definition 7.1.

## Binder and bundled-hypothesis inventory

| Binder or hypothesis | Classification | Justification |
| --- | --- | --- |
| `d : ℕ` | ruled | plan.md §14, explicit Euclidean/periodic geometry; d=0 extension checked below. |
| `T : Mesh d` | source | A finite conforming periodic cube mesh in the contextual paper; the note explicitly names this setting. |
| `T.card : ℕ` | source | Finitely many cells (Ern–Guermond Definition 8.4); no empty mesh is permitted by coverage. |
| `T.vertex : Fin T.card → Fin (d+1) → (Fin d → ℝ)` | source | Enumeration of the d+1 vertices of every simplex, Definition 7.1. |
| `T.affineIndependent : ∀ i, AffineIndependent ℝ (T.vertex i)` | source | Full-dimensional nondegeneracy, equivalent to independence of the d vertex differences. |
| `T.cover : (⋃ i, simplexHull (T.vertex i)) = Icc 0 1` | source | Exact coverage of the closed cube; equality also forces every cell into the cube. |
| `T.interior_disjoint : ∀ i j, i ≠ j → Disjoint (interior …) (interior …)` | source | Pairwise disjoint interiors; the indices and inequality are universal, not extra assumptions on a chosen pair. |
| `T.conforming : ∀ i j k, (i ≠ j ∨ k ≠ 0) → ∃ S, frontier … ∩ frontier (shift k '' …) = convexHull ℝ (T.vertex i '' S)` | standing | Periodic face matching: all cell pairs and all integer translates, excluding the identical copy. S may depend on i,j,k and may be empty. Applying the condition in reverse gives a face of both cells. |
| `E : Type u` | ruled | plan.md §14 target-space generality; Banach-valued proof sketch below. The incomplete-target interpretation is rejected below. |
| `[NormedAddCommGroup E]` | typing | Additive and norm structure of a real normed vector space. |
| `[NormedSpace ℝ E]` | typing | Real scalar multiplication compatible with the norm. |
| `f : (Fin d → ℝ) → E` | ruled | plan.md §14, vector-valued finite-element assembly; valid Banach proof given below. |
| `hf : IntegrableOn f (Icc 0 1) volume` | standing | Intended integrability requirement, insufficient to rule out the incomplete-space fallback. |

## Independent proof and conclusion dependencies

For a Banach target, cube integrability implies cell integrability by restriction, and the same restricted-measure decomposition gives finite additivity of Bochner integrals. This proof requires a genuine Bochner integral. The stated generalization to arbitrary normed spaces fails to preserve that meaning in the pinned Lean implementation.

The conclusion contains no unspecified constant or chosen witness. All sets, bounds and integral values depend only on the displayed mesh, cells, points and function as applicable; no uniformity requirement is lost.

## Source against note, and note against Lean

The note and Lean have the same syntactic binders, but the mathematical meaning diverges for incomplete E. See the concrete counterexample below.

## Definitions, vacuity, readability and traps

Inspected lean/NumericsBase/Spec/FiniteElements/Mesh.lean and the actual declarations and proofs in lean/NumericsBase/FiniteElements/MeshGeometry.lean, rather than relying on generated note excerpts. There is no challenge, as specified in the request. Mesh has exactly the six fields enumerated above; it hides neither a fixed unproved proposition nor the audited theorem as a field. `simplexHull` is the ordinary convex hull of a finite vertex range; `cell` unfolds to this hull. Coordinates carry the same finite-dimensional topology and Lebesgue product volume as Euclidean space; their supremum norm is not substituted for Euclidean distance. `euclideanNorm p = sqrt (sum p_j²)` is explicitly used for metric quantities. `shift` is actual integer translation.

Body/carrier/representatives/characterization/choice checks on these supporting definitions: the bodies and carriers implement the stated concrete geometry; no quotient representative is involved; affine independence supplies full dimension; vertex relabelling changes no cell, diameter or size; none uses an arbitrary selected witness or a junk branch. The finite vertex-pair supremum equals the geometric diameter: convex combinations bound every point-pair distance by the maximum vertex-pair distance, while every vertex lies in the cell. Both index sets for diameter and global size are nonempty: d+1 ≥ 1 and coverage of a nonempty cube forces card ≥ 1. Thus their real suprema have no empty or unbounded-set fallback.

Independent non-vacuity examples: in d=1 the two cells [0,1/2] and [1/2,1] with their endpoints give a periodic conforming mesh, including all integer translates. They witness distinct-cell hypotheses and positive volumes. In d=0 take the single cell consisting of the unique empty coordinate tuple. It has interior itself, empty frontier, volume 1 and diameter/size 0. This proves the zero-dimensional extension in the table and prevents treating R⁰ as having zero Lebesgue volume. Standard ordered-coordinate triangulations supply higher-dimensional periodic examples. These are mathematical witnesses, not newly compiled Lean constructions.

All targets are useful local geometry or assembly facts, not substitutes for an advertised paper convergence theorem. No hidden constants occur. There are no derivatives, divisions, compact-support conditions, scalar duality claims, or L¹ weak compactness claims in these conclusions. The only target-space issue is addressed explicitly for the Bochner statement. No build or independent kernel replay was performed: this is a fidelity comparison, not new compilation evidence.

The repeated note claim that Mesh and cell still live outside Spec/Interface is stale: their definitions are now in Spec/FiniteElements/Mesh.lean. This does not itself falsify a mathematical statement, but its explanation for the absent challenge is no longer accurate.

## Source attribution defect

The cited chapter supplies the geometry from which this result follows, but does not print this particular theorem with these quantifiers. The independent proof above establishes the auxiliary deduction; it does not turn the chapter citation into an exact source correspondence. The note has no `project-lemma` tag and its Fidelity section does not say that the result has no printed source. Consequently it does not satisfy plan.md §7, “Restricted statements and project lemmas”. This is a documentary audit failure, not a counterexample to the geometric deduction. Concrete evidence is the note's `sources: []`, its tag list without `project-lemma`, and its Fidelity sentence attributing the result to Chapter 7, whereas Definition 7.1 states the simplex construction. No false mathematical counterexample to a valid auxiliary theorem is asserted.

## Substantive counterexample: incomplete target

Take d=1 and the periodic mesh with cells [0,1/2] and [1/2,1]. Let E=c₀₀(ℕ,ℝ), the real vector space of finite-support sequences with the ℓ¹ norm. E is not complete: the partial sums of sum_{n≥0} 2^{-(n+1)} e_n form a Cauchy sequence whose ℓ¹ limit has infinite support. Take f(x)=e₀ everywhere. This is a simple, strongly measurable, integrable function on the cube and every cell. Its ordinary Bochner integral exists in E and equals e₀ on the cube and (1/2)e₀ on each cell.

However, the pinned Mathlib MeasureTheory/Integral/Bochner/Basic.lean, lines 158–162, defines the integral to be zero if `CompleteSpace E` fails, BEFORE testing integrability. The theorem `integral_of_not_completeSpace` at line 215 explicitly proves this. Thus all three Lean integral expressions are 0 for this example, despite the true integral being nonzero. This refutes the note's explicit claim that hf ensures no Bochner integral defaults to 0. It is a counterexample to fidelity and to the stated no-junk justification, not to the Lean equality 0=0.

Moreover finite norm integral and strong measurability do not alone guarantee an E-valued integral for an incomplete target: let f=e_n on disjoint intervals of lengths 2^{-(n+1)} partitioning (0,1). It is strongly measurable, has integral norm 1, and satisfies Lean's IntegrableOn, while its completion-valued integral has infinitely many nonzero coordinates and is not in E. Add `[CompleteSpace E]` and state that E is Banach, or provide an explicitly meaningful alternative integral construction with an existence condition. Merely retaining hf does not fix this.

## Mechanical warnings

Ran `python3 tools/mfg.py coherence` without `--write`. It reported 986 notes and one global problem (the built book edition is out of date), and five unrelated open-task warnings. It printed no warning or problem naming this note or its statement, and no argument-free Prop warning for this statement. This is the mechanical result, not independent proof that every possible semantic defect is detectable. No records, notes or ledger were updated.

## Verdict

Verdict: FAIL — an incomplete target makes every Lean integral a junk zero even for an integrable constant with nonzero genuine integral; the auxiliary-source documentation also fails §7.

Redacted on 29 November 2026: references to an unpublished manuscript, which the repository may not name, were removed from this comparison. Nothing else changed, and the verdict is unchanged.

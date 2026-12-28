# Fidelity comparison: Mesh-Cell

Auditor: codex. Sources and premises recorded before opening the Lean declaration or challenge; no other comparison consulted.

## Source reconstruction (premises first)

No external citation is supplied in the note metadata (sources: []). Independent geometric baseline: a closed d-simplex with d+1 vertices v₀,…,v_d in Rᵈ is their convex hull, i.e. all sums ∑a_jv_j with a_j≥0 and ∑a_j=1. Nondegeneracy requires affine independence. In a mesh each indexed cell is such a simplex; periodic translations do not change this local definition. Brenner–Scott (2008), literature/books/foundations/BrennerScott2008.pdf, §3.3, Definitions 3.3.8 and 3.3.11 (pp.78–79), additionally describes disjoint cell interiors, covering, and conforming faces for triangulations. That is a contextual check, not an invented citation of this project's periodic mesh model. Quantify the dimension, a mesh, and a valid cell index; the result is a subset of Rᵈ.

Source follow-up, still before reading the mesh Lean: the note's Fidelity section cites Ern–Guermond despite its empty sources list. Checked literature/books/foundations/ErnGuermond2021.pdf, Definition 7.1 (p.75): d≥1, d+1 vertices with linearly independent differences from v₀, and the closed convex hull. Section 8.2, Definition 8.4 (pp.91–92), requires a finite collection of cells, disjoint interiors and covering of the domain closure; its mesh-size convention is h_K=max_{x,y∈K}‖x−y‖₂. Section 11.1 (p.123) again uses this Euclidean diameter. Periodicity is an additional project setting, and d=0 is a harmless degenerate extension only if the bundle remains inhabited and its local formulas are meaningful.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | ruled | plan.md section 14: concrete Euclidean dimension, with the d=0 extension checked below. |
| T : Mesh d | source | A periodic conforming simplicial mesh, as in the contextual paper's mesh definition. |
| T.card : ℕ | source | Finite number of cells. |
| T.vertex : Fin card → Fin (d+1) → Fin d → ℝ | source | d+1 vertices for each cell. |
| T.affineIndependent | source | Each cell is a nondegenerate simplex; Ern–Guermond Definition 7.1. |
| cell index i in T.affineIndependent | source | Every cell. |
| T.cover | source | Cells cover the closed unit cube in the periodic source convention. |
| cell index i in the covering union | typing | Finite indexing of the mesh cells. |
| T.interior_disjoint | source | Pairwise disjoint cell interiors. |
| i in T.interior_disjoint | source | First cell. |
| j in T.interior_disjoint | source | Second cell. |
| i ≠ j in T.interior_disjoint | source | Distinct cells only. |
| T.conforming | source | Face-to-face matching, including the periodic boundary. |
| i in T.conforming | source | First cell. |
| j in T.conforming | source | Second cell, possibly the same before translation. |
| k : Fin d → ℤ in T.conforming | source | Integer translates implementing the paper's periodic convention. |
| i ≠ j ∨ k ≠ 0 | source | Compare distinct cells in the periodic tiling. |
| ∃ S : Set (Fin (d+1)) | source | A possibly empty subset of the first cell's vertices. |
| frontier-intersection = convexHull (vertex i '' S) | source | The common-face condition in the mesh source. |
| i : Fin T.card in the target definition | source | A valid cell index. |
| v : Fin (d+1) → Fin d → ℝ in simplexHull | source | Vertex family of a closed simplex. |
| k in shift | source | Lattice translation vector. |
| x in shift | source | Euclidean point translated by k. |
| coordinate index in shift | typing | Conversion of each integer coordinate to a real coordinate. |



## Source → note → Lean: the mesh bundle

The Fidelity paragraphs cite Ern–Guermond even though both front-matter `sources` lists are empty. The source file is present at literature/books/foundations/ErnGuermond2021.pdf; the exact relevant locators are Definition 7.1, p.75, Definition 8.4, p.91 and the diameter convention on p.92, with the diameter used again in §11.1, pp.123–124. The bibliography entry is proposed rather than silently assigned a new key here.

The library's module also identifies a concrete periodic use: an unpublished manuscript, the “Meshes” paragraph at lines 896–903. I checked that text: closed d-simplices cover the unit cube with disjoint interiors, opposing faces match periodically, and intersections of distinct boundaries are convex hulls of vertex subsets. The `Mesh` bundle at `lean/NumericsBase/Spec/FiniteElements/Mesh.lean:56` contains precisely card, vertex, affineIndependent, cover, interior_disjoint and conforming. Every field and its quantifiers is included in the table. There is no concealed ellipticity assumption, mesh-independent estimate, prescribed diameter, or argument-free theorem premise. The source's later assumptions on an entire sequence (uniform shape regularity, nesting and refinement) are not required for defining a cell or its diameter, so they should not be imported into this bundle.

The periodic field compares every cell to every integer translate. At k=0 it gives the usual interior conformity; at nonzero k it supplies matching across the periodically identified cube faces. Empty intersection is permitted by S=∅. The scalar operations use coordinate space `Fin d → ℝ`; convex hull, compactness and affine independence have the standard Euclidean meanings because finite-dimensional coordinate and Euclidean topologies agree. No metric estimate is allowed to silently use the coordinate supremum norm instead of the Euclidean norm.

The bundle is not empty: in d=1 take one interval with vertices 0,1. Its integer translates meet at endpoint faces or not at all, so the periodic conformity condition holds. In d=0 take card=1 and its unique vertex in the singleton coordinate space. Its hull and cube are the singleton, affine independence holds for a singleton, and the distinct-cell/nonzero-translate antecedent is false. Thus the section-14 zero-dimensional extension does not empty the carrier. In any dimension, cover forces card>0 since the cube contains zero. Each valid cell itself is nonempty since Fin(d+1) has an index. These are mathematical witnesses, not new Lean builds.

## Separate definition verdicts

The actual target at `lean/NumericsBase/Spec/FiniteElements/Mesh.lean:75` is `simplexHull (T.vertex i)`. Unfolding `simplexHull` at line 44 gives `convexHull ℝ (Set.range v)`, so the note's displayed equation is exact. There is no challenge attached.

- **Body: PASS.** Convex hull of all d+1 cell vertices, exactly as in Ern–Guermond Definition 7.1. It is the closed simplex because a finite convex hull in finite dimensions is compact and therefore closed; there is no missing closure or use of the open simplex.
- **Carrier/type: PASS.** A set in the Euclidean coordinate carrier, not just the finite vertex set. Affine independence ensures full dimension when d>0, rather than silently admitting collapsed elements.
- **Independence of representatives: PASS.** A permutation of the vertex indices does not alter their range or convex hull. Relabeling cell indices merely relabels the cells. The definition has no dependency on barycentric choices, orientation or an embedding of a quotient torus.
- **Characterization: PASS.** Membership is exactly a convex combination with nonnegative coefficients summing to 1. It neither returns an arbitrary set containing the vertices nor identifies different cells merely because some vertices coincide.
- **Arbitrary choice/defaults: PASS.** No `Classical.choose`, inverse, integral, derivative or conditional fallback occurs. Convex hull is uniquely determined by its vertex set.

For the one-dimensional witness the returned set is [0,1], including its endpoints. In zero dimension it is the singleton, not empty. The source's cell is a lifted Euclidean simplex of the periodic mesh, which is the same object the note describes; it is not a quotient subset whose wraparound diameter could be shorter. This is a definition, so no output constant or witness-dependence issue arises. The support, duality and weak-compactness traps are inapplicable.

Verdict: PASS — the cell definition and every mesh field used by its carrier agree with the stated closed periodic simplex interpretation.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.

Redacted on 29 November 2026: references to an unpublished manuscript, which the repository may not name, were removed from this comparison. Nothing else changed, and the verdict is unchanged.

# Fidelity comparison: Mesh-Cell-Diameter

Auditor: codex. Sources and premises recorded before opening the Lean declaration or challenge; no other comparison consulted.

## Source reconstruction (premises first)

No external citation is supplied in the note metadata (sources: []). Independent geometric baseline: the Euclidean diameter of a nonempty compact cell K is sup{|x−y|:x,y∈K}. For the convex hull of finitely many vertices this equals max_{i,j}|v_i−v_j|: for convex combinations x=∑a_iv_i and y=∑b_jv_j, x−y=∑a_ib_j(v_i−v_j), so the triangle inequality gives the upper bound and vertex pairs give the reverse bound. Quantify dimension, mesh, cell index, and all pairs of vertices. Brenner–Scott (2008), literature/books/foundations/BrennerScott2008.pdf, uses cell diameter in its finite-element estimates; it is contextual support, not a citation supplied by this note. The metric must be Euclidean, rather than the coordinate sup norm.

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
| ab : Fin(d+1) × Fin(d+1) | source | Every pair of vertex indices; finite nonempty supremum. |
| p : Fin d → ℝ in euclideanNorm | source | Coordinate difference vector. |
| coordinate index in dotProduct p p | typing | Finite sum of squared coordinates. |


## Source → note → Lean: the mesh bundle

The Fidelity paragraphs cite Ern–Guermond even though both front-matter `sources` lists are empty. The source file is present at literature/books/foundations/ErnGuermond2021.pdf; the exact relevant locators are Definition 7.1, p.75, Definition 8.4, p.91 and the diameter convention on p.92, with the diameter used again in §11.1, pp.123–124. The bibliography entry is proposed rather than silently assigned a new key here.

The library's module also identifies a concrete periodic use: an unpublished manuscript, the “Meshes” paragraph at lines 896–903. I checked that text: closed d-simplices cover the unit cube with disjoint interiors, opposing faces match periodically, and intersections of distinct boundaries are convex hulls of vertex subsets. The `Mesh` bundle at `lean/NumericsBase/Spec/FiniteElements/Mesh.lean:56` contains precisely card, vertex, affineIndependent, cover, interior_disjoint and conforming. Every field and its quantifiers is included in the table. There is no concealed ellipticity assumption, mesh-independent estimate, prescribed diameter, or argument-free theorem premise. The source's later assumptions on an entire sequence (uniform shape regularity, nesting and refinement) are not required for defining a cell or its diameter, so they should not be imported into this bundle.

The periodic field compares every cell to every integer translate. At k=0 it gives the usual interior conformity; at nonzero k it supplies matching across the periodically identified cube faces. Empty intersection is permitted by S=∅. The scalar operations use coordinate space `Fin d → ℝ`; convex hull, compactness and affine independence have the standard Euclidean meanings because finite-dimensional coordinate and Euclidean topologies agree. No metric estimate is allowed to silently use the coordinate supremum norm instead of the Euclidean norm.

The bundle is not empty: in d=1 take one interval with vertices 0,1. Its integer translates meet at endpoint faces or not at all, so the periodic conformity condition holds. In d=0 take card=1 and its unique vertex in the singleton coordinate space. Its hull and cube are the singleton, affine independence holds for a singleton, and the distinct-cell/nonzero-translate antecedent is false. Thus the section-14 zero-dimensional extension does not empty the carrier. In any dimension, cover forces card>0 since the cube contains zero. Each valid cell itself is nonempty since Fin(d+1) has an index. These are mathematical witnesses, not new Lean builds.

## Separate definition verdicts

The actual target at `lean/NumericsBase/Spec/FiniteElements/Mesh.lean:80` is the real indexed supremum over `Fin(d+1) × Fin(d+1)` of `euclideanNorm (T.vertex i ab.1 − T.vertex i ab.2)`. The helper at line 40 is `Real.sqrt (dotProduct p p)`. The note's formula is exact; no challenge is attached.

- **Body: PASS.** It takes the largest Euclidean distance of two vertices. `dotProduct p p=∑_j p_j²≥0`, so the square root is the genuine Euclidean norm rather than `Real.sqrt`'s fallback for negative arguments. It does not use the inherited supremum norm on coordinate functions.
- **Carrier/type: PASS.** A finite real length. The pair index set is finite and nonempty for every d≥0, so its nonempty finite range is bounded above and the conditionally complete real supremum is attained. No empty/unbounded supremum junk value is involved.
- **Independence of representatives: PASS.** Vertex permutations preserve the set of pairwise distances. More strongly, the independent convex-combination argument below proves the value depends only on the geometric cell, not a chosen vertex enumeration.
- **Characterization: PASS.** For x=∑a_jv_j and y=∑b_kv_k in the cell, x−y=∑_{j,k}a_jb_k(v_j−v_k), where all a_jb_k≥0 and their sum is 1. The triangle inequality bounds every distance by the maximal vertex-pair distance. Conversely each vertex belongs to the cell, so its pairwise distances are bounded by the geometric diameter. Hence the displayed supremum equals exactly max_{x,y∈K}‖x−y‖₂ from Ern–Guermond, not merely an upper bound. The existing `Mesh.euclideanNorm_sub_le_diam` in MeshGeometry.lean:537 establishes the first direction; the vertex-pair inclusion gives the other.
- **Arbitrary choice/defaults: PASS.** No arbitrary pair is selected, and the unique maximum determines the real value. There are no totalized parameter divisions, integrals or derivatives.

For a unit interval the diameter is 1. In d=0 it is 0. For the standard triangle with vertices (0,0),(1,0),(0,1) the formula gives √2, not the sup-norm diameter 1; this checks the metric distinction. For d>0 affine independence implies at least two distinct vertices, hence the diameter is positive. These are Euclidean diameters of lifted cells, not shortest distances on the torus. No constant or theorem witness is returned. The usual support/duality/compactness traps do not arise.

Verdict: PASS — the finite supremum is a genuine Euclidean maximum and equals the entire cell's geometric diameter.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.

Redacted on 29 November 2026: references to an unpublished manuscript, which the repository may not name, were removed from this comparison. Nothing else changed, and the verdict is unchanged.

# Fidelity comparison: Simplex-Extreme-Points

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: ErnGuermond2021.pdf, Chapter 7, Definition 7.1, pp.75–77; Chapter 8 is the note’s contextual citation.

The source defines a simplex as the convex hull of d+1 points of R^d, d≥1, whose differences from one vertex are linearly independent. Its vertices are those points; unique nonnegative barycentric coordinates sum to one on the simplex. The requested extreme-point identity is a consequence, rather than a theorem located in the cited Chapter 8. Independently: a vertex cannot be a proper convex combination by uniqueness of its barycentric coordinates; any nonvertex has two positive coordinates and lies in a nontrivial segment. The singleton d=0 case also holds.

Verdict: FAIL

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | ruled | plan.md section 14 concrete Euclidean geometry; the d=0 singleton extension is justified below. |
| v : Fin(d+1) → Fin d → ℝ | source | Coordinate representation of d+1 vertices. |
| hv : AffineIndependent ℝ v | source | Equivalent to independence of v₁−v₀,…,v_d−v₀ in the source. |
| simplexHull implicit d and argument v | typing | Same parameters of the transparent convex-hull abbreviation. |

## Comparison and adversarial checks

Procedural disclosure: the initial source-location read displayed this note, including its generated signature, before the source-premise draft was written. The source reconstruction and proof sketch above were independently reasoned, but this does not meet the requested strict note-reading order. No implementation or challenge was opened before that draft, and no other comparison was read.

Source → note: the inspected Ern–Guermond text defines simplex vertices and barycentric coordinates in Chapter 7, pp.75–77. Searching its extracted text did not locate an extreme-point theorem in Chapter 8 (the contextual mesh chapter cited by this note). This is a standard CONSEQUENCE, not an identified printed theorem. The note calls it a “Classical convex geometry lemma used for simplicial conformity”, but does not plainly say that it has no printed source and does not carry the `project-lemma` tag required by plan.md §7. It therefore does not satisfy the project-lemma approval conditions. Its statement that simplexHull remains outside Spec is also stale: the definition is now in `NumericsBase.Spec.FiniteElements.Mesh:44`.

Note → Lean: `FiniteElements/MeshGeometry.lean:373` has exactly the advertised identity, for every affinely independent v. There is no challenge. Definitions: body PASS, simplexHull is literally convexHull ℝ (range v); carrier PASS, standard coordinate ℝᵈ with an equivalent norm; representative independence PASS, literal finite vertices rather than a quotient; characterization PASS, finite convex combinations give the closed simplex; choice independence PASS, no Classical.choose or fallback defines the hull. No Mesh bundle or unrelated conformity assumption occurs in this theorem.

Own proof: finite-hull extreme points lie among its generators. In the converse direction a vertex has barycentric coordinates (0,…,1,…,0). If it is a strict convex combination of two points of the hull, nonnegative coordinates force all the other coordinates of both endpoints to vanish; both endpoints equal that vertex. In dimension zero there is one vertex and its singleton hull, whose only point is extreme. This also gives a standard-simplex satisfiability witness in every dimension. No constants or witnesses depend on unspecified data, no junk values appear, and the result is a useful full geometric identity, not a weak proxy.

Failure is provenance/approval documentation, NOT mathematical falsity. Consequently there is no mathematical counterexample to supply: the preceding proof establishes the displayed statement. A concrete counterexample to deleting hv is d=2 with collinear vertices (0,0),(1,0),(2,0): the middle vertex is not extreme. This confirms the role of hv, but is not a counterexample under the actual premises. Approval requires the note to explicitly identify this as an unprinted project consequence and carry the mandated tag; no note edit was made.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.


# Claude audit of Simplex-Hull

## Premises (source first)
No printed source: the note has `sources: []` and is compared against standard mathematics. Standard definition: given d + 1 points v_0, …, v_d of ℝ^d, their convex hull conv{v_0, …, v_d} is the set of convex combinations Σ λ_k v_k with λ_k ≥ 0, Σ λ_k = 1. It is a closed d-simplex exactly when v_1 − v_0, …, v_d − v_0 are linearly independent (Ern and Guermond, Definition 7.1, as the Fidelity cites; that book is in `bibliography/proposed.bib` and is not the note's source). Quantifiers: d ∈ ℕ, v any family of d + 1 points.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ (implicit) | standing | dimension of the ambient space ℝ^d |
| v : Fin (d + 1) → Fin d → ℝ | standing | the d + 1 vertices, as points of coordinate space ℝ^d |

## Note against Lean
Lean (`lean/NumericsBase/Spec/FiniteElements/Mesh.lean:43`): `abbrev simplexHull {d : ℕ} (v : Fin (d + 1) → Fin d → ℝ) : Set (Fin d → ℝ) := convexHull ℝ (Set.range v)`. The note's statement, conv{v_0, …, v_d} ⊆ ℝ^d, is the same: Mathlib's `convexHull ℝ s` is the smallest convex set containing s, which for a finite set is the set of its convex combinations. No challenge.

## Definition verdicts
- **Body:** the convex hull of the range of v. Correct.
- **Carrier/type:** a subset of `Fin d → ℝ`. Convex hulls are affine notions, so the choice of the supremum norm on `Fin d → ℝ` is irrelevant here. Correct.
- **Well defined independently of representatives:** depends on v only through its range, so it is independent of the ordering of the vertices, as a simplex should be. Fine.
- **Characterizes the source's meaning:** it is exactly "the convex hull of d + 1 points". It is the closed d-simplex only for affinely independent v; the note says this plainly, with the degenerate example d = 1, v_0 = v_1 = 0 giving {0}, and states that independence is a hypothesis of the theorems that need it or is carried by the mesh structure. The note claims no more than it defines.
- **Arbitrary choices:** none (no junk value, no `Classical.choose`).

## Junk values and vacuity
No partial operations. Nonempty since d + 1 ≥ 1 vertices. A definition has no hypotheses.

## Mechanical warnings
`mfg.py coherence` prints no warning for this note.

## Remark (not affecting the verdict)
The Lean docstring, "The closed d-simplex in Fin d → ℝ spanned by d + 1 vertices", overstates slightly, since without affine independence the hull is degenerate; the note is accurate. Adding "when the vertices are affinely independent" to the docstring would align them.

Verdict: PASS

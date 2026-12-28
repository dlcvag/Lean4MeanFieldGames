# Fidelity comparison — Simplex-Hull

## Source premises (written before opening Lean or challenge)

No external source is cited in the metadata. The mathematical definition to check independently is: for every natural dimension d and d+1 vertices in R^d, take their convex hull, equivalently all sums Σᵢ aᵢvᵢ with aᵢ≥0 and Σᵢaᵢ=1. Affine independence is required only to call this a nondegenerate d-simplex, not to define the hull. Repeated vertices and dimension zero should remain meaningful. No quotient representatives or arbitrary choice are involved.

Verdict: PASS

Source clarification: after reading the note, its Fidelity revealed the contextual citation Ern–Guermond (2021), §7.1 Definition 7.1, p.75, although front-matter sources is empty. I checked the local `literature/books/foundations/ErnGuermond2021.pdf`: it requires d≥1 and linear independence of zᵢ-z₀, then defines the simplex as the convex hull. This confirms the independently reconstructed distinction between a general hull and a nondegenerate simplex. It is contextual, not a claim that every input is a source simplex.

Body verdict: PASS. `lean/NumericsBase/Spec/FiniteElements/Mesh.lean:46` is exactly the abbreviation convexHull ℝ (Set.range v). Carrier/type verdict: PASS. A set in Fin d→ℝ is the required coordinate-space subset; the sup metric is irrelevant to convex combinations and in finite dimension gives the same closed sets. Representative-independence verdict: PASS. There is no quotient, and enumerating the same vertex set differently gives the same range and hull. Characterization verdict: PASS for the named hull, not an unconditional nondegenerate d-simplex. Arbitrary-choice verdict: PASS. convexHull is canonical, with no chosen barycentric coordinates or fallback.

Independent characterization: the hull is precisely the set of sums Σᵢ aᵢvᵢ with nonnegative aᵢ summing to one. These sums form a convex set containing all vertices and are contained in every convex set containing them. The coefficient simplex is compact and the sum map continuous, hence the hull is compact and closed. Independence gives dimension d; without it the dimension can be smaller. For d=1 and v₀=v₁=0 it is {0}, exactly the degenerate example the note discloses. In d=0 it is the singleton zero-dimensional space. Thus it is nonempty in all admitted cases.

Source against note and note against Lean: the title says hull, the Statement only claims convex hull, and Fidelity explicitly reserves the nondegenerate simplex interpretation for independent vertices. This is a transparent definitional extension, not a weakened theorem. The Lean docstring's phrase 'closed d-simplex' should be qualified with the same independence caveat, but the definition and reviewed note already give the correct hull meaning. The larger Mesh structure is not an input or a dependency of simplexHull; none of its fields are assumed. No integral, derivative, inverse, witness or uniform constant occurs.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, including d=0 | ruled (plan.md section 14, concrete geometry and reusable norm estimates) |
| v : Fin (d+1) → Fin d → ℝ, arbitrary vertices | ruled (plan.md section 14, concrete geometry and reusable norm estimates) |
| vertex index in Fin (d+1) | typing |
| coordinate index in Fin d | typing |

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with two failures: the built book edition and built status edition are out of date. Its five task-status warnings concern FGU/GPSM notes, not this statement; it also reports 422 unnoted upstream declarations globally. It printed no warning about a nullary Prop or this declaration. Those global failures were not repaired because only this comparison may be changed. No build, audit recording, or comparison from another system was used. Inspection of the definitions used here found no hidden nullary proposition assumed as a theorem.

The compact-support, L∞-dual, and L¹ weak-subsequence traps do not enter this argument. Vector-valued operations, if any, use the explicitly identified finite-dimensional Euclidean or normed target, not an unstated completeness/reflexivity assertion.

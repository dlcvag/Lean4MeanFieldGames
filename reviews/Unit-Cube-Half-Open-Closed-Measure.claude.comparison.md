# Claude audit of Unit-Cube-Half-Open-Closed-Measure

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`, and its Fidelity says so. Compared against standard mathematics: for every d ∈ ℕ, Lebesgue measure λ_d on ℝ^d restricted to [0, 1)^d equals λ_d restricted to [0, 1]^d, because the two sets differ by a subset of the union of the d hyperplanes {x_i = 1}, each λ_d-null, so λ_d(A ∩ [0, 1)^d) = λ_d(A ∩ [0, 1]^d) for every measurable A. For d = 0 both sets are the single point of ℝ^0 and both restrictions are the same measure.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | standing | the dimension; every d ∈ ℕ |

## Note against Lean (and challenge)
Lean: `theorem volume_restrict_unitCube_Ico_eq_Icc (d : ℕ) : volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1) = volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)`. The challenge `Challenges/NumericsBase/FiniteElements/MeshGeometry.lean:88` states it verbatim.
- `volume` on `Fin d → ℝ` is Mathlib's product Lebesgue measure, λ_d.
- The left set is the product ∏_i [0, 1) = [0, 1)^d.
- `Set.Icc (0 : Fin d → ℝ) 1` is the interval for the pointwise order on `Fin d → ℝ`, which is ∏_i [0, 1] = [0, 1]^d (Mathlib's `Set.pi_univ_Icc`). So the right side is λ_d restricted to the closed cube.
- Equality is of measures, the strongest form; all of the note's consequences (integrals, integrability, L^p, a.e.) follow.

## Constants and witnesses
None: an equality of two measures depending only on d.

## Junk values and vacuity
No hypotheses, no partial operations, no integrals or derivatives. Not vacuous: it holds and is meaningful for every d, and for d = 0 is a trivial but true equality.

## Mechanical warnings
`mfg.py coherence` prints no warning for this note.

Verdict: PASS

# Claude audit of Simplex-Extreme-Points

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`, and its Fidelity says no source prints the statement (Ern and Guermond (2021), Ch. 7, Def. 7.1, define simplices only). Compared against standard convex geometry: for d + 1 affinely independent points v_0, ..., v_d in R^d, the closed simplex conv{v_0, ..., v_d} has exactly the v_k as its extreme points.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | typing | the dimension |
| v : Fin (d + 1) → Fin d → ℝ | standing | the d + 1 vertices of a d-simplex in R^d |
| hv : AffineIndependent ℝ v | standing | nondegeneracy, part of the definition of a simplex (Ern–Guermond Def. 7.1) |

## Proof sketch (project lemma, no printed source)
⊆: an extreme point of conv(S) lies in S (for any set S, `extremePoints (convexHull S) ⊆ S`), and S = range v. ⊇: let v_k = Σ_j λ_j x_j with x_j in conv(range v) and the combination proper; writing each x_j in barycentric coordinates, v_k = Σ_l μ_l v_l with μ ≥ 0, Σ μ = 1. Affine independence makes barycentric coordinates unique, so μ = e_k, which forces every x_j to have barycentric coordinates e_k, i.e. x_j = v_k. Hence v_k is extreme. True for every d ≥ 0 (d = 0: one point, itself extreme).

## Note against Lean (and challenge)
Lean: `(simplexHull v).extremePoints ℝ = Set.range v`, with `simplexHull v = convexHull ℝ (Set.range v)` (an abbrev in `NumericsBase.Spec.FiniteElements.Mesh`). This is the note's Statement. The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states the same signature verbatim. The norm on `Fin d → ℝ` (sup norm) plays no role: extreme points are affine notions.

## Junk values and vacuity
No derivatives, integrals or divisions. Hypothesis satisfiable for every d (v = 0 and the standard basis vectors e_1, ..., e_d). Not a weak target: it is the full equality.

## Remark (not affecting the verdict)
The Fidelity section still says "It has no challenge", which is now out of date: the note has a challenge. The fingerprint does not cover the Fidelity section; this should be corrected in a later edit.

Verdict: PASS

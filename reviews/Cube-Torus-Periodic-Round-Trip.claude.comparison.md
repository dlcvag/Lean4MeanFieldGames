# Audit of Cube-Torus-Periodic-Round-Trip (claude)

Fingerprint audited: `79eae8f4ea295899a177d4860cf9062b66ed6988fd3db0698b8abdfe9eef7c93`

## Premises from the source
The cited source is Brezis, Functional Analysis, Sobolev Spaces and PDE (2011), read in `literature/`. Brezis prints no statement about a torus transfer: periodicity appears only as background (Exercise 4.18 on T-periodic functions in L^p_loc(R), and Example 7 of Section 8.4 on periodic boundary conditions on (0,1)). The note says plainly that it is a project lemma with no printed source and that Brezis is background only, so the premises are those of the intended mathematics, written before reading the Lean:

- Standing setting (Brezis, Chapter 4 conventions): L^p and almost-everywhere notions are taken with respect to Lebesgue measure on a measurable subset of R^d; functions are compared up to null sets; 0 < p <= infinity for norms.
- Intended objects: d in N (d = 0 allowed: the torus and the cube are a point); the unit torus T^d = (R/Z)^d with its normalized Haar (probability) measure; the unit cube [0,1)^d with Lebesgue measure; the transfer reads f : R^d -> E on T^d through the representative of each torus point in the half-open cell (0,1]^d, which differs from [0,1)^d only in the null set of cell faces.
- Key fact used by every measure-theoretic statement: the cell section s : T^d -> R^d is a measurable embedding (Mathlib's measurable equivalence of T^d with the cell (0,1]^d, followed by inclusion of a measurable set) and pushes normalized Haar measure to Lebesgue measure on (0,1]^d, which equals Lebesgue measure on [0,1)^d because the two cells differ by a subset of finitely many hyperplanes. For a measurable embedding with s_* mu = nu, mu(s^{-1}N) = nu(N) for every set N, measurable or not.

Intended statement: if f : R^d -> E is Z^d-periodic (f(x + k) = f(x) for all k in Z^d, x in R^d), then transfer(f)(q(x)) = f(x) for every x in R^d, where q : R^d -> T^d is the quotient map. Periodicity is necessary: without it the value at q(x) is f at the cell representative of x, not f(x).

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | any d |
| E : Type* | typing | no structure |
| f : (Fin d -> R) -> E | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | arbitrary function |
| hf : ∀ k : Fin d -> Z, ∀ x, f (x + k) = f x | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | integer periodicity, necessary for the conclusion |
| x : Fin d -> R | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | every point, no a.e. qualifier |

No project structure in the hypotheses. `torusQuotient d y = fun i => (y i : UnitAddCircle)` on Euclidean space, applied to `WithLp.toLp 2 x`.

## Source against note
No printed source; honest project lemma with the tag.

## Note against Lean
`lean/AnalysisBase/Domains/CubeTorus.lean:125`: hypothesis `hf : ∀ (k : Fin d → ℤ) x, f (x + fun i => (k i : ℝ)) = f x`, conclusion `cubeToTorus f (torusQuotient d (WithLp.toLp 2 x)) = f x`. Matches the note: periodicity under all integer translates, pointwise conclusion at every x (including cell faces, as the note claims).

## Proof sketch (project lemma)
Let y = ofLp(torusSection d (q x)), the point of (0,1]^d with q(y) = q(x) (the section is a right inverse of the quotient, by Mathlib's equivalence `measurableEquivPiIoc`). Then y_i − x_i ∈ Z for every i, so y = x + k with k ∈ Z^d, and transfer(f)(q x) = f(y) = f(x + k) = f(x) by hf.

## Conclusion dependence
None.

## Vacuity and junk values
hf is satisfiable (constants, x ↦ cos(2π x_1)); no junk operations.

## Readability
Standard.

## Weak target
Full statement.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement. Its only failures were repository-wide (the built book edition is out of date).

Verdict: PASS

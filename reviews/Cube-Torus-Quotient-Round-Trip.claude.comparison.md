# Audit of Cube-Torus-Quotient-Round-Trip (claude)

Fingerprint audited: `ead6675174b1b98af0f6ccc7daf17c3f58da0a607e3712b1522fd0712b1401a7`

## Premises from the source
The cited source is Brezis, Functional Analysis, Sobolev Spaces and PDE (2011), read in `literature/`. Brezis prints no statement about a torus transfer: periodicity appears only as background (Exercise 4.18 on T-periodic functions in L^p_loc(R), and Example 7 of Section 8.4 on periodic boundary conditions on (0,1)). The note says plainly that it is a project lemma with no printed source and that Brezis is background only, so the premises are those of the intended mathematics, written before reading the Lean:

- Standing setting (Brezis, Chapter 4 conventions): L^p and almost-everywhere notions are taken with respect to Lebesgue measure on a measurable subset of R^d; functions are compared up to null sets; 0 < p <= infinity for norms.
- Intended objects: d in N (d = 0 allowed: the torus and the cube are a point); the unit torus T^d = (R/Z)^d with its normalized Haar (probability) measure; the unit cube [0,1)^d with Lebesgue measure; the transfer reads f : R^d -> E on T^d through the representative of each torus point in the half-open cell (0,1]^d, which differs from [0,1)^d only in the null set of cell faces.
- Key fact used by every measure-theoretic statement: the cell section s : T^d -> R^d is a measurable embedding (Mathlib's measurable equivalence of T^d with the cell (0,1]^d, followed by inclusion of a measurable set) and pushes normalized Haar measure to Lebesgue measure on (0,1]^d, which equals Lebesgue measure on [0,1)^d because the two cells differ by a subset of finitely many hyperplanes. For a measurable embedding with s_* mu = nu, mu(s^{-1}N) = nu(N) for every set N, measurable or not.

Intended statement: for any type E and f : T^d -> E, transferring the periodic pullback f ∘ q back to the torus gives f, at every point.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | any d |
| E : Type* | typing | no structure |
| f : UnitAddTorus (Fin d) -> E | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | arbitrary torus function |

No hypotheses; no project structure.

## Source against note
No printed source; honest project lemma with the tag.

## Note against Lean
`lean/AnalysisBase/Domains/CubeTorus.lean:119`: `cubeToTorus (fun x => f (torusQuotient d (WithLp.toLp 2 x))) = f`. Matches the note (identity of functions, so pointwise everywhere).

## Proof sketch (project lemma)
At a torus point t, the left side is f(q(torusSection d t)). The section takes t to its representative in (0,1]^d via Mathlib's measurable equivalence of T^d with the cell, whose inverse is coordinatewise reduction mod 1, which is exactly `torusQuotient`; so q(torusSection d t) = t.

## Conclusion dependence
None.

## Vacuity and junk values
None.

## Readability
Standard.

## Weak target
Full statement; with the periodic round trip it shows the transfer identifies periodic functions on R^d with functions on T^d.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement. Its only failures were repository-wide (the built book edition is out of date).

Verdict: PASS

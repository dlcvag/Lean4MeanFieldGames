# Audit of Cube-Torus-Pointwise-Product (claude)

Fingerprint audited: `275a8a69d2dd2dac9d4d90cbb12e4f62f3dd1d35d1b0f2aa916477cda74a7084`

## Premises from the source
The cited source is Brezis, Functional Analysis, Sobolev Spaces and PDE (2011), read in `literature/`. Brezis prints no statement about a torus transfer: periodicity appears only as background (Exercise 4.18 on T-periodic functions in L^p_loc(R), and Example 7 of Section 8.4 on periodic boundary conditions on (0,1)). The note says plainly that it is a project lemma with no printed source and that Brezis is background only, so the premises are those of the intended mathematics, written before reading the Lean:

- Standing setting (Brezis, Chapter 4 conventions): L^p and almost-everywhere notions are taken with respect to Lebesgue measure on a measurable subset of R^d; functions are compared up to null sets; 0 < p <= infinity for norms.
- Intended objects: d in N (d = 0 allowed: the torus and the cube are a point); the unit torus T^d = (R/Z)^d with its normalized Haar (probability) measure; the unit cube [0,1)^d with Lebesgue measure; the transfer reads f : R^d -> E on T^d through the representative of each torus point in the half-open cell (0,1]^d, which differs from [0,1)^d only in the null set of cell faces.
- Key fact used by every measure-theoretic statement: the cell section s : T^d -> R^d is a measurable embedding (Mathlib's measurable equivalence of T^d with the cell (0,1]^d, followed by inclusion of a measurable set) and pushes normalized Haar measure to Lebesgue measure on (0,1]^d, which equals Lebesgue measure on [0,1)^d because the two cells differ by a subset of finitely many hyperplanes. For a measurable embedding with s_* mu = nu, mu(s^{-1}N) = nu(N) for every set N, measurable or not.

Intended statement: for E with a multiplication and f, g : R^d -> E, transfer(f·g) = transfer(f)·transfer(g) pointwise on T^d.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | any d |
| E : Type*, [Mul E] | typing | needed to form the product |
| f : (Fin d -> R) -> E | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | arbitrary |
| g : (Fin d -> R) -> E | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | arbitrary |

No hypotheses; no project structure.

## Source against note
No printed source; honest project lemma with the tag.

## Note against Lean
`lean/AnalysisBase/Domains/CubeTorus.lean:115`: `cubeToTorus (fun x => f x * g x) = fun x => cubeToTorus f x * cubeToTorus g x`. Matches the note (order of factors kept, so no commutativity is assumed or needed).

## Proof sketch (project lemma)
Unfold: both sides at a torus point x are f(s x) * g(s x) with s x = ofLp(torusSection d x).

## Conclusion dependence
None.

## Vacuity and junk values
None; a genuine identity of functions.

## Readability
Standard.

## Weak target
Full statement.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement. Its only failures were repository-wide (the built book edition is out of date).

Verdict: PASS

# Audit of Cube-Torus-AE-Predicates (claude)

Fingerprint audited: `d707a50af638fa5e688b15fc53ce38fbd3cb1735b9aa640a7998e7ab9db0820c`

## Premises from the source
The cited source is Brezis, Functional Analysis, Sobolev Spaces and PDE (2011), read in `literature/`. Brezis prints no statement about a torus transfer: periodicity appears only as background (Exercise 4.18 on T-periodic functions in L^p_loc(R), and Example 7 of Section 8.4 on periodic boundary conditions on (0,1)). The note says plainly that it is a project lemma with no printed source and that Brezis is background only, so the premises are those of the intended mathematics, written before reading the Lean:

- Standing setting (Brezis, Chapter 4 conventions): L^p and almost-everywhere notions are taken with respect to Lebesgue measure on a measurable subset of R^d; functions are compared up to null sets; 0 < p <= infinity for norms.
- Intended objects: d in N (d = 0 allowed: the torus and the cube are a point); the unit torus T^d = (R/Z)^d with its normalized Haar (probability) measure; the unit cube [0,1)^d with Lebesgue measure; the transfer reads f : R^d -> E on T^d through the representative of each torus point in the half-open cell (0,1]^d, which differs from [0,1)^d only in the null set of cell faces.
- Key fact used by every measure-theoretic statement: the cell section s : T^d -> R^d is a measurable embedding (Mathlib's measurable equivalence of T^d with the cell (0,1]^d, followed by inclusion of a measurable set) and pushes normalized Haar measure to Lebesgue measure on (0,1]^d, which equals Lebesgue measure on [0,1)^d because the two cells differ by a subset of finitely many hyperplanes. For a measurable embedding with s_* mu = nu, mu(s^{-1}N) = nu(N) for every set N, measurable or not.

Intended statement: for any type E, f : R^d -> E and predicate P on E, P(transfer of f) holds a.e. on T^d iff P(f) holds a.e. on [0,1)^d. No measurability is needed, since a measurable embedding transports null sets of arbitrary (non-measurable) sets.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | dimension, any d including 0 |
| E : Type* | typing | no structure needed |
| f : (Fin d -> R) -> E | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | arbitrary function, no measurability |
| P : E -> Prop | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | arbitrary predicate, no measurability of {P} |

No hypotheses. No project structure in the statement; `torusMeasure d` is `Measure.pi (fun _ => AddCircle.haarAddCircle)` (normalized Haar product, a probability measure), `cubeToTorus f x = f (ofLp (torusSection d x))`, and the cube measure is `volume.restrict (Set.univ.pi fun _ => Set.Ico 0 1)`.

## Source against note
Nothing printed to restrict or lose; the note is honest that it is a project lemma, and it carries the `project-lemma` tag.

## Note against Lean
`lean/AnalysisBase/Domains/CubeTorus.lean:97`: `(∀ᵐ x ∂torusMeasure d, P (cubeToTorus f x)) ↔ ∀ᵐ x ∂volume.restrict ([0,1)^d), P (f x)`. Quantifiers, measures and the cube [0,1)^d match the note exactly; E and P are as general as the note says.

## Proof sketch (project lemma)
Let s = ofLp ∘ torusSection d and nu = Lebesgue on [0,1)^d. Then s is a measurable embedding and s_* torusMeasure = Lebesgue on (0,1]^d = nu (cells differ by a null set). With N = {y | ¬P(f y)} (arbitrary set), the left side says torusMeasure(s^{-1}N) = 0 and the right says nu(N) = 0; for a measurable embedding these are equal for every N (Mathlib `MeasurableEmbedding.map_apply`). True for all d, E, f, P.

## Conclusion dependence
No constants or witnesses.

## Vacuity and junk values
No hypotheses, no integral, division or derivative. Non-trivial: for P = (· = 0) it identifies a.e. vanishing on the two sides.

## Readability
Standard mathematical language; generality (arbitrary E, P) has the use the note names (sign constraints, bounds).

## Weak target
It is the full transfer of a.e. statements.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement (no argumentless `Prop` in its closure). Its only failures were repository-wide (the built book edition is out of date).

Verdict: PASS

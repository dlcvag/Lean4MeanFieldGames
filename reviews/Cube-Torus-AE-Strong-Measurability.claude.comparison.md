# Audit of Cube-Torus-AE-Strong-Measurability (claude)

Fingerprint audited: `50f67774b789b655bab27005a38b61978f2c01b36053d9acbcedc2e53d3e3fe8`

## Premises from the source
The cited source is Brezis, Functional Analysis, Sobolev Spaces and PDE (2011), read in `literature/`. Brezis prints no statement about a torus transfer: periodicity appears only as background (Exercise 4.18 on T-periodic functions in L^p_loc(R), and Example 7 of Section 8.4 on periodic boundary conditions on (0,1)). The note says plainly that it is a project lemma with no printed source and that Brezis is background only, so the premises are those of the intended mathematics, written before reading the Lean:

- Standing setting (Brezis, Chapter 4 conventions): L^p and almost-everywhere notions are taken with respect to Lebesgue measure on a measurable subset of R^d; functions are compared up to null sets; 0 < p <= infinity for norms.
- Intended objects: d in N (d = 0 allowed: the torus and the cube are a point); the unit torus T^d = (R/Z)^d with its normalized Haar (probability) measure; the unit cube [0,1)^d with Lebesgue measure; the transfer reads f : R^d -> E on T^d through the representative of each torus point in the half-open cell (0,1]^d, which differs from [0,1)^d only in the null set of cell faces.
- Key fact used by every measure-theoretic statement: the cell section s : T^d -> R^d is a measurable embedding (Mathlib's measurable equivalence of T^d with the cell (0,1]^d, followed by inclusion of a measurable set) and pushes normalized Haar measure to Lebesgue measure on (0,1]^d, which equals Lebesgue measure on [0,1)^d because the two cells differ by a subset of finitely many hyperplanes. For a measurable embedding with s_* mu = nu, mu(s^{-1}N) = nu(N) for every set N, measurable or not.

Intended statement: for a topological space E and f : R^d -> E, the transfer is a.e. strongly measurable for normalized Haar measure iff f is a.e. strongly measurable for Lebesgue measure on [0,1)^d.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | any d |
| E : Type*, [TopologicalSpace E] | typing | strong measurability is defined for topological targets |
| f : (Fin d -> R) -> E | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | arbitrary, no measurability |

No hypotheses; no project structure.

## Source against note
No printed source; honest project lemma with the tag.

## Note against Lean
`lean/AnalysisBase/Domains/CubeTorus.lean:63`: `AEStronglyMeasurable (cubeToTorus f) (torusMeasure d) ↔ AEStronglyMeasurable f (volume.restrict ([0,1)^d))`. Matches the note, with E only a topological space, as stated.

## Proof sketch (project lemma)
cubeToTorus f = f ∘ s with s a measurable embedding and s_* torusMeasure = nu := Lebesgue on [0,1)^d. For a measurable embedding, g ∘ s is a.e. strongly measurable for mu iff g is a.e. strongly measurable for s_* mu (Mathlib `MeasurableEmbedding.aestronglyMeasurable_map_iff`; the forward direction extends a strongly measurable a.e. representative from the measurable image s(T^d) by a constant, which works for any topological E once E is nonempty, and E is nonempty whenever f exists with d any, since the domain is nonempty). So both sides are equivalent.

## Conclusion dependence
No constants or witnesses.

## Vacuity and junk values
None.

## Readability
Standard.

## Weak target
Full statement.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement. Its only failures were repository-wide (the built book edition is out of date).

Verdict: PASS

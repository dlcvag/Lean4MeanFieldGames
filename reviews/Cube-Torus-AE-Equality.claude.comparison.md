# Audit of Cube-Torus-AE-Equality (claude)

Fingerprint audited: `a7859a949330bb11078fbd2519d7e1bd535a3333bf5673987fbf788f84354684`

## Premises from the source
The cited source is Brezis, Functional Analysis, Sobolev Spaces and PDE (2011), read in `literature/`. Brezis prints no statement about a torus transfer: periodicity appears only as background (Exercise 4.18 on T-periodic functions in L^p_loc(R), and Example 7 of Section 8.4 on periodic boundary conditions on (0,1)). The note says plainly that it is a project lemma with no printed source and that Brezis is background only, so the premises are those of the intended mathematics, written before reading the Lean:

- Standing setting (Brezis, Chapter 4 conventions): L^p and almost-everywhere notions are taken with respect to Lebesgue measure on a measurable subset of R^d; functions are compared up to null sets; 0 < p <= infinity for norms.
- Intended objects: d in N (d = 0 allowed: the torus and the cube are a point); the unit torus T^d = (R/Z)^d with its normalized Haar (probability) measure; the unit cube [0,1)^d with Lebesgue measure; the transfer reads f : R^d -> E on T^d through the representative of each torus point in the half-open cell (0,1]^d, which differs from [0,1)^d only in the null set of cell faces.
- Key fact used by every measure-theoretic statement: the cell section s : T^d -> R^d is a measurable embedding (Mathlib's measurable equivalence of T^d with the cell (0,1]^d, followed by inclusion of a measurable set) and pushes normalized Haar measure to Lebesgue measure on (0,1]^d, which equals Lebesgue measure on [0,1)^d because the two cells differ by a subset of finitely many hyperplanes. For a measurable embedding with s_* mu = nu, mu(s^{-1}N) = nu(N) for every set N, measurable or not.

Intended statement: for f, g : R^d -> E (E any type), the transfers agree a.e. on T^d iff f = g a.e. on [0,1)^d.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | any d |
| E : Type* | typing | no structure needed |
| f : (Fin d -> R) -> E | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | arbitrary |
| g : (Fin d -> R) -> E | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | arbitrary |

No hypotheses; no project structure. `=ᵐ[μ]` is Mathlib's a.e. equality (`∀ᵐ x ∂μ, f x = g x`).

## Source against note
No printed source; the note says so and is tagged `project-lemma`.

## Note against Lean
`lean/AnalysisBase/Domains/CubeTorus.lean:105`: `cubeToTorus f =ᵐ[torusMeasure d] cubeToTorus g ↔ f =ᵐ[volume.restrict ([0,1)^d)] g`. Matches the note: same measures, both directions, arbitrary E, f, g.

## Proof sketch (project lemma)
Apply the a.e.-predicate transfer to the pair function x ↦ (f x, g x) and P(a, b) := a = b, noting cubeToTorus of the pair is the pair of the transfers (definitional). The a.e.-predicate transfer holds for every set because s is a measurable embedding with s_* torusMeasure = Lebesgue on [0,1)^d (see premises).

## Conclusion dependence
No constants or witnesses.

## Vacuity and junk values
No hypotheses or junk-valued operations. Non-trivial: it shows the transfer is injective on a.e. classes of the cube and respects them.

## Readability
Plain mathematical statement.

## Weak target
Full statement of what is wanted.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement. Its only failures were repository-wide (the built book edition is out of date).

Verdict: PASS

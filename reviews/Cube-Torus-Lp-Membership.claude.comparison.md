# Audit of Cube-Torus-Lp-Membership (claude)

Fingerprint audited: `458f082b8003b14a9075c35a8fc3a2cf16e8ed845dd88fdf03f6438bb717c8b9`

## Premises from the source
The cited source is Brezis, Functional Analysis, Sobolev Spaces and PDE (2011), read in `literature/`. Brezis prints no statement about a torus transfer: periodicity appears only as background (Exercise 4.18 on T-periodic functions in L^p_loc(R), and Example 7 of Section 8.4 on periodic boundary conditions on (0,1)). The note says plainly that it is a project lemma with no printed source and that Brezis is background only, so the premises are those of the intended mathematics, written before reading the Lean:

- Standing setting (Brezis, Chapter 4 conventions): L^p and almost-everywhere notions are taken with respect to Lebesgue measure on a measurable subset of R^d; functions are compared up to null sets; 0 < p <= infinity for norms.
- Intended objects: d in N (d = 0 allowed: the torus and the cube are a point); the unit torus T^d = (R/Z)^d with its normalized Haar (probability) measure; the unit cube [0,1)^d with Lebesgue measure; the transfer reads f : R^d -> E on T^d through the representative of each torus point in the half-open cell (0,1]^d, which differs from [0,1)^d only in the null set of cell faces.
- Key fact used by every measure-theoretic statement: the cell section s : T^d -> R^d is a measurable embedding (Mathlib's measurable equivalence of T^d with the cell (0,1]^d, followed by inclusion of a measurable set) and pushes normalized Haar measure to Lebesgue measure on (0,1]^d, which equals Lebesgue measure on [0,1)^d because the two cells differ by a subset of finitely many hyperplanes. For a measurable embedding with s_* mu = nu, mu(s^{-1}N) = nu(N) for every set N, measurable or not.

Intended statement: for a normed abelian group E, f : R^d -> E and every exponent p in [0, infinity], the transfer is in L^p(T^d) iff f is in L^p([0,1)^d).

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | any d |
| E : Type*, [NormedAddCommGroup E] | typing | `MemLp` needs a norm |
| f : (Fin d -> R) -> E | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | arbitrary |
| p : ENNReal | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | all exponents; Brezis's range 1 <= p <= infinity is included, and the extra range [0,1) is harmless (MemLp at p = 0 is a.e. strong measurability, at 0 < p < 1 the usual quasi-norm finiteness) |

No hypotheses; no project structure.

## Source against note
No printed source; honest project lemma with the tag. The note's "for all p in [0, infinity]" matches the Lean.

## Note against Lean
`lean/AnalysisBase/Domains/CubeTorus.lean:72`: `MemLp (cubeToTorus f) p (torusMeasure d) ↔ MemLp f p (volume.restrict ([0,1)^d))`. Matches the note.

## Proof sketch (project lemma)
MemLp g p mu = AEStronglyMeasurable g mu ∧ eLpNorm g p mu < ∞. Both conjuncts transfer along the measurable embedding s with s_* torusMeasure = Lebesgue on [0,1)^d (a.e. strong measurability lemma and equality of eLpNorm). True for every p.

## Conclusion dependence
None.

## Vacuity and junk values
None. At p = 0 MemLp reduces to a.e. strong measurability (eLpNorm is 0 there for measurable functions), and the equivalence is still true and meaningful.

## Readability
Standard.

## Weak target
Full statement.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement. Its only failures were repository-wide (the built book edition is out of date).

Verdict: PASS

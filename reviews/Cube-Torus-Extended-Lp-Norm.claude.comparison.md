# Audit of Cube-Torus-Extended-Lp-Norm (claude)

Fingerprint audited: `9245abb96fdc00614e11ece403d3353ff6e3c96b40da3b2af10d6d2006f4d6a2`

## Premises from the source
The cited source is Brezis, Functional Analysis, Sobolev Spaces and PDE (2011), read in `literature/`. Brezis prints no statement about a torus transfer: periodicity appears only as background (Exercise 4.18 on T-periodic functions in L^p_loc(R), and Example 7 of Section 8.4 on periodic boundary conditions on (0,1)). The note says plainly that it is a project lemma with no printed source and that Brezis is background only, so the premises are those of the intended mathematics, written before reading the Lean:

- Standing setting (Brezis, Chapter 4 conventions): L^p and almost-everywhere notions are taken with respect to Lebesgue measure on a measurable subset of R^d; functions are compared up to null sets; 0 < p <= infinity for norms.
- Intended objects: d in N (d = 0 allowed: the torus and the cube are a point); the unit torus T^d = (R/Z)^d with its normalized Haar (probability) measure; the unit cube [0,1)^d with Lebesgue measure; the transfer reads f : R^d -> E on T^d through the representative of each torus point in the half-open cell (0,1]^d, which differs from [0,1)^d only in the null set of cell faces.
- Key fact used by every measure-theoretic statement: the cell section s : T^d -> R^d is a measurable embedding (Mathlib's measurable equivalence of T^d with the cell (0,1]^d, followed by inclusion of a measurable set) and pushes normalized Haar measure to Lebesgue measure on (0,1]^d, which equals Lebesgue measure on [0,1)^d because the two cells differ by a subset of finitely many hyperplanes. For a measurable embedding with s_* mu = nu, mu(s^{-1}N) = nu(N) for every set N, measurable or not.

Intended statement: for a normed abelian group E, f : R^d -> E and p in [0, infinity], the extended L^p seminorm of the transfer on T^d equals that of f on [0,1)^d.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | any d |
| E : Type*, [NormedAddCommGroup E] | typing | `eLpNorm` needs a norm |
| f : (Fin d -> R) -> E | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | arbitrary, no measurability |
| p : ENNReal | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | all exponents; the content is 0 < p <= infinity, and p = 0 is a stated convention |

No hypotheses; no project structure.

## Source against note
No printed source; the Fidelity section says plainly that the note is a project lemma and Brezis is background only. Remark (not a fidelity defect): unlike its sibling notes, this note's front matter lacks the `project-lemma` tag that the ruling of plan.md section 7 asks such a note to carry; it should be added so that a person can find it, but the note itself states the absence of a printed source plainly, which is the condition for approval.

## Note against Lean
`lean/AnalysisBase/Domains/CubeTorus.lean:55`: `eLpNorm (cubeToTorus f) p (torusMeasure d) = eLpNorm f p (volume.restrict ([0,1)^d))`. Matches the note.

I checked the note's Convention paragraph against the pinned Mathlib (`Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean`, `def eLpNorm`): in this pin `eLpNorm f p μ` is `∞` when f is not a.e. strongly measurable, and otherwise 0 at p = 0, `eLpNormEssSup` at p = ∞ and `eLpNorm'` with exponent p.toReal otherwise. So the note's description (∞ for non-measurable f at every p, 0 at p = 0 for measurable f, not the measure of the support) is accurate, and its example f ≡ 1 is right.

## Proof sketch (project lemma)
If f is not a.e. strongly measurable on [0,1)^d, neither is the transfer (a.e. strong measurability transfers along the measurable embedding s), and both sides are ∞. Otherwise both are a.e. strongly measurable; at p = 0 both are 0; at p = ∞ the essential suprema agree since a.e. bounds transfer (the a.e.-predicate lemma); for 0 < p < ∞, ∫⁻ ‖f ∘ s‖ₑ^p dtorusMeasure = ∫⁻ ‖f‖ₑ^p d(s_* torusMeasure) for arbitrary functions under a measurable embedding, and s_* torusMeasure = Lebesgue on [0,1)^d.

## Conclusion dependence
None.

## Vacuity and junk values
The totalized cases (∞ for non-measurable f; 0 at p = 0) are spelled out in the Statement itself, as section 7 requires ("The Statement is read as mathematics"), so the statement is not true only by an unstated Lean convention. For measurable f and 0 < p <= ∞ it carries the genuine content.

## Readability
Standard, with the convention stated.

## Weak target
Full statement.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement. Its only failures were repository-wide (the built book edition is out of date).

Verdict: PASS

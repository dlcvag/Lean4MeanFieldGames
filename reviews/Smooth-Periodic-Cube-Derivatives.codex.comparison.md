# Fidelity comparison: Smooth-Periodic-Cube-Derivatives

## Source premises and quantifiers

Brezis2011.pdf, Chapter 8, Example 7, printed pp. 227–228, treats the periodic problem -u''+u=f on (0,1), with u(0)=u(1), u'(0)=u'(1), and tests v in H¹ satisfying equal endpoint values. For each f in L² it constructs an H² solution; continuity of f gives a classical solution. This is periodic Sobolev background, not a printed change-of-norm derivative theorem. The project claim must instead be justified by the chain rule for the coordinate identity between the finite-dimensional Euclidean and supremum norms. Its intended quantification is every smooth periodic scalar function, every coordinate and every point; no constant is selected.

Process disclosure: source locators were obtained from the note’s Fidelity section. That extraction also exposed the following generated signature before this reconstruction was written; the requested strict premises-first reading order was therefore not fully met. No target Lean implementation or challenge was opened before this reconstruction, and no other system’s comparison was read.

## Binder and hypothesis accounting

The `ruled` classifications use the explicit project-lemma permission in plan.md §7; they do not claim these assumptions were printed in the contextual source. The proof sketch below supplies the independent justification. All listed data are universally quantified unless identified as an existential witness inside a premise.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, arbitrary finite dimension | ruled (plan.md section 7, Restricted statements and project lemmas) |
| φ : SmoothPeriodic d | ruled (plan.md section 7, Restricted statements and project lemmas) |
| φ.toFun : EuclideanSpace ℝ (Fin d) → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| φ.smooth : ContDiff ℝ ∞ φ.toFun | ruled (plan.md section 7, Restricted statements and project lemmas) |
| φ.periodic : IsPeriodic φ.toFun | ruled (plan.md section 7, Restricted statements and project lemmas) |
| i : Fin d, any coordinate | ruled (plan.md section 7, Restricted statements and project lemmas) |
| x : Fin d → ℝ, any point | ruled (plan.md section 7, Restricted statements and project lemmas) |
| In periodicity: every k : Fin d → ℤ and every Euclidean x | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Canonical real normed-space instances; finite coordinate and basis instances | typing |

## Source, note and Lean

The note expressly disclaims a printed source for this bridge. The Brezis key ends in 2010 but its bibliography entry actually gives 2011, matching the local book. Its periodic boundary discussion is context only. The note's Euclidean coordinate identification matches `WithLp.toLp 2`; `i` ranges over all coordinates and the equality holds at every point, not merely almost everywhere. `CubeTorus.lean:162` and `Challenges/AnalysisBase/Domains/CubeTorus.lean:54` have the same signature. There are no additional hypotheses in the challenge.

Independent proof: let L be the identity-on-coordinates continuous linear equivalence from the sup-norm coordinate space to Euclidean space. Since φ is smooth, D(φ∘L)(x)=Dφ(Lx)∘L. Apply to the i-th basis vector; L(e_i)=EuclideanSpace.single i 1. This is precisely both sides of the target. Periodicity is unnecessary for the chain rule but is the explicitly stated scope of this bridge for periodic tests.

## Definitions, nonvacuity and dependencies

Body: PASS. `partialDeriv` is fderiv applied to the Euclidean standard basis. `SmoothPeriodic` has exactly the three fields listed in the table; no additional bundled assumptions. Carrier/type: PASS, the Euclidean versus coordinate function spaces are explicitly related by a genuine continuous linear equivalence. Representative independence: PASS, these are actual functions, not arbitrary representatives of an a.e. class; the coordinate transfer is canonical. Characterization: PASS, smoothness is global C∞ and `IsPeriodic` means invariance under every integer-lattice translate. Choice: PASS, neither derivative nor transfer uses an arbitrary chosen representative.

Smoothness ensures both derivatives are genuine, so the default-zero fderiv branch is unavailable. No integral or division occurs. Constant tests witness consistency in every dimension; in positive dimension sin(2πx_i) gives a nonconstant test. For d=0 there is no coordinate i, correctly making the coordinate-indexed assertion empty, not invalidating any positive-dimensional assertion. There are no existential output constants or witnesses. The identity is readable and serves the stated cube/torus bridge.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` was run read-only. It printed no mechanical warning for this statement or its definition closure, in particular no argument-free Prop warning. It failed only because the built book and status editions are stale; its other warnings concern five unrelated paper tasks and an aggregate count of undocumented upstream declarations. No files were regenerated. The inspected definitions contain no hidden global proposition assumed as a hypothesis.

This is a theorem audit, not a new kernel check. The signature and its defining predicates were inspected in the actual Lean source. No audit records, builds, approvals or git writes were performed. The result is a named project lemma, explicitly tagged as such, with its limited role stated; it does not stand in for a cited book theorem or an MFG existence/uniqueness capstone. The compact-support-on-restricted-measure, L-infinity duality, L1 weak compactness and vector-valued completeness traps do not enter this statement.

Verdict: PASS — The mathematical statement and its definitions faithfully express the explicitly identified project lemma. The reading-order limitation disclosed above remains.

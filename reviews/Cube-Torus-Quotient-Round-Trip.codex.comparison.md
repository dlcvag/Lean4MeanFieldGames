# Fidelity comparison: Cube-Torus-Quotient-Round-Trip

Auditor: codex (OpenAI), 2026-12-05.

## Premises and quantifiers

The only citation is background: `brezisFunctionalAnalysisSobolev2010`, verified against `literature/books/foundations/Brezis2011.pdf`, title/copyright pages and preface p. viii. The bibliography correctly gives 2011 despite the key suffix. Brezis adopts real vector spaces as a standing convention, but no numbered source theorem is claimed here. These elementary transfer identities are project statements, not a restatement of a Brezis theorem.

For every natural dimension d, type E, and function f from the unit torus to E, composing f with the quotient map and then evaluating at a unit-cell representative recovers f everywhere. This requires the representative map to be a section of the quotient, not a two-sided inverse on all coordinate functions.

Process limitation: the initial full note read exposed its generated Lean signature before this premises reconstruction was written. This reconstruction precedes inspection of the actual implementation and challenge, but is not a pristine blind source-first audit. No other system's comparison or seeded fixture was read.

## Binder and hypothesis inventory

Mathematical parameters of these explicitly source-free project lemmas are classified under the section 7 ruling, not attributed to a nonexistent printed source. Expanded predicate rows apply at every occurrence, including the conclusion.

| Binder or hypothesis | Classification |
|---|---|
| Universe u | typing |
| d : ℕ, including zero | ruled (plan.md section 7, project-lemma ruling) |
| E : Type u | ruled (plan.md section 7, project-lemma ruling) |
| f : UnitAddTorus (Fin d) → E | ruled (plan.md section 7, project-lemma ruling) |
| Evaluation point x : UnitAddTorus (Fin d), universally under function equality | ruled (plan.md section 7, project-lemma ruling) |
| Cell d: value z : Fin d → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| Cell d: ∀ i : Fin d, 0 < z i ∧ z i ≤ 1 | ruled (plan.md section 7, project-lemma ruling) |
| Coordinate index i : Fin d in cell/quotient/section definitions | ruled (plan.md section 7, project-lemma ruling) |

## Source, note and Lean comparison

Brezis is background only, not the source of a numbered theorem here. The tagged project lemma states a right-inverse identity, and `cubeToTorus_quotient` in `lean/AnalysisBase/Domains/CubeTorus.lean:119` says exactly this. There is no attached challenge. In particular the function f starts on the torus: periodicity of a separately supplied coordinate function is not being silently assumed.

## Definition checks

Inspected `lean/AnalysisBase/Spec/Domains/CubeTorus.lean` and `Spec/Domains/Torus.lean`. The transfer is exactly f evaluated at `WithLp.ofLp (torusSection d x)`. The section uses the measurable equivalence with the half-open cell (0,1]^d. The quotient maps each real coordinate to its class in ℝ/ℤ; `WithLp.toLp` and `ofLp` only change the coordinate wrapper.

Body PASS: these operations implement evaluation and reduction modulo integers. Carrier/type PASS: coordinate functions and torus functions are genuine pointwise functions, not Lp equivalence classes. Representative independence PASS: every torus input has its unique (0,1]^d representative. Characterization PASS: this is precisely the declared cell-evaluation transfer, not an assertion that every coordinate function descends independently of its representative. Choice PASS: the convention is fixed, not an arbitrary `Classical.choose` or zero fallback. For a nonperiodic f another cell convention can change the transfer, as it should; the theorem remains valid for the chosen convention. The project-defined Cell subtype has only the value and interval-membership condition tabulated above. No SmoothPeriodic bundle or its smoothness/periodicity fields occur in these targets; unrelated derivative definitions in the same imported module are not dependencies of their meanings.

## Independent proof and dependencies

For each torus point x, q(s(x))=x because the cell equivalence and its inverse are inverse maps. Hence transfer of f composed with q at x is f(q(s(x)))=f(x). The implementation applies congrArg f to `cellEquiv.symm_apply_apply`, precisely this identity. There are no existential witnesses or constants. Arbitrary E is appropriate because the proof only substitutes equal arguments.

## Vacuity, junk values and target strength

For E=ℝ, d=1, a constant function or any nonconstant torus function supplies genuine examples; d=0 is valid too. There is no demand that f be continuous at the cell seam. The zero class uses coordinate 1 in (0,1], which still maps to the zero class; endpoints therefore cause no error. The theorem does not assert the opposite round trip for arbitrary nonperiodic coordinate functions: for g(t)=t that opposite identity would fail outside the cell. The note's right-inverse orientation is correct. No derivative, integral, zero division, compact-support or functional-analytic compactness trap arises. This exact pointwise bridge is the advertised target.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 for three global freshness problems: built book edition, built status edition, and docs/ledger.csv. It also warned about five unrelated open paper tasks (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters), and reported 422 upstream declarations without notes. None was a warning for this statement. No zero-argument Prop warning was printed for its closure. The relevant local definitions were also inspected directly; none hides an assumed fixed theorem. This is a statement/fidelity review, not a fresh compilation or kernel replay. No generated record was changed.

Verdict: PASS

The mathematical statement, note and inspected Lean agree under the declared project conventions; the proof sketch establishes the project lemma. This verdict has the source-first process limitation disclosed above.

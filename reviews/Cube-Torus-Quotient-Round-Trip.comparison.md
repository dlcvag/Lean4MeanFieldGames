# Fidelity comparison: Cube-Torus-Quotient-Round-Trip

Auditor: codex (OpenAI). Date: 2026-11-24.

## Source premises reconstructed before opening the statement or Lean

The citation metadata identifies `brezisFunctionalAnalysisSobolev2010`. The bibliography resolves this unchanged citekey to H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), checked in `literature/books/foundations/Brezis2011.pdf`. I first read the cited book, not the note body or its formalization.

Brezis Chapter 4 starts with a measure space (Omega, M, mu), a sigma-algebra M and a countably additive measure; it also adopts sigma-finiteness as a standing convention (printed p. 89), and identifies functions equal almost everywhere. Section 4.2 defines scalar Lp for every 1 <= p <= infinity through measurability and integrability of the p-th power (essential boundedness for infinity). Its vector-valued discussion at the end of Chapter 4 assumes a Banach target E and strongly measurable functions, with norm in scalar Lp. These are statements about measurable functions modulo null sets, not a pointwise identity of arbitrary representatives. Exercise 4.18 takes 1 <= p <= infinity, a locally Lp real function on R, and T-periodicity almost everywhere; it concerns rescaled periodic functions and weak convergence, not a cube/quotient equivalence.

Section 9.1 (printed pp. 263-264) fixes an open Omega subset R^N and 1 <= p <= infinity. For every u in Lp(Omega), membership in W^(1,p) means there exist g_1,...,g_N in Lp(Omega) such that for every smooth compactly supported test phi and every coordinate i, integral u partial_i phi = - integral g_i phi. Derivatives are unique almost everywhere. The test has compact support *inside* the open domain. The source does not identify this open-domain definition with a periodic weak derivative without a boundary compatibility condition.

There is no cube-to-UnitAddTorus transfer statement in these passages, nor a printed theorem asserting any of the named project transfer operations. Plan.md section 14 separately adopts a normalized Haar torus, periodic Euclidean calculus, and a half-open fundamental cell as a measure-preserving bridge. It calls for these bridge results, but does not turn them into a theorem printed in Brezis. I will therefore test both mathematical validity and whether the note accurately marks the result as an auxiliary project lemma under plan.md section 7.

## Verdict and source against note

Verdict: FAIL

The round-trip identity is correct. The note fails plan.md section 7's project-lemma provenance conditions: Brezis has no printed statement of this bridge theorem, the Fidelity does not explicitly identify the citation as background and declare the absence of a printed source, and the required `project-lemma` tag is missing. Its reason for having no challenge also names an outdated location: `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus`, moved unchanged according to docs/SPEC_CHANGES.md, 23 November 2026. The latter is documentation drift, not a defect in the equality.

There is no mathematical counterexample to this quotient-section identity. A concrete counterexample to conflating it with a pointwise statement about arbitrary representatives of the source's Lp classes is the pair f = 1_{ {0} } and g = 0 on the one-dimensional torus. They are the same Lp class for every standard p, but are distinct functions. This theorem returns f itself, retaining its value 1 at 0; it does not identify f pointwise with g. Brezis's almost-everywhere function convention therefore cannot serve as the full pointwise statement printed here without declaring the extra project construction.

## Complete binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe of the arbitrary target. |
| `d : Nat` | ruled | plan.md section 14, Torus trial: finite-dimensional unit lattice quotient. |
| `E : Type u_1` | typing | Output carrier; no algebraic or topological assumptions are used. |
| `f : UnitAddTorus (Fin d) -> E` | ruled | plan.md section 14, Torus trial: arbitrary torus representative whose pullback is transported. |
| Coordinate `x : Fin d -> Real` in the pullback lambda | typing | Bound input of quotient pullback. |
| `Cell d` carrier `.val : Fin d -> Real` | typing | Coordinates of the representative subtype. |
| `Cell d` predicate: for every coordinate `i`, `0 < val i` and `val i <= 1` | ruled | plan.md section 14, Torus trial: the chosen half-open cell. |
| Coordinate `i : Fin d` in the cell predicate | typing | Index of the component inequalities. |

No predicate premise and no project-defined bundle of analytic assumptions is present. The measurable equivalence used to construct the section is a concrete imported equivalence, not an arbitrary hypothesized inverse.

## Note against Lean and independent proof sketch

`cubeToTorus_quotient` at `lean/AnalysisBase/Domains/CubeTorus.lean:119` says precisely that applying the transfer to `x -> f (torusQuotient d (WithLp.toLp 2 x))` gives f as a function. The Euclidean conversion changes only the coordinate type. All quantifiers are unrestricted as printed. No challenge was requested or read.

For any torus point z, the chosen representative s(z) is in the same quotient class, so q(s(z)) = z. Therefore transfer(f composed with q)(z) = f(q(s(z))) = f(z). This works for arbitrary E and f; it uses only the quotient-section identity. In particular it does not need measurability or periodicity assumptions on f, since f already lives on the quotient. Any right inverse section would give the same result. The proof is the elementary complete proof of this project lemma, not a source Sobolev theorem in disguise.

There are no existential witnesses, constants, or hidden dependence restrictions in the conclusion. The section is fixed globally by the adopted cell convention and drops out of this composite.

## Definitions, vacuity and traps

`torusQuotient` is the actual coordinatewise quotient modulo Z; `torusSection` is the representative supplied by the torus-cell measurable equivalence; `cubeToTorus` evaluates at that representative. These bodies and carriers are correct. Each is well-defined on its stated domain, the composite characterizes the original quotient function exactly, and its value does not depend on a choice among representatives. There is no zero fallback or `Classical.choose` solution hidden in the conclusion.

Real constant functions supply nonvacuous examples. For d = 0 the torus and coordinate space are singleton spaces and the same identity applies. The statement permits arbitrary pointwise representatives, and claims pointwise equality of actual functions, not equality only of Lp classes. No integrals, derivatives, divisions, exponents, support conditions, weak compactness or duality occur. No assumption on a vector-valued target is needed for simple evaluation. The target is appropriately small and readable as a bridge, but the citation and project-lemma disclosure do not yet meet the audit rule.

## Mechanical warnings and verification scope

The parent auditor ran `python3 tools/mfg.py coherence` read-only on 2026-11-24 against the existing exported declarations. It printed no mechanical warning for this note or its target declaration; in particular no nullary Prop warning applies here. The global command exited 1 for unrelated repository coherence failures, so this is not a claim that the whole repository passed. Direct inspection of the target's project definition closure likewise found no assumed nullary proposition. No Lean rebuild, challenge check, audit record, approval, review command, or git write was performed. Only the requested comparison file was written for this note.

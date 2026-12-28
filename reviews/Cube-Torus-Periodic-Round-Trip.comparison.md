# Fidelity comparison: Cube-Torus-Periodic-Round-Trip

Auditor: codex (OpenAI). Date: 2026-11-24.

## Source premises reconstructed before opening the statement or Lean

The citation metadata identifies `brezisFunctionalAnalysisSobolev2010`. The bibliography resolves this unchanged citekey to H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), checked in `literature/books/foundations/Brezis2011.pdf`. I first read the cited book, not the note body or its formalization.

Brezis Chapter 4 starts with a measure space (Omega, M, mu), a sigma-algebra M and a countably additive measure; it also adopts sigma-finiteness as a standing convention (printed p. 89), and identifies functions equal almost everywhere. Section 4.2 defines scalar Lp for every 1 <= p <= infinity through measurability and integrability of the p-th power (essential boundedness for infinity). Its vector-valued discussion at the end of Chapter 4 assumes a Banach target E and strongly measurable functions, with norm in scalar Lp. These are statements about measurable functions modulo null sets, not a pointwise identity of arbitrary representatives. Exercise 4.18 takes 1 <= p <= infinity, a locally Lp real function on R, and T-periodicity almost everywhere; it concerns rescaled periodic functions and weak convergence, not a cube/quotient equivalence.

Section 9.1 (printed pp. 263-264) fixes an open Omega subset R^N and 1 <= p <= infinity. For every u in Lp(Omega), membership in W^(1,p) means there exist g_1,...,g_N in Lp(Omega) such that for every smooth compactly supported test phi and every coordinate i, integral u partial_i phi = - integral g_i phi. Derivatives are unique almost everywhere. The test has compact support *inside* the open domain. The source does not identify this open-domain definition with a periodic weak derivative without a boundary compatibility condition.

There is no cube-to-UnitAddTorus transfer statement in these passages, nor a printed theorem asserting any of the named project transfer operations. Plan.md section 14 separately adopts a normalized Haar torus, periodic Euclidean calculus, and a half-open fundamental cell as a measure-preserving bridge. It calls for these bridge results, but does not turn them into a theorem printed in Brezis. I will therefore test both mathematical validity and whether the note accurately marks the result as an auxiliary project lemma under plan.md section 7.

## Verdict and source against note

Verdict: FAIL

The pointwise theorem is correct, but the note fails the project-lemma provenance requirements of plan.md section 7. Brezis does not state this bridge theorem. “Project bridge theorem” does not plainly say that no printed source exists and that the citation is background; the required `project-lemma` tag is absent. The claimed reason for lacking a challenge is also outdated: `cubeToTorus` now lives in `AnalysisBase.Spec.Domains.CubeTorus`, moved unchanged under docs/SPEC_CHANGES.md, 23 November 2026. The relocation does not invalidate the theorem.

A concrete counterexample to identifying this pointwise premise with Brezis's almost-everywhere periodic convention is f(x) = 1 when x = 0 and 0 otherwise on R. It is equal almost everywhere to the zero function, hence is 1-periodic almost everywhere as in Exercise 4.18. But the `(0,1]` section sends q(0) to 1, so `cubeToTorus(f)(q(0)) = f(1) = 0`, whereas f(0) = 1. The note correctly assumes periodicity at every point, which excludes this example. This demonstrates a source-to-note difference, not a false Lean conclusion.

## Complete binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe of arbitrary values. |
| `d : Nat` | ruled | plan.md section 14, Torus trial: integer-lattice quotient in finite dimension. |
| `E : Type u_1` | typing | The identity of values needs no algebra or topology on the target. |
| `f : (Fin d -> Real) -> E` | ruled | plan.md section 14, Torus trial: coordinate representative. |
| `hf : forall k x, f (x + cast k) = f x` | ruled | plan.md section 14, Torus trial: pointwise periodic Euclidean calculus; the independent quotient proof below explains why this assumption is exactly needed for the pointwise conclusion. |
| `k : Fin d -> Int` in `hf` | ruled | plan.md section 14, Torus trial: every integer lattice translation. |
| `x : Fin d -> Real` in `hf` | ruled | plan.md section 14, Torus trial: periodicity at every point, not merely almost everywhere. |
| `i : Fin d` in `fun i => cast (k i)` | typing | Coordinatewise embedding of the lattice. |
| Final `x : Fin d -> Real` | ruled | plan.md section 14, Torus trial: arbitrary point of the pullback identity. |
| `Cell d` carrier `.val : Fin d -> Real` | typing | Coordinates of the representative subtype. |
| `Cell d` predicate: for every coordinate `i`, `0 < val i` and `val i <= 1` | ruled | plan.md section 14, Torus trial: half-open fundamental cell convention. |
| Coordinate `i : Fin d` of the cell predicate | typing | Index of the component bounds. |

There are no project bundles hiding analytic assumptions. The imported `IsPeriodic` predicate unfolds to precisely the displayed lattice identity; its bound `k` and `x` are accounted for above.

## Note against Lean and independent proof sketch

`cubeToTorus_lift` at `lean/AnalysisBase/Domains/CubeTorus.lean:125` matches the note's all-points conclusion and all-points integer periodicity. `WithLp.toLp 2` merely changes from the sup-norm coordinate type to Euclidean coordinates; it does not change coordinate values. There is no measurability, differentiability or integrability assumption, and none is required. No challenge was requested or read.

For every coordinate vector x, its section representative s(q(x)) differs from x by an integer vector k. Therefore f(s(q(x))) = f(x+k) = f(x). This proves the theorem for every target type E and every dimension, and shows that the conclusion does not depend on the choice of representative within a lattice class. It also explains why the stronger pointwise periodicity premise cannot be silently replaced by the source's almost-everywhere periodicity convention.

There are no constants or existential witnesses in the conclusion. The integer vector used only in this proof depends on x and the chosen cell; it is not additional theorem data or a hidden uniform choice.

## Definitions, vacuity and traps

The transfer body evaluates the full coordinate function at the deterministic `(0,1]^d` section; the quotient body reduces every coordinate modulo Z. Their carriers are appropriate. Their composite characterizes the original function exactly when it is constant on lattice classes. For periodic f the output is independent of representative or endpoint convention. Arbitrary nonperiodic f would retain section dependence; that stronger identity is explicitly not claimed. No junk fallback or arbitrary chosen solution appears.

Constant functions into any inhabited E satisfy `hf`, as do real trigonometric polynomials. When E is empty and the domain is nonempty there is no f, but the theorem also has abundant inhabited specializations and does not rely on that vacuity. At d = 0 the domain is a singleton and the identity remains literal. At boundary points such as x = 0, the needed equality f(1) = f(0) follows from `hf`. No totalized derivative, integral, division, support condition, scalar duality, weak compactness, or vector-valued analytic estimate occurs. The lemma is a useful and readable quotient bridge, but the current note lacks the required explicit project provenance.

## Mechanical warnings and verification scope

The parent auditor ran `python3 tools/mfg.py coherence` read-only on 2026-11-24 against the existing exported declarations. It printed no mechanical warning for this note or its target declaration; in particular no nullary Prop warning applies here. The global command exited 1 for unrelated repository coherence failures, so this is not a claim that the whole repository passed. Direct inspection of the target's project definition closure likewise found no assumed nullary proposition. No Lean rebuild, challenge check, audit record, approval, review command, or git write was performed. Only the requested comparison file was written for this note.

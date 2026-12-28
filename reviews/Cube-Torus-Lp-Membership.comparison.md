# Fidelity comparison: Cube-Torus-Lp-Membership

Auditor: codex (OpenAI). Date: 2026-11-24.

## Source premises reconstructed before opening the statement or Lean

The citation metadata identifies `brezisFunctionalAnalysisSobolev2010`. The bibliography resolves this unchanged citekey to H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), checked in `literature/books/foundations/Brezis2011.pdf`. I first read the cited book, not the note body or its formalization.

Brezis Chapter 4 starts with a measure space (Omega, M, mu), a sigma-algebra M and a countably additive measure; it also adopts sigma-finiteness as a standing convention (printed p. 89), and identifies functions equal almost everywhere. Section 4.2 defines scalar Lp for every 1 <= p <= infinity through measurability and integrability of the p-th power (essential boundedness for infinity). Its vector-valued discussion at the end of Chapter 4 assumes a Banach target E and strongly measurable functions, with norm in scalar Lp. These are statements about measurable functions modulo null sets, not a pointwise identity of arbitrary representatives. Exercise 4.18 takes 1 <= p <= infinity, a locally Lp real function on R, and T-periodicity almost everywhere; it concerns rescaled periodic functions and weak convergence, not a cube/quotient equivalence.

Section 9.1 (printed pp. 263-264) fixes an open Omega subset R^N and 1 <= p <= infinity. For every u in Lp(Omega), membership in W^(1,p) means there exist g_1,...,g_N in Lp(Omega) such that for every smooth compactly supported test phi and every coordinate i, integral u partial_i phi = - integral g_i phi. Derivatives are unique almost everywhere. The test has compact support *inside* the open domain. The source does not identify this open-domain definition with a periodic weak derivative without a boundary compatibility condition.

There is no cube-to-UnitAddTorus transfer statement in these passages, nor a printed theorem asserting any of the named project transfer operations. Plan.md section 14 separately adopts a normalized Haar torus, periodic Euclidean calculus, and a half-open fundamental cell as a measure-preserving bridge. It calls for these bridge results, but does not turn them into a theorem printed in Brezis. I will therefore test both mathematical validity and whether the note accurately marks the result as an auxiliary project lemma under plan.md section 7.

## Verdict and source against note

Verdict: FAIL

The mathematical equivalence is sound, but this note does not satisfy the source/provenance requirement in plan.md section 7, “Restricted statements and project lemmas.” Brezis supplies background definitions, not this transfer theorem. The Fidelity calls it a “Project bridge theorem,” but does not plainly identify the citation as background and state that there is no printed source. Its tags lack the required `project-lemma` tag. These are provenance failures, not a claimed refutation of the Lean theorem. The Fidelity also says `cubeToTorus` is outside `Spec/`; it is now in `AnalysisBase.Spec.Domains.CubeTorus`, as recorded in docs/SPEC_CHANGES.md, 23 November 2026. That outdated sentence is not itself a mathematical defect.

A concrete counterexample to treating the note as a restatement of the cited source's setting is the allowed target E = Z with its normed additive group: Brezis's vector-valued discussion assumes a Banach vector space, whereas Z has no real vector-space structure. Likewise p = 0 is allowed here but is outside Brezis's Chapter 4 Lp definition. The theorem remains true in these cases, by the proof below. There is no mathematical counterexample to this transfer equivalence; the failed claim is source fidelity as currently documented.

## Complete binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe of the target type. |
| `d : Nat` | ruled | plan.md section 14, Torus trial: finite-dimensional unit torus and half-open cell, including the zero-dimensional case. |
| `E : Type u_1` | typing | Carrier of values. |
| `[NormedAddCommGroup E]` | ruled | plan.md section 14, Target spaces: only norm structure needed for Lp membership transport; no completeness or scalar multiplication is used, as the proof below checks. |
| `f : (Fin d -> Real) -> E` | ruled | plan.md section 14, Torus trial: arbitrary coordinate representative for the measure-preserving bridge, rather than an assumed periodic function. |
| `p : ENNReal` | ruled | plan.md section 14, Exponents and Torus trial: include infinity; the measure transport proof below also establishes zero and subunit exponents. |
| Integration/domain coordinate `x : Fin d -> Real` in the cube predicate | typing | Bound variable specifying the product cell. |
| `Cell d` carrier `.val : Fin d -> Real` | typing | Coordinate realization of the cell subtype used by the section. |
| `Cell d` predicate: for every coordinate `i`, `0 < val i` and `val i <= 1` | ruled | plan.md section 14, Torus trial; the chosen `(0,1]^d` section differs from `[0,1)^d` only by a null boundary. |
| Coordinate index `i : Fin d` in the cell predicate | typing | One bound pair per coordinate. |

`MemLp` is a Mathlib predicate, not a project bundle hiding assumptions: it means almost-everywhere strong measurability and finite `eLpNorm`. Both sides assert these two conditions; neither is assumed as a premise. No additional project-defined structure fields occur.

## Note against Lean and independent proof sketch

The actual declaration at `lean/AnalysisBase/Domains/CubeTorus.lean:72` has precisely the dimension, normed additive group, arbitrary function, and extended exponent printed in the Statement. The right measure is Lebesgue measure restricted to `univ.pi (fun _ => Ico 0 1)`; the left is product normalized Haar measure. There is no missing measurability premise: measurability is part of the equivalent membership conditions. No challenge was requested or read.

Let s be the coordinate section of the torus into `(0,1]^d`. It is a measurable embedding and its pushforward of normalized Haar measure is Lebesgue measure restricted to that cell. The latter measure equals restriction to `[0,1)^d`, since finitely many coordinate faces are null. Almost-everywhere strong measurability transports both ways under this measurable embedding; so does the extended norm. For finite positive p this follows by transporting the integral of the p-th power of the norm, and for infinity by transporting almost-everywhere bounds. At p = 0 Mathlib defines the extended norm as zero; `MemLp` still requires almost-everywhere strong measurability, and that condition transports. Thus the general statement needs neither Banach completeness nor real scalar structure. This is an auxiliary bridge, not a substitute for any source Sobolev or reflexivity theorem.

There are no existential constants or witnesses in the conclusion. The equivalence is uniform in all displayed data.

## Definitions, boundary cases, vacuity and traps

The body `cubeToTorus f x = f (WithLp.ofLp (torusSection d x))` correctly implements evaluation at the fixed section. Its carrier is the full coordinate-space function, not literally a function defined only on `[0,1)^d`. It is well-defined on quotient points using the deterministic half-open representative. It characterizes the prescribed bridge on almost-everywhere classes. Pointwise values of nonperiodic inputs depend on the cell convention: in dimension one, the indicator of `{1}` transfers to value 1 at the zero torus point although it vanishes on `[0,1)`. This does not affect Lp membership or create a junk fallback. No `Classical.choose` or undefined integral is used to manufacture the result.

Zero functions witness membership for every exponent; constants do so on the probability cell. Dimension zero is a singleton probability space, so the theorem is nonvacuous there too. The p = 0 convention is a Mathlib Lp-membership convention, not an assertion that the usual Lp norm is a norm at zero. No differentiation, division, compact-support density, L-infinity duality or weak L1 compactness occurs. Target assumptions suffice for the norm transport. The mathematical statement is readable and serves the adopted torus bridge; the source labelling must be repaired for a passing audit.

## Mechanical warnings and verification scope

The parent auditor ran `python3 tools/mfg.py coherence` read-only on 2026-11-24 against the existing exported declarations. It printed no mechanical warning for this note or its target declaration; in particular no nullary Prop warning applies here. The global command exited 1 for unrelated repository coherence failures, so this is not a claim that the whole repository passed. Direct inspection of the target's project definition closure likewise found no assumed nullary proposition. No Lean rebuild, challenge check, audit record, approval, review command, or git write was performed. Only the requested comparison file was written for this note.

# Fidelity comparison: Cube-Torus-Pointwise-Product

Auditor: codex (OpenAI). Date: 2026-11-24.

## Source premises reconstructed before opening the statement or Lean

The citation metadata identifies `brezisFunctionalAnalysisSobolev2010`. The bibliography resolves this unchanged citekey to H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), checked in `literature/books/foundations/Brezis2011.pdf`. I first read the cited book, not the note body or its formalization.

Brezis Chapter 4 starts with a measure space (Omega, M, mu), a sigma-algebra M and a countably additive measure; it also adopts sigma-finiteness as a standing convention (printed p. 89), and identifies functions equal almost everywhere. Section 4.2 defines scalar Lp for every 1 <= p <= infinity through measurability and integrability of the p-th power (essential boundedness for infinity). Its vector-valued discussion at the end of Chapter 4 assumes a Banach target E and strongly measurable functions, with norm in scalar Lp. These are statements about measurable functions modulo null sets, not a pointwise identity of arbitrary representatives. Exercise 4.18 takes 1 <= p <= infinity, a locally Lp real function on R, and T-periodicity almost everywhere; it concerns rescaled periodic functions and weak convergence, not a cube/quotient equivalence.

Section 9.1 (printed pp. 263-264) fixes an open Omega subset R^N and 1 <= p <= infinity. For every u in Lp(Omega), membership in W^(1,p) means there exist g_1,...,g_N in Lp(Omega) such that for every smooth compactly supported test phi and every coordinate i, integral u partial_i phi = - integral g_i phi. Derivatives are unique almost everywhere. The test has compact support *inside* the open domain. The source does not identify this open-domain definition with a periodic weak derivative without a boundary compatibility condition.

There is no cube-to-UnitAddTorus transfer statement in these passages, nor a printed theorem asserting any of the named project transfer operations. Plan.md section 14 separately adopts a normalized Haar torus, periodic Euclidean calculus, and a half-open fundamental cell as a measure-preserving bridge. It calls for these bridge results, but does not turn them into a theorem printed in Brezis. I will therefore test both mathematical validity and whether the note accurately marks the result as an auxiliary project lemma under plan.md section 7.

## Verdict and source against note

Verdict: FAIL

The equality is mathematically correct, including its minimal algebraic setting. The failure is the source/provenance rule in plan.md section 7: the note cites Brezis, which does not print this cube-transfer lemma, but does not plainly say that it has no printed source and lacks the required `project-lemma` tag. Calling it a “Project bridge lemma” is useful but does not complete that requirement. Its statement that `cubeToTorus` lies outside `Spec/` is additionally stale after the unchanged move recorded in docs/SPEC_CHANGES.md, 23 November 2026. That stale location is not a mathematical counterexample.

A concrete example showing that the claimed source cannot be read as the theorem's full algebraic statement is E = {0,1} with the binary operation a*b = 1-a (independent of b). This is a valid `Mul E`, without associativity, commutativity or any norm or measure structure. The displayed product identity still holds, whereas Brezis's scalar or Banach-valued Lp theory does not have this setting. Thus the failure concerns an unmarked auxiliary generalization/source attribution, not the truth of the identity; there can be no false numerical instance of an equality obtained by identical function evaluation.

## Complete binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe of the output carrier. |
| `d : Nat` | ruled | plan.md section 14, Torus trial: the adopted finite-dimensional quotient bridge. |
| `E : Type u_1` | typing | Output carrier; no analytic structure is needed. |
| `[Mul E]` | typing | Supplies exactly the binary operation used in the formula; there are no algebraic laws assumed. |
| `f : (Fin d -> Real) -> E` | ruled | plan.md section 14, Torus trial: first arbitrary coordinate function. |
| `g : (Fin d -> Real) -> E` | ruled | plan.md section 14, Torus trial: second arbitrary coordinate function, used for test-function products. |
| `x : Fin d -> Real` in the input product lambda | typing | Bound evaluation point of the input product. |
| `x : UnitAddTorus (Fin d)` in the output product lambda | typing | Bound evaluation point of the output product. |
| `Cell d` carrier `.val : Fin d -> Real` | typing | Coordinate representative subtype. |
| `Cell d` predicate: for every coordinate `i`, `0 < val i` and `val i <= 1` | ruled | plan.md section 14, Torus trial: fixed half-open cell. |
| Coordinate `i : Fin d` in the cell predicate | typing | Index of the component bounds. |

The target `Mul` is a Mathlib operation class, not a project bundle hiding a hypothesis. The cube section introduces no additional project structure fields beyond the cell data listed above.

## Note against Lean and independent proof sketch

The declaration at `lean/AnalysisBase/Domains/CubeTorus.lean:115` agrees exactly with the printed pointwise-product equality. In particular, the two functions need not be periodic, measurable, or integrable. Its codomain structure really is just `[Mul E]`. No challenge was requested or read.

For a torus point z, write s(z) for the fixed coordinate representative. By definition both sides evaluate to f(s(z))*g(s(z)). Function extensionality proves equality of the two torus functions. This proof works for any binary operation whatsoever, so the minimal target generality is justified and useful for transporting products in weak-derivative tests. It proves the full displayed auxiliary lemma; no larger analytical theorem is being established by this reflexive identity.

There are no constants or existential witnesses and no data-dependent bounds in the conclusion. Both sides use exactly the same section, not separately chosen representatives.

## Definitions, vacuity and traps

The `cubeToTorus` body, coordinate-space input carrier, and quotient output carrier correctly implement this compositional identity. The section is a deterministic `(0,1]^d` representative, so the operation is well defined as a torus function. It characterizes transfer via that fixed section; it does not assert that an arbitrary nonperiodic function descends independently of every representative. For example f(x)=x in dimension one takes different values on 0 and 1, although these have the same quotient. Choosing another section can change the transferred function, but never this product identity because both sides change together. No `Classical.choose` witness or fallback value produces the equality.

Take E = R and f = g = 1 for a nonvacuous instance, or any two real functions whatsoever. Dimension zero is the singleton case and works identically. There are no exponents, endpoints, derivatives, integrals or divisions. Compact-support, L-infinity-duality, vector-space-completeness and weak-L1-compactness traps are absent. The lemma is readable and useful, but a passing source audit requires its auxiliary provenance and tag to be explicit.

## Mechanical warnings and verification scope

The parent auditor ran `python3 tools/mfg.py coherence` read-only on 2026-11-24 against the existing exported declarations. It printed no mechanical warning for this note or its target declaration; in particular no nullary Prop warning applies here. The global command exited 1 for unrelated repository coherence failures, so this is not a claim that the whole repository passed. Direct inspection of the target's project definition closure likewise found no assumed nullary proposition. No Lean rebuild, challenge check, audit record, approval, review command, or git write was performed. Only the requested comparison file was written for this note.

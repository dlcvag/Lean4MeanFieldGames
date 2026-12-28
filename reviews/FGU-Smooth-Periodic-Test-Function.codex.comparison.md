# Fidelity comparison: FGU-Smooth-Periodic-Test-Function

Auditor: codex. Date: 2026-11-28.

## Source premises recorded before note body and Lean

Source: literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, Definition def:strong, equation def:transport-strong, lines 261–279, and Notation, line 367. For every real-valued smooth test function phi on T^d the transport identity is required. The flat unit torus convention identifies these with C-infinity functions on R^d invariant under every integer coordinate translation. There is no compact-support condition on a chosen cell, no positivity condition on phi, and no dependence of the test class on the solution.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| d : ℕ | standing | Spatial dimension. |
| SmoothPeriodic.toFun : Field d | source | The scalar test function. |
| SmoothPeriodic.smooth | source | ContDiff at the coerced ℕ∞ top, namely C∞, not analytic regularity. |
| SmoothPeriodic.periodic | standing | Invariance under the integer lattice. |
| k : Fin d → ℤ in IsPeriodic | standing | Every integer translation. |
| x : Point d in IsPeriodic | standing | Every spatial point. |
| SmoothPeriodic.mk arguments toFun, smooth, periodic | typing | The constructor takes exactly the three fields separately listed above; no further conditions. |
| self : SmoothPeriodic d in toFun projection | typing | Access to the bundled function. |

## Comparison and checks

Source → note: the quantifier over C∞(T^d) in the transport identity is retained. Note → Lean: the three fields at `Spec/Definitions.lean:66` have exactly the described types, and `.mk` and `.toFun` are the generated constructor and projection. The `CoeFun` instance is just projection. There is no compact-support condition, positivity condition or analyticity condition.

Definition verdicts: body PASS; carrier PASS; representative independence PASS; characterization PASS; arbitrary-choice check PASS. A smooth torus function lifts along R^d→R^d/Z^d to a smooth invariant function; an invariant smooth function descends in every local quotient chart, proving the converse. Hence bundling does not restrict the tests. Proof fields carry no extra function data. Smooth functions equal a.e. on the torus agree everywhere by continuity and full support. All occurrences of fderiv in the associated test gradient are genuine derivatives because C∞ implies differentiability; evaluating on the coordinate basis gives partial derivatives, regardless of the equivalent sup norm.

Nonvacuity: constants, and sin(2πx_i) in positive dimension, are tests; in dimension zero all functions on the singleton are smooth and invariant. A smooth bump supported inside a cell can be periodized, so local distributional tests remain available. This specifically avoids confusing compact support for a restricted measure with compact support inside an open set. No integral or division appears in the bundle itself; no duality or compactness theorem is being asserted.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: no warning for this note or its named declarations, including no no-argument `Prop` warning. The command reported two unrelated stale built book editions, five unrelated open-task warnings and an aggregate upstream-note backlog. This is a source/statement audit, not a fresh build or proof receipt. No challenge was assigned. No other auditor's comparison or audit fixture was read.

Verdict: PASS — the bundle represents exactly smooth functions on the flat unit torus.

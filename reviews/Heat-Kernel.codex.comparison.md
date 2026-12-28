# Fidelity comparison: Heat-Kernel

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before Lean inspection

Source: literature/books/foundations/Evans2010.pdf, §2.3.1(a), printed p.46. For spatial dimension n>=1, x in R^n and t>0, Phi(x,t)=(4*pi*t)^(-n/2)*exp(-|x|²/(4*t)); for t<0 it is zero. The source calls (0,0) singular. Euclidean norm and Lebesgue spatial measure are standing conventions. No smoothness or datum is needed to define this kernel; claims about its integral have t>0.

These premises were written before opening the Lean or challenge. Front matter was read first to locate the sources. Citation-containing Fidelity lines were also extracted during source location; those excerpts included implementation descriptions. Thus source-before-Lean order was preserved, but the stricter source-before-any-note-prose order was not fully preserved. The full note/code comparison follows. No other comparison or audit fixture was read.

## Binder and hypothesis table

Rows include quantified variables inside the body; repeated uses of the same binder have the same classification. Standard Mathlib bundles are not project-defined structures.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | standing | Spatial dimension; zero dimension has the trivial kernel 1 at positive time. |
| x : EuclideanSpace ℝ (Fin n) | source | Spatial point, Euclidean norm. |
| t : ℝ | source | Source time variable; source meaning of this formula is explicitly limited to t>0 in the note. |

## Comparison and verdict

Verdict: PASS

The body at `lean/PDEBase/Spec/Parabolic/Heat.lean:33` is exactly the positive-time source formula, with the real exponent `-(n : ℝ)/2`, not natural division. The note explicitly says it is meaningful for t>0 and explicitly describes in Fidelity that its total Lean extension for nonpositive time differs from Evans's zero extension. Accordingly this pass is for the positive-time kernel with the disclosed total extension, not an assertion of equality to Evans on negative time.

Definition checks: **body PASS on the declared meaningful domain**; **carrier/type PASS with the disclosed extension**; **representatives PASS** (pointwise finite-dimensional data); **characterization PASS for t>0**; **arbitrary choice PASS on t>0**, with noncanonical convention-dependent values outside that domain. At positive t, 4πt>0 and neither division nor real power is a fallback. For n=0, the unique spatial point has kernel 1, agreeing with unit mass on R^0. At n=4,x=0,t=-1 the total formula gives (4π)^(-2), whereas Evans gives zero. This boundary test confirms why the note's qualification is essential. At t=0 the total formula is not initial delta data.

No PDE, initial trace, mass-one statement at nonpositive time, or claim for rough data is a hidden part of this definition. There is no integral or argument-free proposition. The use of a familiar scalar formula is readable and is not a weak theorem substituted for the heat-equation results, which are separate notes.

## Mechanical check

`python3 tools/mfg.py coherence` completed on 2026-11-28: no warning specific to this statement or an argument-free Prop in its closure. The command exited 1 for two stale generated book editions; its five task-status warnings concerned other papers. Those failures do not verify or refute this statement. This was a source/code fidelity audit, not a new compilation; no audit-recording command was run.

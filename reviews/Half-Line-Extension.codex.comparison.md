# Fidelity comparison: Half-Line-Extension

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

Gomes–Ricciardi, local final_version.tex, def:F (lines 442–449): at fixed (t,x), F(m)=∫₀ᵐ f(t,x,s)ds for m≥0 and +∞ for m<0. The half-line includes zero. The extension operation itself can apply to any already supplied real-valued function F on [0,∞); integration and growth hypotheses belong to construction of that input, not extension. Quantifiers: every input F, every real m, retain F(m) exactly on the closed half-line.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| F : ℝ → ℝ | source | The scalar input whose nonnegative part is retained; source parameters (t,x) are fixed. |
| m : ℝ | source | Every density argument, including zero and negative arguments. |
| branch condition 0 ≤ m | source | Exactly the closed half-line in def:F. |

## Comparison and checks

Source → note: the note correctly isolates extension from construction of the coupling primitive. The source actually writes the extension in `def:F`; `legtransF` gives the one-sided supremum. The note's equation/page pointer should be reconciled with this local version, but the operation is the same. Note → Lean: `MFG/Spec/Potential/Basic.lean`, `halfLineExtend`, retains `(F m : EReal)` when `0 ≤ m`, and returns `⊤` otherwise, including the correct equality endpoint.

- Body: PASS, the two branches are exact.
- Carrier/type: PASS, EReal can represent the required +∞; −∞ is never returned.
- Representatives: PASS, inputs agreeing on [0,∞) give identical extensions. No a.e. quotient is claimed; changing a nonnegative point value changes the function there.
- Characterization: PASS, this is precisely the extension operation, not an assertion that every F is a coupling primitive or convex.
- Arbitrary choice/junk: PASS, no `Classical.choose`, real supremum or integral occurs. The negative branch is an intentional constraint value, not an accidental fallback.

For F(m)=m² the output is m² on m≥0 and +∞ on m<0; at m=0 it is 0. The theorem-like motivation follows because negative m contribute −∞ to the conjugate and may be discarded. Readable and nonvacuous; no theorem or witness dependency is being smuggled into the definition.

Verdict: PASS

## Mechanical and scope checks

`python3 tools/mfg.py coherence` printed no warning for this statement, including no argument-free `Prop` warning. It exited 1 because the two generated book editions are stale; its other warnings concern unrelated tasks. No build or audit-record command was run. No assertion of new kernel checking is made. The compact-support/density, L∞ duality, target-space and L¹ weak-compactness traps do not introduce a hidden premise here; any relevant special case is discussed above.

# Fidelity comparison: Integer-Lattice-Shift

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before Lean inspection

No printed source is named in the note's source metadata. Independent mathematical specification to check: for every natural dimension d, every k in Z^d and every x in R^d, translation by the lattice vector is x↦x+k, with integers embedded coordinatewise in R. No regularity, nonzero dimension, representative, or analytic hypothesis is needed. Identities shift_0=id and shift_k composed with shift_l=shift_(k+l) characterize the intended translation action.

These premises were written before opening the Lean or challenge. Front matter was read first to locate the sources. The full note/code comparison follows. No other comparison or audit fixture was read.

## Binder and hypothesis table

Rows include quantified variables inside the body; repeated uses of the same binder have the same classification. Standard Mathlib bundles are not project-defined structures.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | typing | Number of coordinates of the lattice action. |
| k : Fin d → ℤ | typing | An integer lattice vector. |
| x : Fin d → ℝ | typing | A point of the coordinate space. |
| i : Fin d | typing | Coordinate evaluated in the definition. |

## Comparison and verdict

Verdict: PASS

This is an elementary project definition, with no printed citation to authenticate and no theorem being attributed to an external source. The body at `lean/NumericsBase/Spec/FiniteElements/Mesh.lean:48` is literally `x + fun i => (k i : ℝ)`. It matches the note's coordinate equation. The proof sketch independent of Lean is coordinatewise addition: shift_0(x)=x and shift_k(shift_l(x))=x+k+l=shift_(k+l)(x), with inverse shift_(-k). The all-zero vector and d=0 give valid examples.

Definition checks: **body PASS**; **carrier/type PASS** (coordinate functions, not torus equivalence classes); **representatives PASS** (no quotient used); **characterization PASS** (exact ordinary lattice translation); **arbitrary choice PASS** (canonical integer coercion, no choice). The supremum norm on the Pi type does not affect addition or this definition; no Euclidean norm claim is made here. It is not reduction modulo one: x+k need not remain in the unit cube, exactly as the note states. No analytic junk operation, unsatisfiable hypothesis, hidden bundle, or weak theorem target occurs. The section 7 `project-lemma` requirement concerns source-free results; this elementary definition asserts no such lemma.

## Mechanical check

`python3 tools/mfg.py coherence` completed on 2026-11-28: no warning specific to this statement or an argument-free Prop in its closure. The command exited 1 for two stale generated book editions; its five task-status warnings concerned other papers. Those failures do not verify or refute this statement. This was a source/code fidelity audit, not a new compilation; no audit-recording command was run.

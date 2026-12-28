# Fidelity comparison: AG-Plane

Auditor: codex (OpenAI).

## Source premises recorded before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, the authors’ version identified by `paper_registry/AshrafyanGomes2026.toml`; citation key `ashrafyanQuantifyingMinimizingCollision2026` verified in `bibliography/mfgv10_nn.bib:16356`.

The source works in the Euclidean plane R², with coordinates (x,y), Euclidean vector norm and planar Lebesgue measure (Section 2, lines 365–416). A coordinate identification must preserve this norm; no domain assumptions are needed to identify the plane.

Verdict: PASS

Source and note agree: the source uses Euclidean R² and the note explicitly distinguishes it from Lean’s sup-norm pair type. The implementation is `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:285` (`Plane`) and `:288` (`toPlane`). The latter has coordinates p.1 and p.2 in that order.

**Body: PASS.** `EuclideanSpace ℝ (Fin 2)` and `!₂[p.1,p.2]` give the stated norm and coordinate identification.

**Carrier/type: PASS.** Two real coordinates, not a sup-norm target for vector variation. `toPlane` is a coordinate homeomorphism and linear bijection; it is not an isometry from the pair type’s sup norm, and the note does not claim that.

**Representative independence: PASS.** There is no quotient or representative choice; equality is coordinatewise.

**Characterization: PASS.** Every Euclidean vector has the unique preimage `(v 0,v 1)`. The squared norm is p.1²+p.2², so this captures the whole plane.

**Arbitrary choice: PASS.** No `Classical.choose`, integral, derivative or denominator occurs. Inputs (0,0), (1,0), (0,1) give the expected vectors, so there is no vacuity. Readability is direct and no weak target is substituted.

## Binders and hypotheses

The rows expand project-defined predicates used in the statement; repeated occurrences use the same expansion with the indicated arguments. The standard Mathlib structures are not additional project-defined hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| Plane: real scalar field ℝ | standing |
| Plane: coordinate index Fin 2 | standing |
| toPlane: p : ℝ × ℝ | source |

## Mechanical and scope checks

`mfg.py coherence` reported 1162 notes and 0 problems. Its only informational message was that 447 upstream declarations lack notes; it emitted no statement-specific warning and no nullary `Prop` warning for this audit. This is a text/source audit, not a claim of a new build or kernel replay. No challenge was assigned. No other system’s comparison was read.

These are definitions, not replacement targets for the paper’s existence, compactness, recovery or duality theorems. There are no theorem constants to certify. Bound variables and witnesses are accounted for below; none smuggles in a compactness or coercivity theorem. The finite-dimensional real target is appropriate. No assertion about the dual of L∞ or about weak sequential compactness of bounded L¹ sets is used.

Form verification: checked with `mfg.py audit-form`; no audit or approval record was written.

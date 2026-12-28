# Fidelity comparison: AG-Lipschitz-Boundary

Auditor: codex (OpenAI).

## Source premises recorded before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, the authors’ version identified by `paper_registry/AshrafyanGomes2026.toml`; citation key `ashrafyanQuantifyingMinimizingCollision2026` verified in `bibliography/mfgv10_nn.bib:16356`.

Section 2 (lines 365–368) and Assumption A2 (lines 611–620) require a bounded simply connected open domain Ω in R² with Lipschitz boundary. The boundary property itself means that at each boundary point an orthogonal coordinate chart locally presents Ω on one side of the graph of a Lipschitz real function. Boundedness and simple connectivity are separate assumptions, not part of this local property.

Verdict: PASS

The source leaves the local definition standard; the note spells it out. `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:294` has exactly the note’s local image equality, positive radius, rigid motion, and Lipschitz graph. I also compared `lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean:39` and `:66`: identifying its one-dimensional tangential space with ℝ and its chart space with the Euclidean plane gives this predicate.

**Body: PASS.** Graph coordinate 1 is tangential and coordinate 0 normal. Both intersections use the same ball and its image. There is no accidental sup-norm ball.

**Carrier/type: PASS.** A predicate on sets, interpreted as the source’s boundary regularity on domains. The note correctly leaves boundedness and connectivity to separate assumptions. Equivalent norms give identical frontiers for the pair and Euclidean coordinates.

**Representative independence: PASS.** The predicate depends only on the set, not its description or a selected boundary parametrization.

**Characterization: PASS.** Standard local graph charts can be shrunk to balls; their graph functions can be extended to globally Lipschitz real functions without changing the chart. Conversely the displayed equality is precisely a local Lipschitz epigraph. A separate equation forcing the boundary point onto the graph is redundant: a frontier point can be neither strictly above nor strictly below it. Thus no extra restriction is hidden.

**Arbitrary choice: PASS.** The chart, graph, constant and radius are existential per boundary point, not fixed uniformly over all Ω or chosen to determine a value. Empty/full sets satisfy the predicate vacuously as the note discloses. A half-plane supplies a nonvacuous witness: identity motion, φ=0, L=0, arbitrary r>0 at each boundary point. There are no junk integrals or derivatives.

## Binders and hypotheses

The rows expand project-defined predicates used in the statement; repeated occurrences use the same expansion with the indicated arguments. The standard Mathlib structures are not additional project-defined hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| Ω : Set (ℝ × ℝ) | source |
| x : ℝ × ℝ | source |
| x ∈ frontier Ω | source |
| e : Plane ≃ᵃⁱ[ℝ] Plane | source |
| φ : ℝ → ℝ | source |
| L : ℝ≥0 | typing |
| r : ℝ | source |
| LipschitzWith L φ | source |
| 0 < r | source |
| local image equality | source |
| y : Plane in the graph set | typing |
| toPlane: coordinate point p | typing |

## Mechanical and scope checks

`mfg.py coherence` reported 1162 notes and 0 problems. Its only informational message was that 447 upstream declarations lack notes; it emitted no statement-specific warning and no nullary `Prop` warning for this audit. This is a text/source audit, not a claim of a new build or kernel replay. No challenge was assigned. No other system’s comparison was read.

These are definitions, not replacement targets for the paper’s existence, compactness, recovery or duality theorems. There are no theorem constants to certify. Bound variables and witnesses are accounted for below; none smuggles in a compactness or coercivity theorem. The finite-dimensional real target is appropriate. No assertion about the dual of L∞ or about weak sequential compactness of bounded L¹ sets is used.

Form verification: checked with `mfg.py audit-form`; no audit or approval record was written.

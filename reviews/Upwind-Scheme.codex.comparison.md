# Upwind-Scheme — codex fidelity comparison

## Source premises and quantifiers

Source inspected first: `literature/books/Tran2021/chapter3-HJ.tex` (author LaTeX; available in the main checkout). The premises below were written before opening the notes, Lean or challenges.

Source lines 897–952. At each mesh level choose positive dx, dt; spatial index j is an integer and time index n is a natural number. c>0; initial data are bounded uniformly continuous C¹ functions. Grid nodes are (j dx,n dt). For arbitrary grid values, the residual is (U_j^{n+1}-U_j^n)/dt+c(U_j^n-U_{j-1}^n)/dx; its zero equation is the update (1-c dt/dx)U_j^n+(c dt/dx)U_{j-1}^n. Initial data and mesh convergence belong to solving the PDE, not to defining this stencil.

## Binder inventory

Each declaration has its own rows; repeated names in different declarations have their own scope. These are ordinary predicates and functions, not project-defined structure bundles. Predicate quantifiers are expanded below.

### `grid1D`

`lean/NumericsBase/Spec/Schemes/SchemeExamples.lean:37`.

| Binder or hypothesis | Classification |
|---|---|
| `Δx` : `ℕ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δt` : `ℕ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `k` : `ℕ` | source |

### `upwindUpdate`

`lean/NumericsBase/Spec/Schemes/SchemeExamples.lean:50`.

| Binder or hypothesis | Classification |
|---|---|
| `c` : `ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δx` : `ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δt` : `ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `uPrev` : `ℝ` | source |
| `uCurr` : `ℝ` | source |

### `upwindOperator`

`lean/NumericsBase/Spec/Schemes/SchemeExamples.lean:55`.

| Binder or hypothesis | Classification |
|---|---|
| `c` : `ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δx` : `ℕ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δt` : `ℕ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `k` : `ℕ` | source |
| `u` : `EuclideanSpace ℝ (Fin 2) → ℝ` | typing |
| `z` : `EuclideanSpace ℝ (Fin 2)` | source |

### Grid membership binders

| Binder or hypothesis | Classification |
|---|---|
| z: candidate Euclidean grid point | source |
| j: existential integer spatial index | source |
| m: existential natural time index | source |
| z 0 = j times Δx k | source |
| z 1 = m times Δt k | source |

## Source against note; note against Lean

The note accurately specifies the (1−c dt/dx) times the center plus c dt/dx times the left value. Direct inspection of `lean/NumericsBase/Spec/Schemes/SchemeExamples.lean` confirms all coordinates and signs. The operator evaluates old values one time step before the evaluation point and divides new value minus update by dt. At positive-time grid nodes all those old nodes remain in the grid. Spatial indices are integers, time indices are naturals, including time zero. The set-builder gives exactly the coordinate grid, not merely a subset of its nodes.

The source's initial data assumptions concern constructing a PDE solution and are not conditions on this algebraic stencil. No initial-value solver or convergence theorem is claimed. Fixed ratios across k are similarly irrelevant to a single stencil; the note explicitly distinguishes arbitrary mesh sequences from the refinement regime of the example. There is no challenge for these definitions.

## Separate definition verdicts

- **Body: PASS.** Expanding the update gives the displayed residual of the source for nonzero mesh sizes. Multiplying by dt recovers the source scheme. In the Lax–Friedrichs formulas θ/(dt/dx)/dx = θ/dt, and similarly in y; there is no missing factor of two in the second difference.
- **Carrier/type: PASS as the explicitly disclosed total algebraic extension.** The note states all-real parameters and the zero-division convention, then identifies the positive-mesh source regime. Euclidean space with coordinate indices 0 through 1 is the correct space-time carrier. This is a reusable concrete Euclidean stencil within plan.md section 14, not an assertion that zero or negative mesh sizes define a valid approximation family.
- **Representative independence: PASS.** Values at an interior grid node depend only on the listed old grid values and the new grid value. Equal restrictions to the grid give equal residuals. Set membership uses existence of indices and never chooses a representation. Even when meshes collapse, no representative is selected.
- **Characterization: PASS on the source regime.** The full update and operator are specified, and the residual vanishes exactly when the new value equals the update if dt is nonzero. Arbitrary off-grid evaluation is explicitly an ambient extension; no source interpretation is claimed there.
- **Choice/junk values: PASS with the stated limitation.** No `Classical.choose` or arbitrary selected index occurs in these bodies. Division at zero is Lean's fixed zero: at dt=0 the operator is identically zero. That value cannot be used as a meaningful numerical equation. The note discloses it, and the monotonicity theorem requires positive meshes.

The generalization proof for the `ruled` rows is direct algebra: the update expression is a total real function for any parameters; on nonzero meshes expansion of `(new−update)/dt` is the source residual, without Lipschitz, initial-data or CFL assumptions. For zero parameters the separately disclosed convention defines an extension only. Varying k does not enter any of these pointwise algebraic identities. This serves the shared stencil/monotonicity interface, not unrelated abstract generality.

## Vacuity, boundary cases and coverage

There are no hypotheses that can make the definition vacuous. For c=1 and dx=dt=1 the update returns the left value; at c dt/dx=2 its center coefficient is negative.
The positive-time restriction in applications is essential: at time zero the backward time nodes are outside the source grid. This is a complete definition of the advertised stencil, not a replacement for a convergence theorem. No source misprint affects this example. The move into Spec is recorded in `docs/SPEC_CHANGES.md`, 10 December 2026.

Verdict: PASS — the definitions faithfully give the advertised algebraic stencils, with their total extensions explicitly delimited.

## Mechanical checks and scope

The bibliography key `tranHamiltonJacobiEquationsTheory2021` is present in `bibliography/mfgv10_nn.bib:16365`; citations were checked in the author LaTeX. No other system’s comparison was read. I ran the exact `coherence.disguised_theorems` routine used by `mfg.py coherence`, read-only on the existing production/challenge export: all 24 requested declarations were present, and it returned no warnings. The project definition closures were inspected: no argument-free Prop or hidden structure assumption occurs. I did not invoke full coherence, whose `ensure_current` may rebuild and write files; this is not a fresh build or full coherence pass.

No integrals or measure restrictions occur. The compact-support, L∞ duality, vector integration and L¹ weak compactness traps are inapplicable. Euclidean coordinates and pointwise inequalities are readable. No audit records, source, note, Lean or challenge files were changed.

Validation: `mfg.py audit-form` checks the verdict and binder-table form; this comparison is a fidelity audit, not a new compilation or kernel replay.

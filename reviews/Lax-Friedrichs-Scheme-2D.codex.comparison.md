# Lax-Friedrichs-Scheme-2D — codex fidelity comparison

## Source premises and quantifiers

Source inspected first: `literature/books/Tran2021/chapter3-HJ.tex` (author LaTeX; available in the main checkout). The premises below were written before opening the notes, Lean or challenges.

Source lines 1007–1040. H is globally Lipschitz on R², initial data bounded uniformly continuous and Lipschitz. dx,dy,dt>0; j,l integers,n natural. Ratios dt/dx,dt/dy fixed along refinements. Grid is (j dx,l dy,n dt). theta>0. Residual is forward time difference plus H of both centered slopes minus theta/dt times the sum of both second differences. Update has center coefficient 1-4theta and four neighbor coefficients theta, minus dt H. All grid values arbitrary.

## Binder inventory

Each declaration has its own rows; repeated names in different declarations have their own scope. These are ordinary predicates and functions, not project-defined structure bundles. Predicate quantifiers are expanded below.

### `grid2D`

`lean/NumericsBase/Spec/Schemes/SchemeExamples.lean:43`.

| Binder or hypothesis | Classification |
|---|---|
| `Δx` : `ℕ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δy` : `ℕ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δt` : `ℕ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `k` : `ℕ` | source |

### `laxFriedrichs2DUpdate`

`lean/NumericsBase/Spec/Schemes/SchemeExamples.lean:81`.

| Binder or hypothesis | Classification |
|---|---|
| `H` : `ℝ → ℝ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δx` : `ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δy` : `ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δt` : `ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `θ` : `ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `uLeft` : `ℝ` | source |
| `uRight` : `ℝ` | source |
| `uDown` : `ℝ` | source |
| `uUp` : `ℝ` | source |
| `uCurr` : `ℝ` | source |

### `laxFriedrichs2DOperator`

`lean/NumericsBase/Spec/Schemes/SchemeExamples.lean:88`.

| Binder or hypothesis | Classification |
|---|---|
| `H` : `ℝ → ℝ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δx` : `ℕ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δy` : `ℕ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `Δt` : `ℕ → ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `θ` : `ℝ` | ruled (plan.md section 14; algebraic extension proved below) |
| `k` : `ℕ` | source |
| `u` : `EuclideanSpace ℝ (Fin 3) → ℝ` | typing |
| `z` : `EuclideanSpace ℝ (Fin 3)` | source |

### Grid membership binders

| Binder or hypothesis | Classification |
|---|---|
| z: candidate Euclidean grid point | source |
| j: existential integer spatial index | source |
| l: existential integer second spatial index | source |
| m: existential natural time index | source |
| z 0 = j times Δx k | source |
| z 1 = l times Δy k | source |
| z 2 = m times Δt k | source |

## Source against note; note against Lean

The note accurately specifies the (1−4θ) times the center plus θ times all four neighbors minus dt times H of the two centered slopes. Direct inspection of `lean/NumericsBase/Spec/Schemes/SchemeExamples.lean` confirms all coordinates and signs. The operator evaluates old values one time step before the evaluation point and divides new value minus update by dt. At positive-time grid nodes all those old nodes remain in the grid. Spatial indices are integers, time indices are naturals, including time zero. The set-builder gives exactly the coordinate grid, not merely a subset of its nodes.

The source's initial data assumptions concern constructing a PDE solution and are not conditions on this algebraic stencil. No initial-value solver or convergence theorem is claimed. Fixed ratios across k are similarly irrelevant to a single stencil; the note explicitly distinguishes arbitrary mesh sequences from the refinement regime of the example. There is no challenge for these definitions.

## Separate definition verdicts

- **Body: PASS.** Expanding the update gives the displayed residual of the source for nonzero mesh sizes. Multiplying by dt recovers the source scheme. In the Lax–Friedrichs formulas θ/(dt/dx)/dx = θ/dt, and similarly in y; there is no missing factor of two in the second difference.
- **Carrier/type: PASS as the explicitly disclosed total algebraic extension.** The note states all-real parameters and the zero-division convention, then identifies the positive-mesh source regime. Euclidean space with coordinate indices 0 through 2 is the correct space-time carrier. This is a reusable concrete Euclidean stencil within plan.md section 14, not an assertion that zero or negative mesh sizes define a valid approximation family.
- **Representative independence: PASS.** Values at an interior grid node depend only on the listed old grid values and the new grid value. Equal restrictions to the grid give equal residuals. Set membership uses existence of indices and never chooses a representation. Even when meshes collapse, no representative is selected.
- **Characterization: PASS on the source regime.** The full update and operator are specified, and the residual vanishes exactly when the new value equals the update if dt is nonzero. Arbitrary off-grid evaluation is explicitly an ambient extension; no source interpretation is claimed there.
- **Choice/junk values: PASS with the stated limitation.** No `Classical.choose` or arbitrary selected index occurs in these bodies. Division at zero is Lean's fixed zero: at dt=0 the operator is identically zero. That value cannot be used as a meaningful numerical equation. The note discloses it, and the monotonicity theorem requires positive meshes.

The generalization proof for the `ruled` rows is direct algebra: the update expression is a total real function for any parameters; on nonzero meshes expansion of `(new−update)/dt` is the source residual, without Lipschitz, initial-data or CFL assumptions. For zero parameters the separately disclosed convention defines an extension only. Varying k does not enter any of these pointwise algebraic identities. This serves the shared stencil/monotonicity interface, not unrelated abstract generality.

## Vacuity, boundary cases and coverage

There are no hypotheses that can make the definition vacuous. For H=0 and θ=1/4 the update averages the four neighbors; θ>1/4 makes the center coefficient negative.
The positive-time restriction in applications is essential: at time zero the backward time nodes are outside the source grid. This is a complete definition of the advertised stencil, not a replacement for a convergence theorem. The duplicate equation label is already recorded as row 9 of `paper_registry/misprints/Tran2021.md`; it does not change the formula. The move into Spec is recorded in `docs/SPEC_CHANGES.md`, 10 December 2026.

Verdict: PASS — the definitions faithfully give the advertised algebraic stencils, with their total extensions explicitly delimited.

## Mechanical checks and scope

The bibliography key `tranHamiltonJacobiEquationsTheory2021` is present in `bibliography/mfgv10_nn.bib:16365`; citations were checked in the author LaTeX. No other system’s comparison was read. I ran the exact `coherence.disguised_theorems` routine used by `mfg.py coherence`, read-only on the existing production/challenge export: all 24 requested declarations were present, and it returned no warnings. The project definition closures were inspected: no argument-free Prop or hidden structure assumption occurs. I did not invoke full coherence, whose `ensure_current` may rebuild and write files; this is not a fresh build or full coherence pass.

No integrals or measure restrictions occur. The compact-support, L∞ duality, vector integration and L¹ weak compactness traps are inapplicable. Euclidean coordinates and pointwise inequalities are readable. No audit records, source, note, Lean or challenge files were changed.

Validation: `mfg.py audit-form` checks the verdict and binder-table form; this comparison is a fidelity audit, not a new compilation or kernel replay.

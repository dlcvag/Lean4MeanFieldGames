# Lax-Friedrichs-Scheme-2D-Monotone — codex fidelity comparison

## Source premises and quantifiers

Source inspected first: `literature/books/Tran2021/chapter3-HJ.tex` (author LaTeX; available in the main checkout). The premises below were written before opening the notes, Lean or challenges.

Source lines 1028–1040. H is globally Lipschitz on R², initial data bounded uniformly continuous and Lipschitz. dx,dy,dt>0; j,l integers,n natural. Ratios dt/dx,dt/dy fixed along refinements. Grid is (j dx,l dy,n dt). theta>0. Residual is forward time difference plus H of both centered slopes minus theta/dt times the sum of both second differences. Update has center coefficient 1-4theta and four neighbor coefficients theta, minus dt H. All grid values arbitrary. Sufficient CFL conditions are max((dt/dx)||H_x||∞/2,(dt/dy)||H_y||∞/2)<theta<1/4. Coordinate Lipschitz bounds control the corresponding slopes independently. The update is monotone in all five old values and residuals reverse order at contact at a new node.

## Binder inventory

Each declaration has its own rows; repeated names in different declarations have their own scope. These are ordinary predicates and functions, not project-defined structure bundles. Predicate quantifiers are expanded below.

### `laxFriedrichs2D_eq_zero_iff`

`lean/NumericsBase/Schemes/SchemeExamples.lean:272`.

| Binder or hypothesis | Classification |
|---|---|
| `H` : `ℝ → ℝ → ℝ` | source |
| `Δx` : `ℝ` | source |
| `Δy` : `ℝ` | source |
| `Δt` : `ℝ` | source |
| `θ` : `ℝ` | source |
| `uLeft` : `ℝ` | source |
| `uRight` : `ℝ` | source |
| `uDown` : `ℝ` | source |
| `uUp` : `ℝ` | source |
| `uCurr` : `ℝ` | source |
| `uNext` : `ℝ` | source |
| `hΔx` : `Δx ≠ 0` | source |
| `hΔy` : `Δy ≠ 0` | source |
| `hΔt` : `Δt ≠ 0` | source |

### `laxFriedrichs2DUpdate_mono`

`lean/NumericsBase/Schemes/SchemeExamples.lean:308`.

| Binder or hypothesis | Classification |
|---|---|
| `H` : `ℝ → ℝ → ℝ` | source |
| `Lx` : `NNReal` | standing |
| `Ly` : `NNReal` | standing |
| `Δx` : `ℝ` | source |
| `Δy` : `ℝ` | source |
| `Δt` : `ℝ` | source |
| `θ` : `ℝ` | source |
| `uLeft₁` : `ℝ` | source |
| `uLeft₂` : `ℝ` | source |
| `uRight₁` : `ℝ` | source |
| `uRight₂` : `ℝ` | source |
| `uDown₁` : `ℝ` | source |
| `uDown₂` : `ℝ` | source |
| `uUp₁` : `ℝ` | source |
| `uUp₂` : `ℝ` | source |
| `uCurr₁` : `ℝ` | source |
| `uCurr₂` : `ℝ` | source |
| `hHx` : `∀ q, LipschitzWith Lx (fun p => H p q)` | standing |
| `hHy` : `∀ p, LipschitzWith Ly (fun q => H p q)` | standing |
| `hΔx` : `0 < Δx` | source |
| `hΔy` : `0 < Δy` | source |
| `hΔt` : `0 < Δt` | source |
| `hθ_x` : `((Δt / Δx) / 2) * (Lx : ℝ) ≤ θ` | ruled (plan.md section 14; algebraic extension proved below) |
| `hθ_y` : `((Δt / Δy) / 2) * (Ly : ℝ) ≤ θ` | ruled (plan.md section 14; algebraic extension proved below) |
| `hθ_hi` : `θ ≤ 1 / 4` | ruled (plan.md section 14; algebraic extension proved below) |
| `hLeft` : `uLeft₁ ≤ uLeft₂` | source |
| `hRight` : `uRight₁ ≤ uRight₂` | source |
| `hDown` : `uDown₁ ≤ uDown₂` | source |
| `hUp` : `uUp₁ ≤ uUp₂` | source |
| `hCurr` : `uCurr₁ ≤ uCurr₂` | source |

### `laxFriedrichs2DOperator_isMonotoneScheme`

`lean/NumericsBase/Schemes/SchemeExamples.lean:421`.

| Binder or hypothesis | Classification |
|---|---|
| `H` : `ℝ → ℝ → ℝ` | source |
| `Lx` : `NNReal` | standing |
| `Ly` : `NNReal` | standing |
| `Δx` : `ℕ → ℝ` | source |
| `Δy` : `ℕ → ℝ` | source |
| `Δt` : `ℕ → ℝ` | source |
| `θ` : `ℝ` | source |
| `hHx` : `∀ q, LipschitzWith Lx (fun p => H p q)` | standing |
| `hHy` : `∀ p, LipschitzWith Ly (fun q => H p q)` | standing |
| `hΔx` : `∀ k, 0 < Δx k` | source |
| `hΔy` : `∀ k, 0 < Δy k` | source |
| `hΔt` : `∀ k, 0 < Δt k` | source |
| `hθ_x` : `∀ k, ((Δt k / Δx k) / 2) * (Lx : ℝ) ≤ θ` | ruled (plan.md section 14; algebraic extension proved below) |
| `hθ_y` : `∀ k, ((Δt k / Δy k) / 2) * (Ly : ℝ) ≤ θ` | ruled (plan.md section 14; algebraic extension proved below) |
| `hθ_hi` : `θ ≤ 1 / 4` | ruled (plan.md section 14; algebraic extension proved below) |

### Expanded `IsMonotoneScheme` conclusion

| Binder or hypothesis | Classification |
|---|---|
| k: arbitrary mesh index | source |
| u: first arbitrary ambient grid-value extension | typing |
| v: second arbitrary ambient grid-value extension | typing |
| x: contact point | source |
| x ∈ X k ∩ U | source |
| u x = v x | source |
| y: arbitrary comparison grid node | source |
| y ∈ X k | source |
| v y ≤ u y on every grid node | source |

The substituted domain is positive time; the grid and update parameters are precisely the preceding mesh, speed/Hamiltonian, theta and value binders. Grid membership introduces integer j and l and natural m, with one coordinate equality per spatial/time coordinate (all `source`). No extra assumptions are concealed by the operator definitions.

| Binder or hypothesis | Classification |
|---|---|
| q: every frozen second coordinate (2D hHx only) | source |
| p: every frozen first coordinate (2D hHy only) | source |
| two arbitrary arguments in each Lipschitz inequality | standing |
| distance between H values bounded by L times argument distance | standing |

## Source against note; note against Lean and challenge

The advertised scope is explicitly monotonicity and algebra. The source also discusses density, locality and consistency; the note expressly says those are not formalized here. This is a genuine monotonicity result of the example, including the full operator predicate, not merely a coefficient lemma presented as convergence. No existence, stability bound or convergence of numerical solutions is claimed.

The signatures in `Challenges/NumericsBase/Schemes/SchemeExamples.lean` agree with the corresponding solution signatures and the note's claims. The challenge imports only Mathlib and the two specification modules, not the solution. The algebraic equivalence assumes all relevant meshes nonzero; the update and operator monotonicity assume positive meshes. The Lipschitz constants are nonnegative reals. The Hamiltonian is curried in Lean; separate coordinate Lipschitz constants are uniform over the other coordinate.

Source conventions are preserved: the spatial index runs through all integers and time through naturals; positivity of the evaluation time forces the time index to be at least one. The backward stencil then lies in the grid. Equality at the new value and order of all old values give the residual inequality in the required reversed direction after dividing by positive dt. This proves `IsMonotoneScheme`, not monotonicity of the residual in all inputs.

## Independent proof of the generalization and constants

Raise one neighbor by d≥0. Its explicit contribution increases by θd; the Hamiltonian contribution can decrease by at most dt L d/(2 dx) (or dt Ly d/(2 dy) for a y-neighbor). CFL bounds this loss by θd. Raising the center increases the update by (1−4θ)d≥0. Change the neighbors one at a time and telescope. This proof permits equality at both CFL endpoints, including θ=0 when the Hamiltonian is constant. Multiplication by dt and cancellation using the nonzero spatial meshes proves the algebraic residual equivalence.

Every assertion holds for each mesh separately, so fixed mesh ratios and mesh convergence are unnecessary for these conclusions. These elementary endpoint/algebraic extensions in concrete Euclidean settings are covered by plan.md section 14; the proof above justifies the `ruled` rows. For a Lipschitz Hamiltonian, the essential derivative bounds in the source give global (coordinatewise in 2D) Lipschitz constants: restrict to lines, integrate the a.e. derivative bound, and extend exceptional lines by continuity. Conversely each coordinate Lipschitz constant bounds that partial derivative wherever it exists. Thus using LipschitzWith neither imposes classical differentiability nor loses nonsmooth Hamiltonians.

There are no existential constants or witnesses in the conclusion. Speed/Hamiltonian, the supplied Lipschitz bounds, θ and mesh are fixed before arbitrary old values; none may be chosen after the ordered pair of inputs. In the operator theorem those same bounds and θ work for every k. The universal grid node and function quantifiers are retained. This matches the source's parameter dependence.

## Definitions, vacuity and traps

The underlying update is exactly the source formula; its carrier is the concrete space-time grid represented by ambient functions. At positive-time nodes, it is independent of their off-grid representatives. No choice, integral or derivative is used in these conclusions. Positive/nonzero mesh hypotheses eliminate numerical zero-division artifacts in the claimed source regime. The Lipschitz bounds are actual distances, not a junk derivative norm.

A witness is H(p,q)=|p|−|q|, Lx=Ly=1, θ=1/4, dx_k=dy_k=1/(k+1), dt_k=dx_k/2. The index k=0 is harmless for these witnesses. Misprint row 9 in `paper_registry/misprints/Tran2021.md` is only the duplicated equation label.

Verdict: PASS — the full advertised monotonicity claims and algebraic identities match the source portion identified in the note; the valid endpoint extensions are justified above.

## Mechanical checks and scope

The bibliography key `tranHamiltonJacobiEquationsTheory2021` is present in `bibliography/mfgv10_nn.bib:16365`; citations were checked in the author LaTeX. No other system’s comparison was read. I ran the exact `coherence.disguised_theorems` routine used by `mfg.py coherence`, read-only on the existing production/challenge export: all 24 requested declarations were present, and it returned no warnings. The project definition closures were inspected: no argument-free Prop or hidden structure assumption occurs. I did not invoke full coherence, whose `ensure_current` may rebuild and write files; this is not a fresh build or full coherence pass.

No integrals or measure restrictions occur. The compact-support, L∞ duality, vector integration and L¹ weak compactness traps are inapplicable. Euclidean coordinates and pointwise inequalities are readable. No audit records, source, note, Lean or challenge files were changed.

Validation: `mfg.py audit-form` checks the verdict and binder-table form; this comparison is a fidelity audit, not a new compilation or kernel replay.

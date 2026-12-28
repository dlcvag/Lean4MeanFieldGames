# Upwind-Scheme-Monotone — codex fidelity comparison

## Source premises and quantifiers

Source inspected first: `literature/books/Tran2021/chapter3-HJ.tex` (author LaTeX; available in the main checkout). The premises below were written before opening the notes, Lean or challenges.

Source lines 927–952. At each mesh level choose positive dx, dt; spatial index j is an integer and time index n is a natural number. c>0; initial data are bounded uniformly continuous C¹ functions. Grid nodes are (j dx,n dt). For arbitrary grid values, the residual is (U_j^{n+1}-U_j^n)/dt+c(U_j^n-U_{j-1}^n)/dx; its zero equation is the update (1-c dt/dx)U_j^n+(c dt/dx)U_{j-1}^n. Initial data and mesh convergence belong to solving the PDE, not to defining this stencil. Monotonicity holds under c dt/dx≤1; update weights are nonnegative and sum to one. At every interior node touching from above reverses the residual inequality. The same residual equals centered transport minus numerical viscosity c dx/2 times the second difference divided by dx². No constant or witness in these conclusions is chosen.

## Binder inventory

Each declaration has its own rows; repeated names in different declarations have their own scope. These are ordinary predicates and functions, not project-defined structure bundles. Predicate quantifiers are expanded below.

### `upwind_eq_zero_iff`

`lean/NumericsBase/Schemes/SchemeExamples.lean:95`.

| Binder or hypothesis | Classification |
|---|---|
| `c` : `ℝ` | source |
| `Δx` : `ℝ` | source |
| `Δt` : `ℝ` | source |
| `uPrev` : `ℝ` | source |
| `uCurr` : `ℝ` | source |
| `uNext` : `ℝ` | source |
| `hΔt` : `Δt ≠ 0` | source |

### `upwindUpdate_convex_weights`

`lean/NumericsBase/Schemes/SchemeExamples.lean:116`.

| Binder or hypothesis | Classification |
|---|---|
| `c` : `ℝ` | source |
| `Δx` : `ℝ` | source |
| `Δt` : `ℝ` | source |
| `hc` : `0 ≤ c` | ruled (plan.md section 14; algebraic extension proved below) |
| `hΔx` : `0 < Δx` | source |
| `hΔt` : `0 < Δt` | source |
| `hcfl` : `c * (Δt / Δx) ≤ 1` | source |

### `upwindUpdate_mono`

`lean/NumericsBase/Schemes/SchemeExamples.lean:125`.

| Binder or hypothesis | Classification |
|---|---|
| `c` : `ℝ` | source |
| `Δx` : `ℝ` | source |
| `Δt` : `ℝ` | source |
| `uPrev₁` : `ℝ` | source |
| `uPrev₂` : `ℝ` | source |
| `uCurr₁` : `ℝ` | source |
| `uCurr₂` : `ℝ` | source |
| `hc` : `0 ≤ c` | ruled (plan.md section 14; algebraic extension proved below) |
| `hΔx` : `0 < Δx` | source |
| `hΔt` : `0 < Δt` | source |
| `hcfl` : `c * (Δt / Δx) ≤ 1` | source |
| `hPrev` : `uPrev₁ ≤ uPrev₂` | source |
| `hCurr` : `uCurr₁ ≤ uCurr₂` | source |

### `upwind_eq_centered_sub_viscosity`

`lean/NumericsBase/Schemes/SchemeExamples.lean:135`.

| Binder or hypothesis | Classification |
|---|---|
| `c` : `ℝ` | source |
| `Δx` : `ℝ` | source |
| `Δt` : `ℝ` | source |
| `uPrev` : `ℝ` | source |
| `uCurr` : `ℝ` | source |
| `uRight` : `ℝ` | source |
| `uNext` : `ℝ` | source |
| `hΔx` : `Δx ≠ 0` | source |

### `upwindOperator_isMonotoneScheme`

`lean/NumericsBase/Schemes/SchemeExamples.lean:145`.

| Binder or hypothesis | Classification |
|---|---|
| `c` : `ℝ` | source |
| `Δx` : `ℕ → ℝ` | source |
| `Δt` : `ℕ → ℝ` | source |
| `hc` : `0 ≤ c` | ruled (plan.md section 14; algebraic extension proved below) |
| `hΔx` : `∀ k, 0 < Δx k` | source |
| `hΔt` : `∀ k, 0 < Δt k` | source |
| `hcfl` : `∀ k, c * (Δt k / Δx k) ≤ 1` | source |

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

The substituted domain is positive time; the grid and update parameters are precisely the preceding mesh, speed/Hamiltonian, theta and value binders. Grid membership introduces integer j and natural m, with one coordinate equality per spatial/time coordinate (all `source`). No extra assumptions are concealed by the operator definitions.

## Source against note; note against Lean and challenge

The advertised scope is explicitly monotonicity and algebra. The source also discusses density, locality and consistency; the note expressly says those are not formalized here. This is a genuine monotonicity result of the example, including the full operator predicate, not merely a coefficient lemma presented as convergence. No existence, stability bound or convergence of numerical solutions is claimed.

The signatures in `Challenges/NumericsBase/Schemes/SchemeExamples.lean` agree with the corresponding solution signatures and the note's claims. The challenge imports only Mathlib and the two specification modules, not the solution. The note places both nonzero-mesh assumptions on its algebraic displays, whereas Lean needs only dt≠0 for the zero-residual equivalence and only dx≠0 for the viscosity identity. Its Fidelity section expressly documents the stronger Lean identities: at dx=0 both sides of the first reduce to new=center; at dt=0 the identical time term cancels in the second. Thus the extra Lean cases do not masquerade as meaningful source schemes.

Source conventions are preserved: the spatial index runs through all integers and time through naturals; positivity of the evaluation time forces the time index to be at least one. The backward stencil then lies in the grid. Equality at the new value and order of all old values give the residual inequality in the required reversed direction after dividing by positive dt. This proves `IsMonotoneScheme`, not monotonicity of the residual in all inputs.

## Independent proof of the generalization and constants

Set a=c dt/dx. Positivity and CFL give 0≤a≤1. The update difference is (1−a)(C₂−C₁)+a(P₂−P₁)≥0. At c=0 it simply returns the center, so adding that endpoint is valid. Multiplication by nonzero dt proves the zero-residual equivalence. Expanding the centered slope minus (c dx/2) times the second difference cancels the right value and yields c(C−P)/dx.

Every assertion holds for each mesh separately, so fixed mesh ratios and mesh convergence are unnecessary for these conclusions. These elementary endpoint/algebraic extensions in concrete Euclidean settings are covered by plan.md section 14; the proof above justifies the `ruled` rows. The source c>0 implies the weak speed assumption.

There are no existential constants or witnesses in the conclusion. Speed/Hamiltonian, the supplied Lipschitz bounds, θ and mesh are fixed before arbitrary old values; none may be chosen after the ordered pair of inputs. In the operator theorem those same bounds and θ work for every k. The universal grid node and function quantifiers are retained. This matches the source's parameter dependence.

## Definitions, vacuity and traps

The underlying update is exactly the source formula; its carrier is the concrete space-time grid represented by ambient functions. At positive-time nodes, it is independent of their off-grid representatives. No choice, integral or derivative is used in these conclusions. Positive/nonzero mesh hypotheses eliminate numerical zero-division artifacts in the claimed source regime. The Lipschitz bounds are actual distances, not a junk derivative norm.

A witness is c=1, dx_k=dt_k=1/(k+1), at the CFL equality endpoint; all grids are nonempty and include positive-time nodes. Outside CFL take dx=dt=1,c=2, hold the left value fixed and raise the center: the update decreases. The index k=0 is harmless for these witnesses. No relevant source misprint was found.

Verdict: PASS — the full advertised monotonicity claims and algebraic identities match the source portion identified in the note; the valid endpoint extensions are justified above.

## Mechanical checks and scope

The bibliography key `tranHamiltonJacobiEquationsTheory2021` is present in `bibliography/mfgv10_nn.bib:16365`; citations were checked in the author LaTeX. No other system’s comparison was read. I ran the exact `coherence.disguised_theorems` routine used by `mfg.py coherence`, read-only on the existing production/challenge export: all 24 requested declarations were present, and it returned no warnings. The project definition closures were inspected: no argument-free Prop or hidden structure assumption occurs. I did not invoke full coherence, whose `ensure_current` may rebuild and write files; this is not a fresh build or full coherence pass.

No integrals or measure restrictions occur. The compact-support, L∞ duality, vector integration and L¹ weak compactness traps are inapplicable. Euclidean coordinates and pointwise inequalities are readable. No audit records, source, note, Lean or challenge files were changed.

Validation: `mfg.py audit-form` checks the verdict and binder-table form; this comparison is a fidelity audit, not a new compilation or kernel replay.

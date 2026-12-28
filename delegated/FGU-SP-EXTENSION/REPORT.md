# FGU-SP-EXTENSION report

Date: 2026-11-12
Branch: `work/FGU-SP-EXTENSION` (verified before reading the task).
Agent: codex

## Outcome

All ten requested items are proved. The packet adds one mathematical definition, `Hfin`, and 24 public theorems across the three allowed Lean modules. `PROPOSAL.md` gives the readable statements and their exact Lean signatures. There are no admitted proofs or added assumptions on the challenge. The challenge, its definitions, the earlier simple-power modules, and all other source files remain unchanged.

## Results

| Task item | Declarations | Result |
|---|---|---|
| 1 | `momentum_derivative_monotone`, `hamiltonian_convex`, `hamiltonian_supporting` | Monotonicity of the momentum derivative, convexity, and the supporting-hyperplane inequality at every positive density. |
| 2 | `hamiltonian_antitone` | Antitonicity in positive density, simultaneously for every momentum. |
| 3 | `Hfin`, `hamiltonian_bddAbove`, `tendsto_hamiltonian_zero` | The positive-density supremum is finite and is the right limit at zero. |
| 4 | `hext_eq_coe_Hfin` | The challenge's `Hext` is the coercion of `Hfin`, for every momentum and every real density. |
| 5 | `hamiltonian_fin_abs`, `hamiltonian_fin_lower` | Both polynomial bounds hold at all nonnegative densities. At zero they give exactly the requested bounds with `C₁ = (3*d+1)*hpow.C`. |
| 6 | `aestronglyMeasurable_Hfin` | The finite extension composed with almost everywhere strongly measurable fields is almost everywhere strongly measurable. |
| 7 | `memLp_Hfin`, `memLp_JsimpleExt`, `memLp_JsimpleExt_component`, `integrable_Hfin_mul`, `integrable_JsimpleExt_dotProduct` | The dual density and gradient exponents, and integrability of both nonlinear test-pair products. |
| 8 | `tendsto_flux_zero`, `monotone_boundary` | The flux vanishes in the limit at zero; Lasry–Lions monotonicity extends to the closed half-space. |
| 9 | `continuousOn_JsimpleExt` | Joint continuity of the canonical flux on nonnegative densities. |
| 10 | `hamiltonian_fin_convex`, `continuous_Hfin_momentum`, `continuousOn_Hfin` | Convexity and momentum continuity of every finite-extension slice, and full joint continuity on nonnegative densities. |

`Hfin_of_pos`, `Hfin_of_nonpos`, and `hamiltonian_fin_antitone` supply the supporting API. Each pointwise conclusion places the almost-everywhere quantifier outside all momentum and density quantifiers, so the exceptional set does not depend on those parameters. Finite intersections combine the conclusions when needed.

## Definition and proof details

`Hfin H x p m` is `H x p m` when `m > 0`, and `sSup (H x p '' Ioi 0)` otherwise. The real supremum is total outside the good set. Under the hypotheses, its defining set is nonempty (take density 1) and bounded above: use the growth estimate for densities at most 1, and antitonicity to compare larger densities to 1. This proves a genuine finite limit; it does not assume anything about the original Hamiltonian at nonpositive densities.

The `Hext` bridge constructs a finite limit witness before applying `Classical.epsilon_spec`, then uses uniqueness of limits in `WithTop ℝ`. The right-neighborhood filter at zero in ℝ is nontrivial. The growth bounds at zero follow by passing the existing positive-density inequalities to that limit.

For measurability, replace each nonpositive density by `1/(n+1)` and retain each positive density. The resulting measurable Hamiltonian compositions converge almost everywhere to `Hfin`. This measurability statement needs no density sign assumption. For the extended flux, replace nonpositive densities by 1, use the previous positive-density integrability theorem, and restrict to the positive-density set by an indicator. The flux integrability statements likewise need no density sign assumption, since the canonical flux is zero otherwise.

The boundary monotonicity proof shifts both densities by the same positive ε. Their difference is unchanged. As ε tends to zero, the Hamiltonian converges to its finite extension and the flux converges to its canonical extension; closedness of the real order preserves the inequality.

Item 10 is complete without Dini's theorem. Passing convexity inequalities to the boundary limit shows that the finite boundary slice is convex, hence continuous on the finite-dimensional momentum space. For joint continuity at `(p₀,0)`, antitonicity gives

`Hfin H x p t ≤ Hfin H x p m ≤ Hfin H x p 0` whenever `0 ≤ m ≤ t` and `t > 0`.

For any strict lower bound at `(p₀,0)`, choose a fixed positive `t` using the right limit, then use continuity of that momentum slice. The upper bound comes from the continuous boundary slice. Mathlib's order characterization of convergence closes the argument. No statement was found false and no hypothesis was strengthened.

## Reused results

- Mathlib: `Monotone.convexOn_univ_of_deriv` on affine lines and `ConvexOn.le_slope_of_hasDerivAt` for the supporting inequality.
- Mathlib: `AntitoneOn.tendsto_nhdsGT`, `le_csSup`, `WithTop.continuous_coe`, and `tendsto_nhds_unique` for the finite boundary value and bridge.
- Mathlib: `le_of_tendsto_of_tendsto`, `squeeze_zero_norm'`, and continuity of real powers for boundary estimates and flux limits.
- Mathlib: `aestronglyMeasurable_of_tendsto_ae`, measurable piecewise functions, `MemLp.piecewise`, `MemLp.indicator`, and Hölder pairing.
- Mathlib: `ConvexOn.continuousOn` and `tendsto_order` for joint Hamiltonian continuity.
- Existing project code: the simple-power growth, measurability, positive-density flux integrability, exponent identities, and `AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth`.

No upstream code was copied or ported. Only the permitted definition was added; the finite-measure instance and affine-line lemma are internal proof support.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- Direct Lean compilation of all three new modules: passed.
- `lake build` in `examples/FerreiraGomesUcer2025`: passed (9059 jobs).
- `python3 tools/mfg.py check`: passed (exit 0). Kernel replay checked 3263 declarations in 127 modules; the axiom check checked 3263 declarations; coherence reported 246 notes and 0 problems. Both book PDFs were generated. The existing informational notice about 184 upstream declarations without notes remains.
- Source review: all new Lean lines are at most 100 columns, all three modules are below 1000 lines, no forbidden proof escapes, and no trailing whitespace.
- Independent helper review found no missing positivity hypotheses, uncontrolled supremum or epsilon defaults, or vacuous integrability claims.

The Lake build reports the repository's existing module-system warning for ordinary `import Mathlib`, including in the new modules, and existing unused-variable warnings in `GrowthExponents.lean`. There are no proof errors.

## Remaining work and uncertainty

No requested result remains unproved, including item 10. This packet does not prove the paper's existence theorem or create challenges, notes, or formal review records. No substantive mathematical uncertainty was identified. The exceptional sets and default values outside them are explicit in the statements and definition.

## Scope and commit

The final diff contains only the five allowed deliverable paths. The required `mfg.py check` automatically refreshed three unrelated BV notes and their ledger rows from claimed/in-progress to lease-lapsed/queued. Those generated changes were verified and restored byte-for-byte from the initial HEAD, preserving the task scope. Git restoration also encountered the `.git/index.lock` restriction, so the original contents were read with `git show` and restored without writing `.git`. No push or landing was attempted. No repository material was found asking for action outside the delegated task.

The work is uncommitted. Staging the five allowed files failed with:

```text
fatal: Unable to create .../.git/index.lock: Operation not permitted
```

The sandbox makes `.git` read-only. No commit or push was made; the finished files remain available on `work/FGU-SP-EXTENSION`.

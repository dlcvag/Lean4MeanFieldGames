# Report: `HEAT-CAUCHY-CONTRACT`

## Summary

Created all five vault notes under `vault/PDEBase/Parabolic/` for the proved declarations and new definitions in `lean/PDEBase/Parabolic/HeatCauchy.lean` and `lean/PDEBase/Parabolic/HeatDuhamel.lean`. No challenge files were created because every theorem in both modules depends in its signature on at least one project definition living outside `Spec/` and `Interface/` (and empty challenge files are forbidden). Zero files under `lean/` were modified.

## Vault notes written

All five note names listed in `packet.toml` matched proved declarations or new definitions in the two modules:

1. `vault/PDEBase/Parabolic/Heat-Kernel-Smoothness-And-PDE.md` (`type: "theorem"`, no `challenge`)
   - `lean`: `PDEBase.Parabolic.heatKernel_pos`, `PDEBase.Parabolic.heatKernel_nonneg`, `PDEBase.Parabolic.integrable_heatKernel`, `PDEBase.Parabolic.heatKernel_contDiffOn`, `PDEBase.Parabolic.heatKernel_heat_eq`
2. `vault/PDEBase/Parabolic/Heat-Cauchy-Convolution.md` (`type: "definition"`, no `challenge`)
   - `lean`: `PDEBase.Parabolic.heatCauchy`
3. `vault/PDEBase/Parabolic/Heat-Cauchy-Initial-Value-Problem.md` (`type: "theorem"`, no `challenge`)
   - `lean`: `PDEBase.Parabolic.heatCauchy_integrable`, `PDEBase.Parabolic.heatCauchy_contDiffOn`, `PDEBase.Parabolic.heatCauchy_heat_eq`, `PDEBase.Parabolic.heatCauchy_tendsto`, `PDEBase.Parabolic.heatCauchy_initial_value_problem`
4. `vault/PDEBase/Parabolic/Heat-Duhamel-Formula.md` (`type: "definition"`, no `challenge`)
   - `lean`: `PDEBase.Parabolic.heatDuhamel`
5. `vault/PDEBase/Parabolic/Heat-Duhamel-Nonhomogeneous-Problem.md` (`type: "theorem"`, no `challenge`)
   - `lean`: `PDEBase.Parabolic.heatDuhamel_nonhomogeneous_problem`

All notes cite the canonical bibliography key `evansPartialDifferentialEquations2010`, have `authored_by: ["antigravity"]`, omit `task` and `challenge`, and link to `[[Heat-Cauchy-Convolution]]` and `[[Heat-Duhamel-Formula]]` where used.

## Unmatched note names and unmatched headline declarations

- **Unmatched note names:** None. All five names in `allowed_paths` matched declarations in `HeatCauchy.lean` and `HeatDuhamel.lean`.
- **Unmatched headline declarations:** None. Every non-private declaration in `HeatCauchy.lean` (11 declarations) and `HeatDuhamel.lean` (2 declarations) is covered by the five notes above.

## Challenges left out and blocking definitions

Neither `Challenges/PDEBase/Parabolic/HeatCauchy.{lean,json}` nor `Challenges/PDEBase/Parabolic/HeatDuhamel.{lean,json}` was created, because challenge files may import only `Mathlib`, `Spec/`, and `Interface/`, and every theorem in both modules uses at least one project definition located outside `Spec/` and `Interface/`:

- `PDEBase.Parabolic.heatKernel` — defined in `lean/PDEBase/Parabolic/HeatKernel.lean` (outside `Spec/` and `Interface/`; also has no vault note yet). Blocks: `heatKernel_pos`, `heatKernel_nonneg`, `integrable_heatKernel`, `heatKernel_contDiffOn`, `heatKernel_heat_eq`, `heatCauchy_integrable`, `heatCauchy_initial_value_problem`, and `heatDuhamel_nonhomogeneous_problem`.
- `PDEBase.Parabolic.heatCauchy` — defined in `lean/PDEBase/Parabolic/HeatCauchy.lean` (outside `Spec/` and `Interface/`). Blocks: `heatCauchy_contDiffOn`, `heatCauchy_heat_eq`, `heatCauchy_tendsto`, and `heatCauchy_initial_value_problem`.
- `PDEBase.Parabolic.heatDuhamel` — defined in `lean/PDEBase/Parabolic/HeatDuhamel.lean` (outside `Spec/` and `Interface/`). Blocks: `heatDuhamel_nonhomogeneous_problem`.

No definitions were moved or copied, and no empty challenge files were created. Once `heatKernel`, `heatCauchy`, and `heatDuhamel` are placed in `PDEBase.Spec.Parabolic.*` (with a `docs/SPEC_CHANGES.md` entry), both challenge pairs can be added and linked in the three theorem notes.

## Challenge builds and validation

- **Lean challenge builds run:** None (no challenge files were created).
- **Python validation run:** Read-only check using `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`) passed with zero errors across all five notes (`problems=[]`, `bad_sources=[]`, `bad_links=[]`).

## Vacuity and fidelity audit

No vacuous, false, or materially misformalized statements were found. Specifically:

- **Dimension `n = 0`:** All statements hold for arbitrary `n : ℕ` (Evans implicitly assumes $n \ge 1$). At `n = 0`, `EuclideanSpace ℝ (Fin 0)` is a singleton with `volume = 1`, `heatKernel 0 x t = 1`, and the empty Laplacian sum is `0`, so all conclusions remain genuinely true and non-vacuous.
- **Bounded continuous initial data (`HeatCauchy.lean`):** `(hg : Continuous g) (hgb : MemLp g ⊤ volume)` is non-vacuous and equivalent to global pointwise boundedness on $\mathbb{R}^n$ because nonempty open sets have positive Lebesgue measure.
- **No `∫ = 0` fallbacks:** Both `heatCauchy_initial_value_problem` (and `heatCauchy_integrable`) and `heatDuhamel_nonhomogeneous_problem` explicitly prove integrability of all spatial convolutions and (for Duhamel) interval integrability on $[0, t]$, preventing Mathlib's `∫ = 0` junk value for $t > 0$.
- **No `fderiv = 0` / `deriv = 0` fallbacks:** `heatKernel_contDiffOn` and `heatCauchy_contDiffOn` prove `ContDiffOn ℝ (⊤ : ℕ∞)` ($C^\infty$, not real analyticity) on the open half-space $\{p \mid 0 < p.2\}$, and `heatDuhamel_nonhomogeneous_problem` proves full $C^2_1$ regularity on $\{p \mid 0 < p.2\}$. Hence all `deriv` and `fderiv ℝ (fderiv ℝ ...)` expressions in the PDE identities are genuine classical derivatives.
- **Boundary at `t = 0` in `HeatDuhamel.lean`:** The forcing hypothesis uses `derivWithin (fun s => f p.1 s) (Ici 0) p.2` (genuine right-hand derivative at $t = 0$ via `UniqueDiffOn ℝ (Ici 0)`) and compact support of `{p | 0 ≤ p.2 ∧ f p.1 p.2 ≠ 0}` (independent of junk values for $t < 0$, and allowing $f(\cdot, 0) \neq 0$, matching Evans §2.3.1, Theorem 2, p. 50).
- **Non-trivial initial-value limit filters:** `𝓝[{p | 0 < p.2}] (x₀, 0)` is `NeBot` since $(x_0, 0) \in \overline{\{p \mid 0 < p.2\}}$, so the initial-value limits in both theorems are non-vacuous.

## Open points / uncertainties

- `PDEBase.Parabolic.heatKernel` (from `HeatKernel.lean`) does not yet have a vault note, so the five notes write out $\Phi(z, t)$ explicitly without a `[[...]]` link for `heatKernel`. Once a note for `heatKernel` is added, links to it should be added to the statements of these five notes.
- Moving `heatKernel`, `heatCauchy`, and `heatDuhamel` into `PDEBase.Spec.Parabolic.*` is needed before challenges can be attached to `HeatCauchy` and `HeatDuhamel`.

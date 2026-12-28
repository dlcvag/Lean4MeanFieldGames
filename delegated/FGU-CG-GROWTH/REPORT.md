# FGU-CG-GROWTH report

Date: 2026-11-12. Branch: `work/FGU-CG-GROWTH`.

## Scope and statements

The initial branch check passed and the initial working tree was clean. Only the
five authorized files are added. `PROPOSAL.md` records readable statements
and the exact Lean signatures, in namespace
`Papers.FerreiraGomesUcer2025.Congestion`. No challenge, specification, existing
module, note, ledger, dependency pin, or bibliography entry is changed.

The packet contains 22 public theorems covering all ten requested items:

| Task item | Declarations |
|---|---|
| 1. Hierarchy | `congestion_hierarchy_inequality`, `hamiltonian_hierarchy` |
| 2. Upper bound and scalar estimates | `momentumExponent_gt_one`, `congestion_young_exponent`, `congestion_cross_young`, `congestion_cross_young_parameter`, `reciprocal_young`, `hamiltonian_upper_unabsorbed`, `hamiltonian_upper` |
| 3. Lagrangian | `lagrangian_lower` |
| 4. Base point | `base_point_bounds` |
| 5. Flux growth | `flux_growth` |
| 6. Flux coercivity and zero density | `flux_lagrangian_lower`, `flux_zero_dot_nonneg` |
| 7. Measurability | `aestronglyMeasurable_flux` |
| 8. Exponents | `flux_mixed_exponent`, `flux_density_exponent` |
| 9. Flux integrability and pairing | `memLp_flux`, `memLp_flux_component`, `integrable_flux_dotProduct` |
| 10. Hamiltonian integrability | `reciprocal_weight_bound`, `memLp_hamiltonian` |

The hierarchy constant is explicitly
`max (C / 2 ^ (-β / (β + τ))) (C + 1 / C)`, so it depends only
on `C`, `β`, and `τ`. The scalar mixed Young bound has constant 4. Both
base-point bounds use `2 * C`. The flux growth bound uses the original `C`.
The upper-bound proof chooses constants from `d`, `C`, `α`, `β`, and `τ` only.

The upper bound uses the existing supporting-hyperplane inequality, which yields
`H(p,m) ≤ H(0,m) + DpH(p,m) ⬝ p` under the stated monotonicity assumption.
This replaces the suggested segment integration, with no extra hypothesis.
The sup-norm dot-product estimate supplies the dimension factor. Two Young
absorptions preserve a negative density term.

All pointwise statements quantify over all momenta and densities inside the
almost-everywhere quantifier. Consequently each uses one full-measure set
independent of those parameters; finite intersections give a common set for the
whole packet.

## Boundary and integrability details

When `τ = 1`, `1 + m ^ (1 - τ)` is 2, including at `m = 0`, because Lean's
real power satisfies `0 ^ 0 = 1`. When `τ < 1`, this factor is 1 at zero.
The flux need not vanish at zero. Its pairing with its momentum is nevertheless
nonnegative, proved by passing a positive-density lower estimate to the limit.

`flux_lagrangian_lower` includes zero density using `m * H x p m = 0` there.
It asserts neither continuity nor a finite limit for the raw Hamiltonian at zero.
Measurability uses positive-density approximation and the prescribed flux limit;
no new measurability assumption on `J` is imposed.

The flux integrability proof separates `τ = 1`, so it never treats a zero density
power as belonging to an invalid finite exponent. For `τ < 1` it applies Hölder
to the density and momentum powers. It proves vector-valued membership before
extracting components and integrating the finite dot-product sum.

The coefficient bound in item 10 is true as written:
`(1 / m + 1 / m ^ τ) * (m ^ τ + 1) ≤ 3 / c + 3` for `m ≥ c > 0`.
The proof splits at `m = 1`. The Hamiltonian is dominated by a constant times
the weighted momentum energy, the density power, and one. Every integrability
conclusion uses explicit measurable majorants and `MemLp`, not totalized integrals.

## Reuse

- `SimplePower.hamiltonian_supporting` from `Convexity.lean` supplies the supporting inequality.
- `SimplePower.abs_dotProduct_le` from `Growth.lean` handles the sup-norm geometry.
- `SimplePower.Integrability` supplies Hamiltonian and momentum-derivative
  measurability along fields, plus the cube's finite measure.
- `SimplePower.Exponents` supplies the gradient exponent range and Hölder conjugacy.
- Mathlib supplies weighted AM–GM, real powers, `MemLp.norm_rpow_div`, Hölder,
  limits of inequalities, and almost-everywhere measurability of limits.

The existing product space, cone, and representative declarations in `Space.lean`
are parameterized by `HypothesisPowerGrowth`; they are not needed for this packet's
statements about bare fields. No replacement spaces or representatives were introduced.

## Verification and remaining work

All requested mathematics is proved, with no omitted result or unresolved
mathematical obstruction in this packet. No `sorry` or prohibited proof escape
occurs in the new Lean files.

Validation completed successfully:

- `python3 tools/mfg.py doctor`: passed.
- `lake build` in `examples/FerreiraGomesUcer2025`: passed, 9,104 jobs.
- `LEAN4MFG_JOBS=1 python3 tools/mfg.py check` from the repository root: exit 0.
  Checker work was serialized; no two Lake commands were run at once.
- Kernel replay: 3,502 declarations in 139 modules, passed.
- Axiom check: 3,502 declarations, passed.
- Coherence: 246 notes, zero problems. Both generated books built successfully.
- All 22 public theorem signatures match `PROPOSAL.md` after whitespace
  normalization. Each new module is below 1,000 lines and all lines are at most
  100 columns.
- A separate read-only peer review found no substantive fidelity issue.

The check reported the existing advisory that 184 upstream declarations lack
notes. The new modules have only the repository's existing Mathlib module-header
warning, with no proof or tactic-linter errors. No files outside the five-file
packet differ from the initial checkout.

No mathematical correction to a requested statement was needed. No additional
hypothesis was added. No out-of-task instruction was acted upon. The full
congestion existence theorem is outside this packet.

Commit status: left uncommitted on `work/FGU-CG-GROWTH`. The requested staging
attempt failed because the sandbox cannot create `.git/index.lock` (`Operation
not permitted`). No commit was created and nothing was pushed. The intended
commit message is `feat(fgu): prove congestion growth and integrability`, with
trailer `Agent: codex`.

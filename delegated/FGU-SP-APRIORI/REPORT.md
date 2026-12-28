# FGU-SP-APRIORI report

Date: 2026-11-12. Agent: codex.
Branch verified before any other repository action: `work/FGU-SP-APRIORI`.

## Result

Implemented `SimplePower/Apriori.lean`. All 12 proposed public results are proved,
with no `sorry`, extra axiom, or change to the challenge or existing modules.
`PROPOSAL.md` records their readable statements and exact Lean signatures, plus
the private norm helpers.

The main theorem `uniform_estimates` proves both

```text
‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀
‖w‖ ≤ C₀.
```

Its quantifiers choose `C₀` after `d, C, α, β, R`, and before `H, DpH, hmon,
hpow, V, hV, ε, w`. The growth parameters must equal `C, α, β`, and the
potential's dual-density norm is at most `R`. Thus the dependence is formally
restricted to the requested numerical data. The theorem includes all `ε ≥ 0`
and all dimensions, including zero.

The other public results prove:

- Higher-power absorption and scalar density/mean closure.
- The lower and upper mean bounds from the energy identity and HJB inequality.
- The pointwise sup-norm gradient bound and each coordinate's Lp bound.
- Poincaré estimates for the value and full Sobolev norms, with the explicit
  factor `d²` relating the sum of coordinate norms to their maximum.
- A fixed-data uniform bound.
- Boundedness of every reciprocal-parameter solution sequence, and existence
  of such a bounded sequence using `exists_regularized_vi_sequence`.

## Proof choices and fidelity

The proof follows the supplied argument's dependency order. It reuses
`lagrangian_lower`, `energy_identity_of_vi`, `hjb_inequality_of_vi`,
`hamiltonian_fin_lower`, and `TorusPoincare.poincare`.

Hölder first gives the explicit lower mean estimate
`t^(β+1)/C - (C + ‖V‖) * t ≤ mean(u)`. The upper estimate is
`mean(u) ≤ ‖V‖ + C * (t^β + 1)`. Combined lower-power absorption, using
`max β 1 < β+1`, implements the two Young-inequality absorptions together.

For the gradient, taking the `β̄'` norm and applying Minkowski gives a bound
for each coordinate norm raised to `α`. Poincaré closes this as
`G^α ≤ c * (G + 1)`, where `G` is the maximum coordinate norm. Absorbing with
`α > 1` is equivalent to the paper's `γ̄ > β̄'` argument. This avoids expanding
powers of sums under integrals and preserves the requested norm and exponents.

All inequality uses of cube integrals and real-valued Lp norms have explicit
integrability or `MemLp` evidence. Zero density is covered by the finite
Hamiltonian extension. No extra regularity, positivity of density, upper bound
on `ε`, or normalization of the value function is assumed.

## Validation

- Targeted `lake build Papers.FerreiraGomesUcer2025.SimplePower.Apriori`: passed.
- Full `lake build` in `examples/FerreiraGomesUcer2025`: passed (9098 jobs).
- A separate agent reviewed mathematical fidelity and checked that all 12
  public signatures match the proposal exactly; no issues found.
- Repository-wide `python3 tools/mfg.py check`: passed, exit code 0.
  Kernel replay verified 3,418 declarations in 134 modules (30 seconds); the
  axiom check verified 3,418 declarations. All 55 recorded challenge/refutation
  checks passed. Coherence reported 246 notes and zero problems. Both book
  PDFs were generated successfully.

The new module is 505 lines, with maximum line length 92. The only compiler warning
in the new module is the existing project-wide warning about importing
module-system Mathlib from a file without a `module` header.
The full check also reported the existing informational backlog of 184 upstream
declarations without notes; it did not fail the check. No tracked file outside
the packet changed during generation.

## Remaining work and uncertainty

No mathematical result requested by this packet is left unproved. This packet
does not prove the paper's final existence theorem or its later limit passage.
No mathematical obstruction or false task statement was found. The local
review is not a recorded cross-family project audit.

Only the three authorized source/documentation paths are changed. The branch
remains `work/FGU-SP-APRIORI`. The local staging attempt failed with
`Unable to create .../.git/index.lock: Operation not permitted`, because the
sandbox makes `.git` read-only. All three files are therefore left uncommitted
and unstaged. No workaround or push was attempted.

Suggested commit message for the authorized external commit worker:

```text
feat(fgu): prove uniform simple-power estimates

Agent: codex
```

# PORT-PILOT report

Date: 2 November 2026. Agent: Codex.
Branch verified before any other shell command: `work/PORT-PILOT`.
Base commit: `939216d4fdf0d0f065856eabfb395662b90f5124`.

The pilot favors a **mix**, with the direct Mathlib proof for `lem:ADFGU`, selective
ports of useful infrastructure, and T2 as the first main existence theorem. The
full coercivity proposition remains unfinished by both routes; this report does
not count its conditional endgames as a proof.

## Compiled mathematical work

`lean/Papers/FerreiraGomesUcer2025/PilotPort.lean` preserves bounded portions of the
sibling chain, adapted to the Spec and native `MemLp`:

- `upper_bound_powergrowth_of_slice`: improved Hamiltonian upper bound, assuming
  the radial estimate that the sibling endpoint also assumes.
- `flux_dominator_memLp`, `flux_pointwise_bound`,
  `flux_memLp_of_aestronglyMeasurable`: the full native Hölder/dominator calculation,
  with composite flux measurability still an explicit input to the final result.
- `coerciveQuotient_tendsto_atTop`: a lower-bound-to-limit transfer, assuming the
  lower bound and divergence of its quotient.

`lean/Papers/FerreiraGomesUcer2025/PilotReprove.lean` proves directly:

- `hamiltonian_upper`: the improved upper bound from `HypothesisPowerGrowth`
  alone, with the sup-norm dimension factor absorbed in the new constant.
- `adfgu_flux`: native `MemLp` flux membership for a nonnegative `MemLp` density
  and a vector-valued `MemLp` momentum. Its measurability is derived from the
  Spec's measurable Hamiltonian using coordinate difference quotients; it is not
  assumed. The finite-coordinate version matches the Spec's gradient inputs.
- `simpleFlux_zero` and `limitingFlux_simple`: zero flux at zero mass, plus the
  actual limiting and joint-continuity statements required by `LimitingFlux`.
- `power_to_congestion_zero`: the **full** implication from simple power growth
  with constant C to congestion growth at τ=0 with constant 2C and flux
  `simpleFlux DpH`.
- `coercive_of_power_lower_bound`: a direct abstract coercivity endgame from a
  supplied superlinear norm lower bound, not a proof for the actual MFG operator.

Together the direct estimates and zero-mass extension cover the mathematical
content of `lem:ADFGU` under the current provisional Spec. They do not certify a
Euclidean-norm transfer or the later Lebesgue-measurability corollary. No new
challenge, note, approval, audit record, or book-coverage claim was created.

## Judged or unfinished

1. Neither route constructs the Sobolev Banach graph and the concrete continuous
   dual-valued `Aε`, nor proves its integrated lower bound. Consequently neither
   proves `prop:coercAepsi`.
2. The unrefactored elaborated closure of the sibling's already-conditional CLM
   endpoint occupies 2073 distinct source lines. Porting this whole closure
   exceeds the one-file limit before discharging the endpoint's analytic inputs.
   The direct route stops at the missing operator/Sobolev interface; its final
   scalar growth argument is short, but this does not measure the complete cost.
3. The reverse growth implication in TASK.md is false. `docs/PORT_PILOT.md`
   gives an explicit analytic counterexample, including its constants and
   monotonicity identity. This counterexample is not a Lean refutation record.
4. T1 follows from T2 at the level of the current challenge signatures via the
   compiled forward growth bridge. No existence theorem was proved here.
5. Whole-paper line estimates in the pilot document are explicitly conditional
   planning scenarios, not measured completion rates or time commitments.

## Surprises and migration details

- Several sibling endpoint names hide extra analytic hypotheses. Another old
  bundle assumes `H_upper_pointwise`; its slice-discharge lemma cannot simply be
  reused against the smaller Spec. A newer convexity route adds monotonicity,
  absent from `lem:ADFGU`.
- Native Mathlib `MemLp.norm_rpow_div`, Hölder multiplication and exponent
  inclusion replace periodic wrapper scaffolding.
- Composite derivative measurability follows from measurable H by finite
  differences, despite the Spec not assuming measurable `DpH` explicitly.
- The current challenges already agree on periodicity of V. The older port plan's
  `hVPer` obstruction is stale here.
- Existing source files examined were clean at sibling commit
  `9cdc7dad5e84da878959fc382b2a0c852a93b874`, newer than the registry pin.
- No suspicious instructions outside the task were encountered in inspected
  source data. The task's explicit pilot request authorized this experimental
  work without creating any human approvals.

## Validation and delivery

Final gate results and Git disposition are recorded below when validation finishes.
The complete evidence table, source hashes, errors, timing caveats, extrapolation,
and recommendation are in `docs/PORT_PILOT.md`.

Only the four user-authorized files are changed. Sibling files, Spec, challenges,
notes, ledger, bibliography, toolchain, and the shared Mathlib store are unchanged.
Port attribution is retained in `PilotPort.lean`; an eventual `NOTICE.md` entry is
left to collection/landing because that file is outside this task's allowlist.

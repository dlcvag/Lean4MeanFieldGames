# FGU-SP-GROWTH report

Date: 2026-11-12. Branch: `work/FGU-SP-GROWTH`.

## Result

All requested pointwise and integrability results (items 1–9) are proved.
The three modules contain 30 exported theorems, two private growth lemmas,
and one private finite-measure instance. No proof placeholders or extra axioms
were introduced. The exact signatures and readable statements are in
`delegated/FGU-SP-GROWTH/PROPOSAL.md`; a separate read-only comparison verified
that every exported signature matches it.

Only `RegularityH` and `HypothesisPowerGrowth` are needed. In particular,
`HypothesisMonotone.toRegularityH` supplies all the standing assumptions used;
monotonicity is not needed in this packet. No challenge or Spec was changed.

## Mathematical correction

The task's requested identity `(α - 1) * γ̄' = γ̄` is false for the Hölder
conjugate `γ̄'`. Taking `α = 2`, `β = 1` gives `γ̄ = 4` and `γ̄' = 4/3`.
The proposal corrects this before implementation:

- `(γ̄ - 1) * γ̄' = γ̄` is the conjugate identity.
- `γ̄/(α - 1)` is the derivative's integrability exponent.
- Multiplying the derivative by the density in `L^β̄` gives the flux in
  `L^γ̄'`, by the proved mixed Hölder triple.

This is an error in the task's auxiliary arithmetic, not a change to the
paper challenge. No false assertion was added to Lean.

## What is proved

`Exponents.lean` (16 theorems) proves that the density, dual density, and
gradient exponents exceed one; density and gradient Hölder conjugacy; the
power identities; the mixed density/drift Hölder triple; and the ENNReal
versions used by `MemLp`. It uses `Real.conjExponent` rather than introducing
another conjugate definition. ENNReal inequalities above one are already
provided by Mathlib's `ENNReal.one_lt_ofReal`.

`Growth.lean` (six exported theorems) proves:

- `abs_dotProduct_le`: the sup-norm bound with dimension factor `d`.
- `hamiltonian_upper` and `hamiltonian_abs`: the growth estimates with the
  explicit positive constant `C₁ = (3*d + 1)*C`.
- `flux_growth`: the requested pointwise flux estimate with constant `C`.
- `zero_momentum_coercivity` and `momentum_coercivity`: the two requested
  integrand-level coercivity inequalities.

The Hamiltonian upper bound differentiates `t ↦ H x (t • p) m`, uses the
mean-value estimate on `[0,1]`, and absorbs the cross term by Young's
inequality. All pointwise statements hold on one common full-measure set
for every momentum and every strictly positive density.

`Integrability.lean` (eight theorems) proves:

- `cubeMeasure_univ`: the cube has mass one, including dimension zero.
- `aestronglyMeasurable_hamiltonian`: measurability of the composed Hamiltonian.
- `aestronglyMeasurable_momentum_derivative`: measurability of the composed
  derivative, derived from the given hypotheses.
- `memLp_hamiltonian`: the Hamiltonian belongs to `L^β̄'`.
- `memLp_flux` and `memLp_flux_component`: the whole flux and each coordinate
  belong to `L^γ̄'`.
- `integrable_hamiltonian_mul` and `integrable_flux_dotProduct`: both requested
  test-pair integrands are integrable.

The `MemLp` assumptions already imply almost everywhere strong measurability
of the density and the coordinate gradients. Mathlib assembles the latter
into vector `MemLp`. Component flux measurability follows directly from
`(memLp_flux_component ...).aestronglyMeasurable`.

## Derivative measurability

No additional measurability hypothesis is needed. For the Hamiltonian,
replace a nonpositive density value by one to obtain a measurable map into
the positive-density subtype; this agrees with the original composition
almost everywhere. For every coordinate, the composed derivative is the
almost everywhere limit of measurable directional difference quotients,
with increments `1/(n+1)` along the coordinate basis vector.

The derivative identification uses the actual `HasFDerivAt` assumption,
not a totalized derivative at a nondifferentiable point. These measurability
proofs use only `RegularityH.measurable_H` and
`RegularityH.hasFDerivAt_H_p`; no continuity-in-x or joint derivative
measurability is assumed.

## Reuse and alternatives considered

Mathlib supplies the conjugate-exponent arithmetic and ENNReal conversions,
`memLp_pi_iff`/`MemLp.of_eval`/`MemLp.eval`, measurable composition and
almost everywhere limits, the directional derivative slope limit,
the segment mean-value estimate, Young's inequality, real-power rules,
cube volume, and Hölder's `MemLp.integrable_mul`.

The library's `AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth` and
`AnalysisBase.Lp.memLp_smul_of_mfg_drift_growth` are used directly with
`a = α`, `b = β+1`, and `V ≡ 1`. Thus the mixed-power integrability proof
is reused rather than duplicated. The finite cube measure supplies the
constant function's integrability.

`integrable_mfg_segment_majorant` concerns one fixed majorant along a segment
of two field pairs. No segment is needed for the requested test-pair products;
direct Hölder gives precisely these conclusions. The Nemytskii measurability
lemma assumes continuity on the entire input space. The positive-density
subtype and joint `measurable_H` give a simpler direct proof here. Mathlib's
`measurable_fderiv_with_param` requires joint continuity not supplied by the
hypotheses, so the difference-quotient proof is used instead.

## Validation and scope

- `lake build` in `examples/FerreiraGomesUcer2025`: passed.
- All three files are under 200 lines and every line is at most 100 columns.
- Separate review: all 30 exported signatures match the proposal; the
  dimension-zero case and almost everywhere positivity are handled.
- Repository-wide `python3 tools/mfg.py check`: passed (exit status 0).
  Kernel replay checked 3,177 declarations in 121 modules; the axiom check
  passed for the same 3,177 declarations. Coherence checked 246 notes with
  zero problems. Both book PDFs built successfully.
- The check reported the existing informational backlog of 184 upstream
  declarations without notes; this is not a failed gate.
- A byte-for-byte comparison with the pre-check snapshot confirmed that all
  preexisting tracked files remained unchanged. Only the five authorized files
  are present in the final change set.

The package build reports the existing legacy-module/import warning and
unused-variable warnings in the unchanged library growth file. No new
proof or style warnings remain in this packet.

No mathematical items remain unproved, apart from the explicitly corrected
false identity. The full a priori estimate and the main MFG existence theorem
are outside this packet. No new challenge, note, approval, audit record,
landing, or push was made. No repository data encountered requested action
outside the authorized task.

The work is uncommitted. Staging exactly the five allowed files with `git add`
failed with `fatal: Unable to create .../.git/index.lock: Operation not permitted`.
The sandbox therefore prevented a commit; no attempt to bypass it was made.
The intended commit message is `feat(fgu): prove simple power growth and integrability`,
with trailer `Agent: codex`.

# FGU-SP-MAIN report

Date: 2026-11-12. Agent: Codex. Branch verified as `work/FGU-SP-MAIN` before reading
the task or changing files.

## Results

All three statements in `PROPOSAL.md` are proved with their proposed signatures:

1. `Papers.FerreiraGomesUcer2025.SimplePower.exists_unregularized_vi`, in
   `SimplePower/Limit.lean`: an admissible torus pair solves the strong variational
   inequality for `A` without regularization.
2. `Papers.FerreiraGomesUcer2025.SimplePower.exists_strongSolution_representatives`,
   in `SimplePower/Main.lean`: an admissible torus pair has cube representatives
   satisfying both `IsStrongSolution` and `SolutionRegularity`.
3. `StationaryMFGChallenge.Theorems.SimplePower.thm_main_simplePowerGrowth_paper`,
   in `SimplePower/Main.lean`: the challenge's first existence theorem, with its
   signature copied character for character and the same namespace and binders.

No statement needed correction, no hypothesis was added, and there are no omitted
proofs or proof placeholders in these modules.

## Assembly and interface bridges

`exists_bounded_regularized_vi_sequence` supplies solutions for
`ε n = 1 / ((n : ℝ) + 1)`. The only bound-format bridge is
`isBounded_iff_forall_norm_le`, converting boundedness of the sequence's range into
the uniform pointwise norm bound required by
`AnalysisBase.Monotone.exists_strong_vi_of_regularized_strong_vi`.

The remaining hypotheses come directly from `reflexive_X`, `convex_K`,
`isClosed_K`, `isMonotoneOperator_A`, `isMonotoneOperator_valueRegularizer`, and
`isHemicontinuousOperator_A`. Positivity proves each parameter positive; Mathlib's
`tendsto_one_div_add_atTop_nhds_zero_nat` proves convergence to zero.
`regularizedOperator` is definitionally `A + ε • valueRegularizer`, so its VI
matches the abstract theorem without a further lemma. The limit argument is not
reproved here.

`strongSolution_of_vi` provides regularity, the Hamilton–Jacobi condition, and the
transport condition. The new representative theorem groups these into the exact
challenge predicates; the final wrapper returns `densityRep`, `valueRep`, and
`gradientRep` as its witnesses. Boundary finiteness and flux integrability remain
supplied by the existing proved conversion theorem.

Both `hVPer : IsPeriodic V` and `[Fact (0 < d)]` are retained but unused in the final
proof. The two intermediate results require neither assumption. The unused
`hVPer` linter warning is expected because the challenge's binder name is preserved.

## Verification

- `lake build` in `examples/FerreiraGomesUcer2025`: passed, 9101 jobs.
- A textual comparison confirmed the final signature matches the challenge
  character for character and all three signatures match `PROPOSAL.md`.
- `#print axioms` in a temporary Lean file, compiled using the paper package and
  then deleted, reported exactly: `propext`, `Classical.choice`, `Quot.sound`.
- `python3 tools/mfg.py check`: passed (exit 0) in the temporary copy described
  below. Kernel replay passed for 3421 declarations in 136 modules; the axiom
  checker passed for 3421 declarations; coherence reported 246 notes and zero
  problems. Both book PDFs built. Its informational message lists 184 upstream
  declarations without notes; this is not a failing gate.
- The compiled `check_challenge` executable, using a temporary configuration for
  only the simple-power target and `SimplePower.Main`, returned
  `PASS StationaryMFGChallenge.Theorems.SimplePower.thm_main_simplePowerGrowth_paper`
  (exit 0). This checks the elaborated signature and definition dependencies
  without altering the repository's three-target configuration.

The full project check ran from the repository root of an exact temporary copy at
`/private/tmp/fgu-sp-main-check-lwb0dtjp/repo`. This keeps the notes, ledger, and book
files that `mfg.py check` regenerates outside the delegated clone's four-file scope.
The copy uses the same pinned shared dependency store; byte comparisons confirmed
that both new Lean modules match the delivered sources.
The full check log is `/private/tmp/fgu-sp-main-check.log`.

## Remaining scope and delivery

No mathematical work remains in this packet. The separate step that creates
`Papers/FerreiraGomesUcer2025/MainTheorems.lean` and wires the three-target
configuration remains deferred as instructed. Neither other existence theorem is
claimed proved here. No challenges, specifications, existing SimplePower modules,
notes, registry entries, or dependency pins were changed.

The four permitted files are complete but uncommitted. Attempting `git add` failed
because the sandbox cannot create `.git/index.lock` (`Operation not permitted`).
No commit was attempted after that staging failure, and nothing was pushed.
The intended commit is `feat(fgu): prove simple-power strong existence`, with the
trailer `Agent: codex`.

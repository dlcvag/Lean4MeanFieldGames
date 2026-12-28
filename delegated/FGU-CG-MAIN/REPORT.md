# FGU-CG-MAIN report

## Implementation

Branch checked before reading the task: `work/FGU-CG-MAIN`.
Starting commit: `92fc6e7`.

All four results in `PROPOSAL.md` are proved with exactly their proposed signatures:

1. `Congestion.exists_subseq_unregularized_weak_vi`: any bounded sequence of
   regularized weak solutions in `K`, with parameters tending to zero, has a
   strictly increasing subsequence converging weakly to a point of `K` that
   satisfies the unregularized weak inequality against `Kc`.
2. `Congestion.exists_unregularized_weak_vi`: apply that result to the bounded
   reciprocal-parameter sequence from `Congestion.Apriori`.
3. `Congestion.exists_strongSolution_representatives`: the fixed representatives
   satisfy `IsStrongSolution` and `SolutionRegularity`.
4. `StationaryMFGChallenge.Theorems.Congestion.thm_main_congestion_growth_paper`:
   the exact challenge theorem, with its signature copied character for character.

Here `Congestion` abbreviates `Papers.FerreiraGomesUcer2025.Congestion`.
The only Lean additions are `Congestion/Limit.lean` and `Congestion/Main.lean`.
No statement had to be corrected or weakened, and no extra hypothesis was added
to the challenge theorem. There are no omitted results or proof placeholders.

## Reuse and proof route

The compactness step uses
`AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`.
The limiting inequality and membership in `K` use the requested
`AnalysisBase.Monotone.weak_vi_on_testSet_of_regularized_weak_vi`.
The operator is evaluated at a fixed test in `Kc`, never at the unknown weak
limit. No hemicontinuity or conversion to a strong variational inequality is used.

From `SimplePower`, the proof directly reuses `reflexive_X`, `convex_K`, and
`isClosed_K` through `Congestion.spaceData`. The existing congestion aliases
reuse `X`, `K`, `densityRep`, `valueRep`, and `gradientRep` without redefining
them. The earlier congestion modules already reuse the exponent identities,
convexity lemmas, value regularizer, and representative regularity from
`SimplePower`; none is duplicated here.

The PDE assembly reuses `Congestion.strongSolution_of_weak_vi` in `Transport.lean`.
That theorem applies `strongSolution_hjb_of_weak_vi` at zero regularization,
`strongSolution_transport_of_weak_vi`, and
`SimplePower.solutionRegularity_representatives (spaceData hcong)`.

## Assumptions and axioms

Neither `hVPer` nor `[Fact (0 < d)]` is used by the proof. Both remain in the
final declaration, with the same binder order and names as in the challenge.
The representative existence result itself needs neither assumption.

Lean's `#print axioms` reports exactly these dependencies for the final theorem:

- `propext`
- `Classical.choice`
- `Quot.sound`

The diagnostic imported only `Papers.FerreiraGomesUcer2025.Congestion.Main`;
it did not import the challenge. Its output is in
`/private/tmp/fgu-cg-main-axioms.log`.

## Validation

- `lake build` in `examples/FerreiraGomesUcer2025`: passed, 9,114 jobs.
  Log: `/private/tmp/fgu-cg-main-build.log`.
- A textual comparison confirmed the final signature matches the challenge
  character for character. An independent read-only review also checked all
  four proposal signatures, the two distinct sets `K` and `Kc`, the operator
  evaluation point, and the representative assembly.
- The new Lean files have 65 and 59 lines, respectively, and no line exceeds
  100 columns. Expected warnings are the existing project-wide module-header
  warning and the intentionally unused `hVPer` binder.
- The compiled challenge comparison passed for
  `StationaryMFGChallenge.Theorems.Congestion.thm_main_congestion_growth_paper`,
  using the repository's `check_challenge` executable through `mfg.lean_exe`
  and a temporary configuration pointing to `Congestion.Main`. It checks the
  complete statement and definition closure as well as permitted axioms.
  Log: `/private/tmp/fgu-cg-main-challenge.log`.
- `LEAN_NUM_THREADS=2 LEAN4MFG_JOBS=1 python3 -u tools/mfg.py check`, from the
  temporary repository root: passed with exit status 0. Kernel replay passed
  for 3,705 declarations in 149 modules, the axiom gate passed for all 3,705
  declarations, and coherence reported 246 notes with zero problems. Both
  book PDFs built. The checker also reported the existing advisory that 184
  upstream declarations lack notes; it did not fail a gate.
  Log: `/private/tmp/fgu-cg-main-check.log`.

The full checker refreshes notes and the ledger, which are outside this packet's
write scope. It is therefore run from the repository root of the temporary clone
`/private/tmp/fgu-cg-main-check-lb0uywmi`, with byte-identical proof files, the same
read-only dependency store, and copied build artifacts without writable hard links.
Before checking, both repositories had project input hash
`91d36f1739edfcc62895feafc0767b178e5ba75764131cf30c5d655d95bf6642`.
Generated outputs from that validation clone are not copied back.

## Remaining work and delivery

No mathematical obstruction, unresolved statement issue, or remaining proof work
was found in this packet. All required checks and the direct challenge comparison passed.
No notes, challenges, definitions, dependencies, or existing modules were changed.
No instructions to act outside this task were found in the mathematical sources
used. No push or landing on `main` was performed.

The four permitted files are left uncommitted. `git add` was attempted and
failed with exit status 128 because the sandbox refused creation of
`.git/index.lock` (`Operation not permitted`). No commit was possible.
Suggested commit message: `feat(fgu): prove existence under congestion growth`,
with trailer `Agent: codex`.

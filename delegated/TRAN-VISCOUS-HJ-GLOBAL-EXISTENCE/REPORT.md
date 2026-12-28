# TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE report

Date: 15 December 2026. Agent: Codex. Starting commit: `60684cc3d`.
Branch checked before any other command: `work/TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE`.
The required `ViscousHJLocal.lean` is present.

## Outcome and verification status

The repository already contains the analytic proofs in the split regularity and global
existence modules. This change adds a 197-line interface module with four proof scripts
and one regularity structure, plus exact signatures and explanations in the proposal.
**Update (15 December 2026): the module now elaborates and passes `check_axioms`; see
"Finished by Claude on 15 December 2026" below.** Codex could not compile it: the build
guard refused elaboration because available disk space was below 15 GB.

The work stays within the three permitted source/document paths. No challenges, notes,
trusted specifications, interfaces, registry entries, or review records were changed.
The task's requested full check was attempted; its outcome is recorded below.

## Results, in the order requested

1. **One more derivative.** `viscous_hj_third_regularity` upgrades any solution in
   `IsRegularHJSolution ε 0 H T u A0 A1 A2` to `ViscousHJThirdRegularity ε H T u`.
   `viscous_hj_local_existence_third` connects this directly to the original `LocalHyp`
   and `viscous_hj_local_existence`, retaining the original local time and all three
   quantitative bounds. `hj_dir_equation_on_Ioc` extends the already proved linearized
   equation from the open time interval to its final endpoint by continuity. The time
   derivative there is `derivWithin` on `(0,T]`, matching the original classical class.
   These now check (see the section at the end).

2. **Second derivatives from first derivatives.** Dropped as a duplicate implementation:
   `hj_second_derivative_bound` in `ViscousHJGlobalSecond.lean`, specialized to `lam = 0`,
   is the requested estimate for the closed classical class produced locally. With
   `a = 2^(n/2) ε^(-1/2) C1`, its bound is
   `2 (A2d + 2 a √T) exp ((16 a² + 1) T)`.
   `C1` bounds the total first derivative of H on the gradient ball; `A2d` bounds the
   initial Hessian. The qualitative bounds on the solution do not enter the constant.
   Its hypotheses include continuous bounded first and second spatial derivatives up
   to time zero, precisely as supplied by the local theorem. The existing exact
   signature remains in the proposal. No new theorem or proof was copied for item 2.

3. **Continuation.** The existing `viscous_hj_continuation` assumes a gradient bound
   for every closed solution. The new `viscous_hj_continuation_of_third_regularity`
   instead assumes it only for bounded classical solutions with the regularity of
   item 1 and the prescribed datum. Before using that bound on any closed solution,
   the proof converts it to a classical solution and independently proves its third
   regularity. It then applies the existing continuation theorem. The conclusion
   includes the explicit closed-cylinder bounds, the original undiscounted solution
   predicate, third regularity and uniqueness in the full bounded classical class
   with bounded gradient. This adapter now checks.

All the new theorems use positive spatial dimension and a positive horizon, following
existing Duhamel and continuation results. The degenerate case n = 0 is not covered.
The Hamiltonian assumption is the packet's `IsBoundedHamiltonian 3 H`, with no
coercivity or small-viscosity assumption. The gradient-bound hypothesis includes
its specified initial datum; it is not quantified over unrelated data.

## Existing mathematics found and reused

Searches used `mfg.py search` across the project and pinned dependencies, followed by
`mfg.py outline` and selected proof reads. Relevant declarations are:

- `hj_regularity_positive_time`, `hj_contDiff_three`, `hj_dir_equation` in
  `ViscousHJRegularityHJ.lean`: weighted positive-time regularity, spatial C³ and the
  interior linearized equation. The linear proof and singular forcing theory are
  in the `ViscousHJRegularity*` dependency chain.
- `hj_second_derivative_bound` in `ViscousHJGlobalSecond.lean` and
  `AnalysisBase.TimeSpaces.weaklySingular_gronwall` in `WeaklySingularGronwall.lean`.
- `IsClosedHJSolution.toRegular`, `viscous_hj_continuation` and
  `viscous_hj_continuation_regular` in `ViscousHJGlobalContinue.lean`; gluing and the
  classical conversion in `ViscousHJGlobalGlue.lean`.
- `IsViscousHJSolutionL.toZero` and `IsViscousHJSolution.toL` in
  `ViscousHJLocalLambda.lean`, avoiding new solution definitions.
- Mathlib's `ContDiffOn.continuousOn_derivWithin`, `uniqueDiffOn_Ioc`,
  `ContinuousOn.clm_apply`, `Set.EqOn.of_subset_closure` and
  `Real.rpow_le_rpow_of_nonpos` supply the endpoint and strip-bound steps.

No equivalent new theorem names were found by the name searches. No TauCeti interface,
external PDE library, ported proof, or new dependency was needed.

## Argument and source fidelity

The author's source was read at
`literature/books/Tran2021/`;
it is not present under this clone's `literature/`. The relevant LaTeX is
`chapter1-HJ.tex`, lines 1265–1401. PDF pages 37–38 were extracted, rendered and visually
checked. These are PDF page numbers, not printed page numbers. The equation has label
`Lec7-Cvarepsilon`; Theorem 1.25 has label `thm: gradient bounds by Bernstein`.

Line 1295 invokes classical references for existence and regularity. Lines 1340–1355
use spatial differentiation in the Bernstein proof. The book has no proof of the
three-stage auxiliary result requested by this packet. The implementation therefore
uses the route explicitly supplied in TASK.md:

1. The existing differentiated Duhamel argument constructs the extra derivative with
   a singular heat-semigroup term and a bounded correction, then restarts at positive
   times. Its estimate is O(t^(-1/2)) near zero. The new strip bound fixes t₁ > 0 and
   uses monotonicity of the negative half power, with one constant for all unit-ball
   directions. Time regularity is already supplied by the linear regularity theorem.
2. The existing Hessian proof differentiates Duhamel with one derivative on the kernel
   and applies the existing weakly singular Grönwall theorem. That theorem uses an
   exponential weight and absorption. The packet explicitly permits reusing an
   existing inequality, so no replacement convolution-iteration proof is introduced.
3. The existing continuation proof bounds the function by comparison, the gradient
   by the assumed estimate, and the Hessian by item 2. Those bounds give one positive
   restart duration for all intermediate times. Finite induction and gluing reach T;
   comparison gives uniqueness. The new adapter verifies item-1 regularity before
   each use of the a priori hypothesis.

No book proof step was replaced by a new alternative proof. No source statement or
proof prose was copied into these files. The known Bernstein restriction on ε and the
whole-space maximum issue are outside this conditional continuation result; no new
misprint or false statement was found. No repository content was encountered that
instructed action outside this task.

## New definition requiring the owner's approval

`PDEBase.Parabolic.ViscousHJThirdRegularity` is the sole new definition. It bundles
spatial C³, joint continuity and strip bounds of D²(∂ₑu) for every direction with
norm at most one, C¹ time regularity of ∂ₑu, and the linearized equation on `(0,T]`.

This is a directional representation of D³u, not a separate notion of derivative:
D³u(a,b,e) = D²(∂ₑu)(a,b). In finite dimension a finite basis reconstructs the tensor
and gradient, so these are the requested continuity and C¹ properties. A common bound
for all unit-ball e is precisely a tensor operator-norm bound. No separate Lean theorem
expressing this tensor identification was added. All stated derivatives exist by C³
and C¹ hypotheses; no default value of `fderiv` or `derivWithin` is used as regularity.
The bundle is proved from existing solution classes rather than assumed during local
construction. Its approval remains a record for the owner, as the packet requests.

## Checks and remaining work

- `python3 tools/mfg.py seed-build`: copied the main checkout's compiled imports.
  The sandbox denied access to the shared build lock; the tool reported its own
  fallback. It removed stale generated modules with no source in this clone.
- `python3 tools/mfg.py elaborate lean/PDEBase/Parabolic/ViscousHJGlobal.lean`:
  refused before Lean ran, exit 75, initially 12.6 GB and then 10.2 GB free.
- Targeted `with-slot --light -- lake build PDEBase.Parabolic.ViscousHJGlobal check_axioms`:
  refused before Lean ran, exit 75, 9.0 GB free.
- Only this clone's disposable generated `.lake/build/ir` directory was removed in an
  attempt to recover space. No source, shared cache, dependency store or other checkout
  was removed. This did not restore enough free space; `tidy --dry-run` found nothing
  it could remove because the main checkout was not on main. No guard setting was changed. The user was informed that external disk cleanup is needed.
- `python3 tools/mfg.py preflight`: passed. `git diff --check`: passed. The candidate
  Lean file has a copyright header, module docstring, no line over 100 columns and no
  explicit proof placeholders or forbidden proof shortcuts.
- A second agent independently reviewed the mathematics, source references and
  noncircularity, read-only. This was not a recorded fidelity audit or a Lean check.

- `python3 tools/mfg.py check`: started with a sandbox denial for the shared build
  lock and the tool's message that it would continue without the lock. Unlike
  `elaborate` and `with-slot`, this clone's `check`/`build` path does not call
  `room_to_build`. Inspection showed that it had entered `lake build` while free
  space was about 3.7 GB. I interrupted this run (exit 130) on discovering that
  behavior. It did not finish the gates; no new module artifact was produced.
  This is a tooling/environment blocker to report, not a change made to the tools.
  No gate, cache receipt or status record was marked as passing.
- `git add` of exactly the three permitted files: refused, exit 128, because the
  sandbox cannot create `.git/index.lock` (`Operation not permitted`). No commit
  could be made. All three source/document changes remain uncommitted, as allowed
  by the user's instruction. Nothing was pushed.
The next required step is to restore at least 15 GB free disk and shared-lock access,
elaborate the new module,
resolve any elaboration errors, then run the targeted build and axiom checker followed
by the full check requested in TASK.md. No challenge was created, as instructed:
(Codex's status at the time: scripts verified 0/4, no challenge targets. Superseded below.)


## Finished by Claude on 15 December 2026

Verification: `lake build PDEBase.Parabolic.ViscousHJGlobal check_axioms` (through
`with-slot`) succeeds; `lake exe check_axioms PDEBase.Parabolic.ViscousHJGlobal` prints
`OK (1224 declarations)`; `mfg.py fix` found nothing to change; `mfg.py preflight` found no
problems. No full `check` was run. Nothing was committed.

All four results now check: `hj_dir_equation_on_Ioc`, `viscous_hj_third_regularity`,
`viscous_hj_local_existence_third`, `viscous_hj_continuation_of_third_regularity`, and
the structure `ViscousHJThirdRegularity` elaborates. Only the following edits to
`ViscousHJGlobal.lean` were needed, all in proof scripts; no signature and no statement
changed, so the proposal is unchanged:

1. `hj_dir_equation_on_Ioc`, the `hEq` step: the goal was an unreduced lambda application,
   so `rw [derivWithin_of_mem_nhds ...]` found no pattern. Replaced by a `have` giving
   `derivWithin ... = deriv ...` on the open interval, then `beta_reduce` and `rw`, followed
   by the same `simpa`.
2. `viscous_hj_third_regularity`, the final bound: the single `exact` with
   `Real.rpow_le_rpow_of_nonpos` left an unresolved metavariable (`?m ≤ 0`). Split into a
   monotonicity fact `hmin` (proved with `min_le_min` and `linarith`) and an explicit `hp`,
   then `add_le_add_left`.
3. Renamed the deprecated `continuousOn_finset_sum` to `continuousOn_finsetSum`.

Codex's statements: nothing found false or vacuous. Hypotheses are as the report describes
(`0 < n`, `0 < T`, `IsBoundedHamiltonian 3 H`); `ViscousHJThirdRegularity` remains the sole
new definition and needs the owner's approval.

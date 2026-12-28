# TRAN-BOUNDARY-REPRESENTATION report

Date: 2026-12-15. Agent: codex.

Branch verified before any work: `work/TRAN-BOUNDARY-REPRESENTATION`.

## Outcome

Partial implementation: **0/2 representation targets proved**. Both
`stateConstraint_isGLB_discountedAction` (E.3) and
`dirichlet_isGLB_discountedAction` (E.5) remain absent from production code.
Their challenge statements and all existing specifications are unchanged.

Four helper modules contain 49 public theorems, one private theorem and two
definitions. They establish domain geometry, a bounded finite-action value,
dynamic programming for the exact full-path class, and first-exit facts.
These are implemented helper results, not checked representation targets or
panel-reviewed results. No audit or approval records were written.

Only the four helper files below and this report were changed. No empty
representation, subsolution, supersolution or comparison module was created.

## Part 1: domain geometry

`lean/PDEBase/HamiltonJacobi/BoundaryDomain.lean` proves:

- Openness of `U`, `closure U = {ρ ≤ 0}`, and `frontier U = {ρ = 0}`.
- Compactness of the closure and zero set.
- A uniform positive lower bound for the squared gradient on the zero set.
- A globally smooth inward vector field with
  `inner (gradient ρ) ν ≤ -1` on an open boundary neighbourhood.
- A common positive time interval on which `x + t • ν x` belongs to `U`
  for every `x ∈ closure U` and every positive time in that interval.
- Uniformly short three-segment polygonal connections between sufficiently
  nearby closure points. Only the endpoints may lie on the boundary.
  There are also closure and interior versions of this statement.

The closure identity uses Fermat's theorem: a zero outside the closure of the
negative sublevel set would be a local minimum. The field is a fixed scalar
multiple of the negative gradient, with its scale obtained by compactness.
It has no division by the pointwise gradient norm, so interior critical
points cause no singularity. The uniform inward time follows from compactness
and a scalar differential barrier argument.

The connection estimate is **qualitative**: for each positive length bound
there is a positive endpoint-distance threshold. The requested linear bound
`length ≤ C * dist x y` is not proved. The connections are stated as segment
inclusions and the sum of their Euclidean lengths; they have not yet been
packaged as parametrized Lipschitz paths.

## Part 2: value and dynamic programming

`lean/PDEBase/HamiltonJacobi/BoundaryValueFunction.lean` proves:

- Pointwise superlinearity and a finite Fenchel inequality on `closure U`.
- Uniform bounds for `H` on bounded momentum balls and for `L` on bounded
  velocity balls over the closed domain.
- A uniform lower bound for `L` over all velocities.
- Uniformly bounded maximizing momenta on bounded velocity balls, and
  uniform continuity of `L` on those balls over the closed domain.
- Constant paths belong to the exact finite-action class and have action
  `L(x, 0)`; hence that class is nonempty.
- The cost set is bounded below, its real infimum is a genuine `IsGLB`,
  epsilon-optimal finite actions exist, and the value is uniformly bounded.

The boundedness localization reuses the existing whole-space Lagrangian
theorem by replacing spatial points outside `closure U` with a fixed point
inside it. This extension is used only for bounds; no continuity is claimed
for the extension. Uniform continuity of `L` is proved directly on the closed
domain, using bounded maximizers and compactness. The pointwise convexity and
biconjugation lemmas in the existing library already have pointwise
hypotheses, unlike its uniform estimates.

`lean/PDEBase/HamiltonJacobi/BoundaryDynamicProgramming.lean` proves:

- Time translation and concatenation preserve local absolute continuity
  and the closed-domain constraint.
- Time shifts preserve finite discounted action. The action splits into
  the initial interval cost plus the exponentially discounted tail.
- Concatenation preserves finite action and has the corresponding exact
  cost identity. The joining time is excluded only in almost-everywhere
  derivative/integral arguments; path continuity requires matching endpoints.
- Both Bellman inequalities and `boundaryDiscountedValue_dpp`: the value is
  the greatest lower bound of the initial action plus
  `exp(-t) * boundaryDiscountedValue U H (γ t)`.

The DPP ranges over the same full, locally absolutely continuous,
finite-action paths as the challenge, not a bounded-speed replacement.
Its explicit assumption that cost sets are bounded below is discharged by
`boundaryDiscountedCosts_bddBelow` under the challenge hypotheses.
Constant paths provide the required endpoint nonemptiness.

**Still open:** continuity of the value on `closure U`, equality with an
infimum over Lipschitz paths, and a separate prefix-only formulation of the
DPP. The next continuity step is to parametrize the three-segment connectors
at bounded speed, estimate their discounted action using the local Lagrangian
bound, and concatenate with epsilon-optimal continuations. Those estimates
are not asserted by the present files.

## Part 3: viscosity properties

Neither the subsolution nor the supersolution property has been proved.
The present work stops before the viscosity argument. The interior
straight-path test still needs a localized short-time limiting argument and
Legendre duality. The boundary supersolution argument still needs estimates
along nearly optimal constrained paths, including their potentially
unbounded velocities. No conclusion was inserted as a hypothesis to replace
either proof.

## Part 4: comparison and E.3

No boundary comparison theorem or solution-existence theorem is claimed.
In particular the `IsGLB` theorem for the **defined value** does not identify
an arbitrary viscosity solution with that value.

The intended continuation is the inward-field doubling-of-variables route
described in the packet. A subsolution Lipschitz estimate, bounded doubling
gradients and the boundary penalization are still needed. If instead one
uses action inequalities, the approximation of boundary-running paths by
interior paths with controlled action is also still open. The new inward
field alone does not justify that approximation for arbitrary superlinear
growth. E.3 is therefore left unproved.

## Part 5: exit time and E.5

`lean/PDEBase/HamiltonJacobi/BoundaryDirichletExit.lean` proves:

- Local absolute continuity gives continuity on the nonnegative half-line.
- For a path starting in an open domain, positive boundary-contact times
  form a closed set.
- If that set is nonempty, its exact challenge `sInf` is its least element,
  is strictly positive, and is attained on the frontier.
- A path constrained to the closure remains in `U` before this first time.
- A constant interior path has no positive boundary-contact time.

These statements require only openness and the path assumptions; they do
not require smoothness or Hamiltonian assumptions. The first-exit value,
its continuity and DPP, the generalized Dirichlet viscosity boundary
conditions and Dirichlet comparison are not implemented. E.5 is left
unproved. No assertion that the boundary trace equals `g` was made.

## Reuse, definitions and fidelity

The work reuses `LagrangianOfHamiltonian`, convex conjugate/maximizer results,
and the existing `MaximalSubsolutionFormulas.Paths` concatenation API.
The discounted splitting follows the change-of-variables pattern in
`Control.DiscountedValue`. Absolute-continuity translations are derived
from the already available fundamental-theorem-of-calculus and indefinite
integral results in `PDEBase.Interface.AbsolutelyContinuousCurves`.
No new TauCeti interface was needed, and no dependency source was copied.

Mathlib supplies the compactness, Fermat and scalar barrier theorems,
uniform continuity on compact sets, exponential integrals, translation of
Lebesgue measure, and conditionally complete order arguments.
Search and outline were used before implementing the helpers.

`TRAN-DISCOUNTED-LAGRANGIAN` was not reused: its proposed solution files
are absent from this clone.

Two new definitions, both in `BoundaryValueFunction.lean`, **need the owner's
approval** as required by the packet:

1. `boundaryDiscountedCosts`: exactly the set of real actions in the E.3
   challenge, including its integrability condition.
2. `boundaryDiscountedValue`: the real infimum of that set.

No stronger mathematical assumption than the challenge's hypotheses was
needed for the completed results. Several helpers use only continuity
where the challenge supplies `ContDiffOn`; the DPP factors out the separately
proved boundedness-below condition. No smoothness off the closed domain,
connectedness, growth upper bound or Hamiltonian structure condition was
assumed. No counterexample to either target was found.

No new source misprint was identified. The first-exit interpretation for
interior starting points agrees with the existing note. The referenced
`literature/books/Tran2021/` source directory is not present in this clone;
source labels and line references were taken from the task, challenge and
existing notes. No book statement or proof text was copied. No repository
content was encountered requesting an action outside this task.

## Verification and handoff

All four modules elaborated with the package options through
`python3 tools/mfg.py elaborate`. The following targeted build passed:

```text
python3 tools/mfg.py with-slot --light --purpose "Final boundary helper build and axiom checker" -- lake build PDEBase.HamiltonJacobi.BoundaryDomain PDEBase.HamiltonJacobi.BoundaryValueFunction PDEBase.HamiltonJacobi.BoundaryDynamicProgramming PDEBase.HamiltonJacobi.BoundaryDirichletExit check_axioms
```

The targeted axiom check passed:

```text
python3 tools/mfg.py with-slot --light --purpose "Check axioms of boundary representation helpers" -- lake exe check_axioms PDEBase.HamiltonJacobi.BoundaryDomain PDEBase.HamiltonJacobi.BoundaryValueFunction PDEBase.HamiltonJacobi.BoundaryDynamicProgramming PDEBase.HamiltonJacobi.BoundaryDirichletExit
check_axioms: OK (243 declarations)
```

`mfg.py fix` repaired one long line; a subsequent dry run reported nothing
to fix. The affected module was rebuilt successfully after the formatting
and documentation changes. `mfg.py preflight` passed. A final source scan
found no forbidden tokens or lines over 100 columns in the four Lean files.
No full `mfg.py check` or representation challenge check was run, since
neither target is implemented.

The sandbox cannot open the shared build/light locks; the repository tools
used their documented sandbox fallback. Lean commands were coordinated
sequentially across all agents.

**Uncommitted:** `git add` failed because the sandbox cannot create
`.git/index.lock` (`Operation not permitted`). Consequently no checkpoint
or final commit could be made. No push or landing was attempted. The owner
can commit the five allowed files with `commit-worker` after reviewing this
partial result.

---

## Claude's continuation, 2026-12-17 (Agent: claude)

Branch `proof/tran-boundary`, on top of Codex's groundwork. **Neither target
(`stateConstraint_isGLB_discountedAction`, `dirichlet_isGLB_discountedAction`) is proved.**
`BoundaryRepresentation.lean` was not created. Two further parts of the route are proved.

### Proved (all in `lean/PDEBase/HamiltonJacobi/`)

In `BoundaryDynamicProgramming.lean`:

- `boundary_discountedAction_concat`: its first hypothesis is now integrability on `Ioc 0 t`
  only (it was on `Ici 0`); the one old call site was adapted.
- `boundaryPath_absolutelyContinuous_concat_segment`, and
  `boundaryDiscountedValue_le_segment_add_value`: dynamic programming for a path given only on
  `[0, t]` (a connector), `w(γ 0) ≤ ∫₀ᵗ e^{-s} L ds + e^{-t} w(γ t)`.
- `boundaryDiscountedValue_le_segment_cost`, `boundaryDiscountedValue_le_add_of_segment`: along a
  straight segment of `closure U` of length `≤ h` the value drops by at most `h (M + C)`.
- **`boundaryDiscountedValue_continuousOn`**: the value is continuous on `closure U` (part 2 of
  the route). It uses Codex's qualitative three-segment connectors, run at speed `≤ 1`, so no
  linear length bound was needed here. The file now imports `BoundaryDomain`.

In the new `BoundarySubsolution.lean` (part 3, interior half):

- `boundary_lagrangian_continuousOn_slice`,
  `boundaryDiscountedValue_subsolution_inner_le` (`w(x₀) + <Dφ(x₀), v> ≤ L(x₀, v)` at a maximum
  point `x₀ ∈ U`, by the straight path `s ↦ x₀ - s v`, dynamic programming and a one-sided
  derivative), `boundaryDiscountedValue_add_hamiltonian_le_zero` (biconjugation turns it into
  `w + H(x₀, Dφ(x₀)) ≤ 0`), and **`boundaryDiscountedValue_isSubsolution_interior`**: the
  interior half of `IsStateConstraintViscositySolution` for `F = z + H`, with exactly the
  challenge's hypotheses (plus `IsOpen U`, which follows from `hUρ`).

### Checks

`mfg.py elaborate` on both files; `with-slot --light -- lake build
PDEBase.HamiltonJacobi.BoundarySubsolution PDEBase.HamiltonJacobi.BoundaryDynamicProgramming
check_axioms`; `lake exe check_axioms` on the two modules: OK (250 declarations);
`mfg.py fix`: nothing to fix; `mfg.py preflight`: no problems. No `check_challenge` run
(no target proved). No full `check`.

### Where it stops, and why

1. **Supersolution on `closure U` (incl. `∂U`).** Not started in Lean. Mathematical route found
   that avoids a Lipschitz bound for `w` (which would need a *linear* connector length, not
   proved): take `ε t²`-optimal paths from `boundaryDiscountedValue_exists_bellman_lt`; superlinearity
   `L ≥ K|v| - C_K` with `w` bounded gives `∫₀ᵗ|γ'| ≤ κ_K` with `κ_K → 0` as `K → ∞` (using the
   continuity just proved for the term `w(γ t) - w(x₀)`), so `γ` stays in `B(x₀, η_K)`; apply Fenchel
   at `p = Dφ(γ s)`, the chain rule `φ(γ t) - φ(x₀) = ∫ Dφ(γ)·γ'`, and let `t → 0`, then
   `K → ∞`. Needs the AC chain rule for a `C¹` function (not in the library as a ready lemma).
   Estimated several hundred lines.
2. **Comparison principle up to the boundary** (parts 4 and 5) is the real obstruction: nothing in
   the library compares a subsolution in `U` with a supersolution on `closure U`, and the
   TASK's own analysis shows the step from paths in `U` to paths in `closure U` (convex
   perturbation `(1-η)v + ηw`) plus doubling of variables with the inward field is long. E.3
   needs it (uniqueness / equality with `w`); E.5 needs the generalized-Dirichlet analogue and
   the exit-time value, none of which exists. I judged this to be thousands of lines and did not
   start it.

### Departures and findings

No departure from the packet's route. No suspected misstatement; no misprint. The new
definitions are Codex's two (`boundaryDiscountedCosts`, `boundaryDiscountedValue`), still
awaiting owner approval. Not done: the quantitative (linear) connector bound.

---

## Claude's second continuation, 2026-12-23 (Agent: claude)

Branch `proof/tran-boundary`, with `main` merged in. **Both targets are proved: 2/2.**
`stateConstraint_isGLB_discountedAction` (E.3) and `dirichlet_isGLB_discountedAction` (E.5) are in
`BoundaryRepresentation.lean`, with the challenge's signatures. The challenge, `Spec/` and
`Interface/` are unchanged, and no hypothesis was added.

### New files in `lean/PDEBase/HamiltonJacobi/`

- `BoundaryComparison.lean`: `stateConstraint_comparison` and `dirichlet_comparison`, both from
  `boundary_le_of_shifted_doubling` (Soner's shifted doubling of variables). Superlinearity of `H`
  bounds the momentum in the subsolution inequality, so no Lipschitz estimate is needed.
- `BoundarySupersolution.lean`: the supersolution inequality up to the boundary, by
  contradiction, from nearly optimal paths and the integrated Fenchel inequality. The general
  lemma allows an exit set with an exit cost, and serves both theorems. No speed bound is used.
- `BoundaryExitValue.lean`: the exit-time costs and value, their dynamic programming
  inequalities, and the bounds along segments.
- `BoundaryRepresentation.lean`: the two targets, and
  `exists_dirichlet_solution_eq_exitValue`.

`BoundarySubsolution.lean` now states the interior subsolution argument for any function with
the dynamic programming bound along short straight paths, and derives the earlier results.

### Departures from the packet's route

- The exit-time value is defined at points of `U` only, proved uniformly continuous there, and
  extended to `closure U` by continuity. Paths that run along the boundary are therefore never
  approximated by interior ones, which was the obstruction named above.
- The estimate above of thousands of lines for comparison was wrong: it took about 550.

### Definitions approved by the owner

`boundaryDiscountedCosts` and `boundaryDiscountedValue` (Codex's), and the new
`boundaryRunningCost`, `boundaryExitCosts` and `boundaryExitValue`. They are used in proofs only,
and neither target's statement mentions them.

The owner approved all five on 2026-12-24, in the session that wrote this section.

### Checks

`lake build` of `BoundaryRepresentation`, its challenge and the checkers; `check_axioms` on
`PDEBase.HamiltonJacobi.BoundaryRepresentation`: OK (325 declarations); `check_challenge` on
`Challenges/PDEBase/HamiltonJacobi/BoundaryRepresentation.json`: PASS for both targets; `fix` and
`preflight`: no problems. No full `check` and no kernel replay was run: a landing runs them.

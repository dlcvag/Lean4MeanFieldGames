P-INFTY-BOX-RELLICH — 5 December 2026 — Agent: codex

The first command returned `work/P-INFTY-BOX-RELLICH`. The working tree was initially
clean, and `BoxEndpointBounds.lean` was present. The task, AGENTS.md, relevant plan
rules, and W5/shared decisions were read. Only the nine permitted paths were changed.
No push, landing, audit, approval, review, objection, or refutation was performed.

Both existing targets now cover every `1 ≤ p ≤ ∞`:

- `AnalysisBase.Sobolev.box_c1_rellich_totallyBounded`, in
  `lean/AnalysisBase/Sobolev/BoxRellich.lean`, dispatches on `p = ⊤`; the original
  finite-exponent proof is unchanged.
- `AnalysisBase.Sobolev.box_c1_rellich_subsequence`, in the same file, uses the
  strengthened total boundedness theorem. Its normalization and subsequence
  extraction proof is unchanged apart from removing that call's `hp` argument.
- The new `lean/AnalysisBase/Sobolev/BoxRellichEndpoint.lean` proves the helper
  `AnalysisBase.Sobolev.BoxRellichEndpoint.totallyBounded`. Nonpositive side lengths
  give zero restricted volume and a subsingleton `Lp` space. Otherwise, continuous
  values and partial derivatives inherit their essential-supremum bounds at every
  box point, including its boundary. The coordinate-sum bound controls the operator
  norm for `Fin n → ℝ` with its sup norm. The mean value theorem gives a
  1-Lipschitz restriction. The closed family of functions on the box with norm at
  most one and Lipschitz constant one is compact by Arzelà–Ascoli. Coordinatewise
  clamping and `BoundedContinuousFunction.toLp` define a continuous linear map whose
  compact image contains every target class. This also covers dimension zero.

The original proof file remains 999 lines. There are no new challenge targets,
definitions in the target signatures, hypotheses, axioms, or production `sorry`s.
`BoxRellich.json` was unchanged. A direct comparison of the two old/new challenge
signatures confirmed that deleting ` (hp : p ≠ ⊤)` is their only change.

The two caller changes are exactly the required argument removals, in
`BoxSobolevRellich.lean` and `TimeSpaces/SimonCompactness.lean`. Their theorem
statements were not changed. The required `git grep -n "box_c1_rellich" -- lean
examples` found no other callers outside the defining file.

The challenge module text and both target docstrings now state the extended range.
The production module and target docstrings do likewise. Both vault notes update
their Statements, Proof ideas, Fidelity, and source discussion for the endpoint.
Their existing bibliography keys were retained. A dated entry in
`docs/SPEC_CHANGES.md` records the strengthened statements, ruling R12, both finding
folders, and the need for new audits; it records no approval.

Proof provenance and APIs:

- `norm_le_sum_coord` adapts this repository's
  `TorusLipschitz.norm_fderiv_smoothApprox_le` to `Pi.basisFun` and `norm_le_pi_norm`
  on the sup-normed coordinate space. It uses `ContinuousLinearMap.opNorm_le_bound`.
- `pointwise_bounds` uses `BoxEndpoint.enorm_le_eLpNorm_top_restrict_Icc` and
  `BoxEndpoint.continuousOn_partial` directly. `lipschitzOnWith_of_bound` applies
  Mathlib's `Convex.lipschitzOnWith_of_nnnorm_fderiv_le` on `convex_Icc`.
- `clamp`, `lipschitzWith_clamp`, and `clamp_of_mem` use Mathlib's `Set.projIcc`,
  `LipschitzWith.projIcc`, and the finite-product metric bounds. The restriction's
  clamped extension agrees pointwise on the box, hence almost everywhere for the
  restricted volume; `coeFn_toLp` identifies its class with the original `toLp`.
- `isCompact_family` adapts this repository's
  `TorusLipschitz.isCompact_lipschitz_family`, using
  `isClosed_setOfPred_lipschitzWith`, `LipschitzWith.uniformEquicontinuous`, and
  `BoundedContinuousFunction.arzela_ascoli₂` directly from Mathlib.
- The compact-image/subset argument follows this repository's
  `torus_rellich_compact_top`, using `compContinuousCLM` for the clamp and `toLp`
  for the ambient restricted measure. The zero-measure branch reuses the argument
  already in `BoxRellich.box_c1_rellich_totallyBounded`.

No Mathlib or TauCeti implementation was copied. No Armstrong or other external
implementation was adapted. The endpoint follows the task's specified argument.

The PDF skill was used to extract, render, and visually inspect the registered
source PDFs, read from the main checkout because this clone has no `literature/`:

- `literature/books/foundations/Brezis2011.pdf`;
  key `brezisFunctionalAnalysisSobolev2010`; SHA-256
  `1575d1bf37916451e25dcec1d683ba20818466b93bec56ec751eb7dbc647e21f`.
  Printed p. 263 is PDF page 278; pp. 284–286 are PDF pages 299–301
  (one-based). Printed p. 264/PDF 279 was also text-extracted.
- `literature/books/foundations/Evans2010.pdf`;
  key `evansPartialDifferentialEquations2010`; SHA-256
  `88d510234ece42191db68d3c78dfe3a2b98b247366bfbb09c549403b7a53d652`.
  Printed pp. 286–289 are PDF pages 301–304 (one-based).

Both hashes matched the registered copies. Brezis Theorem 9.16, printed p. 285,
includes the endpoint in its `p > N` case and derives it from Corollary 9.14 and
Arzelà–Ascoli. Here the classical mean value theorem supplies the Lipschitz bound.
Evans's numbered theorem on p. 286 states the subcritical result for `1 ≤ p < n`;
the p. 289 remark states the same-exponent embedding through infinity. Both numbered
theorems concern full Sobolev spaces on bounded open domains with `C¹` boundary.
The notes explicitly explain the box corners, globally `C¹` inputs, the separate
box proof, and the equivalence of open/closed boxes up to null boundary in positive
dimension. No extra source hypothesis was silently assumed in Lean.

Two minor source printing issues were found. As required by this packet, they are
listed here for later entry into `paper_registry/misprints/`, which is outside the
allowed paths:

- Brezis §9.1, printed p. 263, writes `p ∈ ℝ` together with `1 ≤ p ≤ ∞`.
  The intended exponent set is the extended interval `[1,∞]`, as confirmed by
  Proposition 9.1 and Corollary 9.14. This notation slip does not alter the endpoint
  theorem being formalized.
- Evans §5.7, printed p. 288, specifies `0 < θ < 1` in the interpolation step for
  `1 ≤ q < p*`. When `q = 1`, the formula needs `θ = 1`, or one uses the strong
  `L¹` convergence already established in (3). This proof-range slip does not
  affect the endpoint argument or require a formal statement change.

Validation was run sequentially, through the required `with-slot` command for every
Lean build/check. `seed-build` first copied the main checkout's compiled Lean.
The sandbox could not open the shared lock, and the helper printed its documented
fallback: `Can't reach the build slot at ~/WorkLocal/lean4mfg/build.lock
(Operation not permitted), so going ahead without it.` No lock or tooling was
modified, and no two build commands were started concurrently by this task.

The final build command was:

```bash
python3 tools/mfg.py with-slot --purpose "P-INFTY-BOX-RELLICH" -- lake build AnalysisBase.Sobolev.BoxRellich AnalysisBase.Sobolev.BoxSobolevRellich AnalysisBase.TimeSpaces.SimonCompactness Challenges.AnalysisBase.Sobolev.BoxRellich check_challenge check_axioms
```

It exited 0: `Build completed successfully (9082 jobs).` Earlier iterations caught
and fixed bounded-function notation scope, subtype-distance elaboration, and the
type annotation on an almost-everywhere equality. Remaining warnings are the
existing module-system warnings, replayed dependency lints, and the expected
`sorry` warnings in the independent challenge statements.

```bash
python3 tools/mfg.py with-slot --purpose "P-INFTY-BOX-RELLICH" -- lake exe check_challenge Challenges/AnalysisBase/Sobolev/BoxRellich.json
```

This exited 0 and printed:

```text
PASS AnalysisBase.Sobolev.box_c1_rellich_totallyBounded
PASS AnalysisBase.Sobolev.box_c1_rellich_subsequence
```

```bash
python3 tools/mfg.py with-slot --purpose "P-INFTY-BOX-RELLICH" -- lake exe check_axioms AnalysisBase.Sobolev.BoxRellich
python3 tools/mfg.py preflight
git diff --check
```

All exited 0. The axiom checker printed `check_axioms: OK (134 declarations)`.
Preflight printed:

```text
Pre-flight: no problems found. This doesn't compile anything: `mfg.py check` does.
```

The whitespace check printed nothing. Both strengthened
targets are implemented and challenge checked; the changed notes have not been
re-audited or approved by this task. A full project check and kernel replay were
not run, as the task reserves those for landing.

The handwritten notes are current. Their generated status/signature blocks still
describe the previous export and were deliberately not edited by hand; the packet
forbids `refresh` and changes to generated project-wide records. Normal collection
or landing must regenerate them. Both changed notes require new audits by the
other model families. No mathematical proof remains outstanding, and no proof
obstruction or uncertainty was found. The source printing issues above remain
report-only because of the path restriction. No source text was copied into the
repository, and no instruction outside this task found in repository data was acted on.

The requested commit could not be made. `git add` of the nine allowed files exited
128 with:

```text
fatal: Unable to create '~/WorkLocal/lean4mfg/delegated/P-INFTY-BOX-RELLICH/.git/index.lock': Operation not permitted
```

All nine files are left uncommitted on `work/P-INFTY-BOX-RELLICH`, as the user
authorized for this sandbox restriction. No push was attempted. Suggested commit
message: `feat(sobolev): include infinity in box Rellich compactness`, with trailer
`Agent: codex`.

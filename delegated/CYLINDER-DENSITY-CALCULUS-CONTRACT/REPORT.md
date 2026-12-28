# CYLINDER-DENSITY-CALCULUS-CONTRACT report

Date: 10 November 2026. Agent: codex.
Branch verified before reading or editing: `work/CYLINDER-DENSITY-CALCULUS-CONTRACT`.
The initial working tree was clean.

## Delivered

Added the three requested theorem notes, each with JSON-valued front matter, the exact
proved declaration name, definition links in the Statement, a proof idea, and source
comparisons in Fidelity:

- `vault/AnalysisBase/Sobolev/Cylinder-Sobolev-Test-Density.md`
- `vault/AnalysisBase/Sobolev/Cylinder-Test-Multiplier.md`
- `vault/AnalysisBase/Sobolev/Cylinder-Smooth-Chain-Rule.md`

Added `Challenges/AnalysisBase/Sobolev/CylinderDensity.lean` and its JSON configuration.
The three target signatures are copied verbatim from the production declarations in
namespace `AnalysisBase.Sobolev`:

- `cylinder_sobolev_test_density`
- `cylinder_test_multiplier`
- `cylinder_smooth_chain_rule`

The challenge imports only `Mathlib` and `AnalysisBase.Spec.Sobolev.Cylinder`.
Its transitive project imports exclude the solution module. All definitions required
by the signatures are available through this permitted surface; no definition was moved
or copied. Each target has exactly one `sorry` proof.

## Coverage and omissions

All three proposed headline results are proved in the production module and are included.
No requested note or headline result was omitted. The directional companion theorems
`hasWeakTimeDeriv_mul_c1PeriodicTest`, `hasWeakSpaceDeriv_mul_c1PeriodicTest`,
`hasWeakTimeDeriv_comp_c1`, and `hasWeakSpaceDeriv_comp_c1` are not separate targets:
their respective time and spatial conclusions are already paired in the two headline
calculus contracts. Private approximation lemmas and proof constructions are internal
implementation details and received no separate notes or challenges.

## Source verification and fidelity

Both canonical keys exist in `bibliography/mfgv10_nn.bib`:
`evansPartialDifferentialEquations2010` and `evansgariepy2015`. No key was invented or
added. The relevant pages were extracted and visually inspected in the owner's local
copies, read without modification:

- `literature/books/foundations/Evans2010.pdf` in the main checkout: §5.2.3,
  Theorem 1(iv), printed p. 261 (PDF p. 276), and §5.3.3, Theorem 3, printed p. 266
  (PDF p. 281).
- `literature/books/foundations/EvansGariepy2015.pdf` in the main checkout: §4.2.2,
  Theorem 4.4(ii) and its finite-measure remark, printed p. 153 (PDF p. 169).

The notes explicitly record these distinctions:

- Density has only first-order, componentwise convergence and globally extended periodic
  `C¹` approximants. Evans gives higher-order Sobolev approximation by functions smooth up
  to a Euclidean domain's boundary. The Lean statement does not assert `C∞` regularity.
- Multiplication assumes one integrable directional weak derivative pair at a time.
  Its periodic `C¹` multiplier need not have compact support or vanish at either time
  face. Evans gives a full multiindex Leibniz formula for a compactly supported smooth
  multiplier and a full Sobolev function.
- Composition likewise concerns directional `L¹` weak derivative pairs, with no exponent
  parameter or full Sobolev-membership conclusion. The scalar map is only `C¹`, with a
  globally bounded derivative. Finite cylinder measure permits a nonzero value at zero,
  as in the source's finite-measure remark.
- All three results allow every natural dimension and every real horizon. For `d = 0`
  there is no spatial coordinate; for `T ≤ 0` the cylinder measure is zero. The notes do
  not silently add a positive-horizon hypothesis.
- Classical derivatives are taken before descent through the spatial section. Bundled
  `C¹` regularity and the integrability requirements of the weak relations prevent junk
  derivative or integral values in the positive-time calculus assertions.

These are meaningful scope differences from the source theorems, rather than evidence
that the proved declarations are false. No additional mathematical defect was identified
while preparing the contracts. This preparation is not a recorded fidelity audit.

## Validation

- `lake build Challenges.AnalysisBase.Sobolev.CylinderDensity` passed. It was the only
  build target used, with no concurrent Lean builds. Lake built its required Spec/Domain
  prerequisites on the first invocation; the solution module was not built.
- An initial invocation caught a transcription-script delimiter error that truncated
  two signatures at a named argument. The extraction was corrected, every complete
  signature was compared verbatim against production, and the same challenge target
  then built successfully.
- Remaining build warnings are the expected three target `sorry` warnings and the
  existing Mathlib module-system advisory.
- Read-only checks using the project's note parser verified the exact required metadata,
  four sections, authorship, declaration mapping, challenge mapping, definition links,
  existing bibliography keys, and absence of generated sections or a `task` field.
- Checked challenge target/configuration agreement, exact signatures, line lengths,
  direct imports, and transitive import independence from the solution.
- A separate read-only review found no actionable statement, definition-link, or
  signature issues. `git diff --check` passed; new files were also checked directly
  for trailing whitespace.

No production proof, existing challenge, specification, interface, generated ledger,
book output, review record, or bibliography was changed. No `mfg.py check`, refresh,
whole-library build, audit, approval, landing, or push was run. Elaborated challenge
comparison and the remaining project gates are left to the landing process, as requested.

## Remaining uncertainty and scope

There is no unresolved omission or source-reference uncertainty for these three notes.
The new prose still awaits the project's independent fidelity and human review process;
no approval is claimed. Only the six authorized repository paths were changed.
No repository or source file was encountered that instructed work outside this task.

## Version control

The staging attempt failed with `Unable to create .../.git/index.lock: Operation not
permitted`. The sandbox blocks writes to `.git`, so all six new files remain uncommitted
on `work/CYLINDER-DENSITY-CALCULUS-CONTRACT`. No commit or push was made.

Suggested commit message: `docs(sobolev): add cylinder density and calculus contracts`,
with trailer `Agent: codex`.

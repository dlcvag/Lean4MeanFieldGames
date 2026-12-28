# MONOTONE-BROWDER-MINTY-CONTRACT report

Date: 2026-11-10
Agent: codex
Branch verified before other work: `work/MONOTONE-BROWDER-MINTY-CONTRACT`.

## Delivered

- `vault/AnalysisBase/Monotone/Browder-Minty-Surjective.md`, for
  `AnalysisBase.Monotone.browder_minty_surjective`.
- `vault/AnalysisBase/Monotone/Strictly-Monotone-Injective.md`, for
  `AnalysisBase.Monotone.strictly_monotone_injective`.
- `vault/AnalysisBase/Monotone/Strongly-Monotone-Inverse-Lipschitz.md`, for
  `AnalysisBase.Monotone.strongly_monotone_inverse_lipschitz`.
- `Challenges/AnalysisBase/Monotone/BrowderMinty.lean` and its `.json` configuration,
  containing all three targets, with signatures copied exactly from the proved module.
  Imports are limited to `Mathlib` and `AnalysisBase.Spec.Monotone.Basic`; each target
  has the intended `sorry` proof.

All three proposed results are proved in the module. No result was omitted, and no
signature needs a definition outside the permitted challenge import surface. Both
source keys already exist in the canonical bibliography. Notes have the requested
JSON-valued front matter and four sections, without a `task` field or generated content.
The Browder–Minty Statement links all three project definitions it uses.

No existing challenge or specification was changed, so no specification-change log
entry is needed. No proof was changed.

## Source fidelity and findings

Checked the local source books under
`literature/books/foundations/`:
`Brezis2011.pdf` and `Evans2010.pdf`. Source inspection covered Brezis's printed
pp. 138–140 and 483–484, and Evans's printed pp. 528 and 531–533.

- Brezis, Problem 31, Part B, Question 3, printed p. 484, assumes norm continuity
  and unshifted coercivity. Lean assumes scalar continuity along segments and the
  shifted coercivity formula at some base point. The note states the exact Lean
  condition and records the difference without asserting an equivalence of formulas.
  Reflexivity is surjectivity of the canonical bidual map; Lean adds no separate
  completeness hypothesis.
- Evans, Section 9.1, Theorem 3, printed pp. 531–532, is a nonlinear Dirichlet PDE
  existence theorem, not the literal abstract surjectivity statement.
- Evans's Theorem 4, printed p. 533, uses condition (20) on p. 532, a uniform positive
  quadratic bound despite its description as strict monotonicity. Lean's injectivity
  result assumes only positive pairing at distinct points. Brezis's Remark 8(a),
  printed p. 140, instead concerns a bounded linear coercive operator. The note
  distinguishes both source settings from the proved abstract result.
- The nonlinear Lipschitz-inverse result adapts the contraction argument of Brezis's
  Theorem 5.6, printed pp. 138–139. Remark 8(a,b), p. 140, gives injectivity and a norm
  lower bound in the linear case; Problem 31, Part B, Question 4, p. 484, gives a
  related bijectivity result for the identity plus a continuous monotone operator.
  None is the literal nonlinear quantitative statement, which is documented as an
  adaptation. Evans's PDE uniqueness theorem does not supply that inverse estimate.

No false or vacuous theorem was identified. The zero-space coercivity limit is harmless,
and the strong theorem's positive constant excludes division by zero. There are no
unresolved source-location or signature questions. These checks do not constitute a
recorded fidelity audit or human approval. No repository material was found directing
actions outside this task.

## Validation

- `lake build Challenges.AnalysisBase.Monotone.BrowderMinty` passed. This was the only
  Lean build command. Lake also built its specification dependency. Warnings were the
  expected three `sorry` targets and Mathlib's module-system import warning.
- A read-only Python check confirmed exact textual equality of all three signatures
  through `:= by`, matching JSON target names, permitted imports, valid bibliography
  keys, valid definition links, requested metadata/sections, and challenge line lengths.
- The project's `book.check_statement` accepted all three Statements. Their generated
  LaTeX compiled successfully with pdfLaTeX in a temporary directory. The standalone
  compilation reported only expected unresolved links to definition labels omitted
  from that temporary document and a first-run outline warning.
- Whitespace checks passed. Independent read-only reviews of the contracts and source
  comparisons found no remaining issues.

No full-library build, `mfg.py check`, `mfg.py refresh`, audit, approval, landing or push
was run. Full landing gates remain for the integration workflow.

## Commit status

The six allowed files are left uncommitted because this sandbox makes `.git` read-only.
The attempted `git add` failed with exit status 128: creating `.git/index.lock` was
not permitted. The intended commit is `feat(monotone): add Browder-Minty public contracts`,
with trailer `Agent: codex`. Nothing was pushed.

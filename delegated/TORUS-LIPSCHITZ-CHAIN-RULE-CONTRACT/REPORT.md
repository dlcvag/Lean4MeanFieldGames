# TORUS-LIPSCHITZ-CHAIN-RULE-CONTRACT report

Date: 2026-11-11

## Scope and deliverables

The first command, `git branch --show-current`, returned
`work/TORUS-LIPSCHITZ-CHAIN-RULE-CONTRACT`. The initial working tree was clean.

Created all three requested notes, each with JSON-valued front matter,
`authored_by: ["codex"]`, the four requested sections, no `task` field, and no generated
sections:

- `vault/AnalysisBase/Sobolev/Torus-Weak-Gradient-Zero-On-Level-Set.md`
- `vault/AnalysisBase/Sobolev/Torus-Weak-Gradient-Zero-On-Null-Preimage.md`
- `vault/AnalysisBase/Sobolev/Torus-Lipschitz-Chain-Rule.md`

Created `Challenges/AnalysisBase/Sobolev/TorusChainRule.lean` and its JSON configuration.
The challenge imports only Mathlib and `AnalysisBase.Spec.Sobolev.Torus`, uses the
solution's namespace, and copies the exact signatures of:

- `AnalysisBase.Sobolev.torus_gradient_eq_zero_on_level_set`
- `AnalysisBase.Sobolev.torus_gradient_eq_zero_on_null_preimage`
- `AnalysisBase.Sobolev.torus_lipschitz_chain_rule`

Each target has the required `sorry` proof. The configuration lists these three targets,
the solution module, and the three permitted axioms. This is a new challenge; no existing
challenge, specification, interface, or proof was changed. Final changes consist only
of the six allowed new files.

## Coverage and omissions

All three proposed headline results are proved in the module and are included. None
requires a definition outside the permitted specification/interface surface.

The module's intermediate `hasWeakDeriv_comp_lipschitz` and its construction API are
not separate proposed headlines. No additional note or target was created for them.
In particular, `value_compLipschitz` and `gradient_compLipschitz` mention the production
definition `compLipschitz`, which is outside `Spec/` and `Interface/`. It was neither
moved nor copied. The existential headline chain rule captures the value and gradient
identities without depending on that construction in its signature.

## Source and fidelity findings

Verified Evans and Gariepy, revised edition (2015), printed pp. 143–144 and 153–155,
using the registered local source PDF. Its SHA-256 matches the registry:
`97ae1246fec02b56b53f5e56af16cc4b8a760851d38b40a8facf8210cf14bbbc`.
The existing bibliography key `evansgariepy2015` is used in every note; no key is missing.

The notes explicitly record these distinctions:

- Theorem 4.4(iv), p. 153, is zero-set locality for finite exponents. The level-set
  theorem here allows any fixed real level and includes infinity, using the torus's
  finite measure to reduce to `W1p d 1` and subtract a constant.
- Null-preimage locality is not explicitly stated in Theorem 4.4. It is a strengthening
  proved in this module using the source's chain-rule/locality methods, with any
  Lebesgue-null set and no separate measurability assumption. Its exponent range also
  includes infinity. It does not assert that the preimage itself is null.
- Theorem 4.4(ii), p. 153, assumes a continuously differentiable scalar function with
  bounded derivative. The module extends the rule to arbitrary globally Lipschitz
  scalar functions, retaining finite exponents. The finite-measure remark on that page
  permits omission of the zero-at-zero assumption.
- The geometry is the normalized torus, with smooth periodic weak tests. The source
  uses open Euclidean domains and compactly supported continuously differentiable tests.
  The source keeps actual functions; the project uses native `Lp` classes and their
  representatives. Dimension zero and the coordinate quantifiers are documented.
- The chain-rule Statement defines the zero extension of the scalar derivative at
  nondifferentiability points, matching `deriv`. Null-preimage locality justifies its
  use; it is not a vacuous consequence of a default derivative value.

No false or vacuous headline statement was found during drafting. No repository or
source file encountered appeared to instruct work outside this task.

## Validation

- `lake build Challenges.AnalysisBase.Sobolev.TorusChainRule` passed. This was the only
  Lean build command. Lake built its needed specification/interface prerequisites;
  the solution module was not built. Warnings were the existing Mathlib module-system
  import warning and the three intended challenge `sorry` warnings.
- A direct text comparison verified that all three signatures, through `:=`, match
  the solution byte for byte. The project import closure excludes the solution module.
- The repository's note parser, bibliography loader, `book.check_statement`, and
  `book.fragment` accepted all three notes. All links resolve, both project definition
  notes are linked in every Statement, and metadata and challenge target names agree.
- JSON syntax, target count, Lean line lengths, and whitespace checks passed. The
  initial absolute-value display triggered the statement checker's table detection;
  using `\lvert` and `\rvert` fixed it, and all statement checks then passed.
- A temporary document using the project's book preamble and the three generated
  statement fragments compiled with pdfLaTeX. All three rendered pages were inspected:
  equations and text were legible, without clipping or overlap. Two minor overfull-line
  warnings remain in the opening paragraphs (5.79 pt for level-set locality and 8.36 pt
  for the chain rule). The preview and its auxiliary files are outside the repository.
- File-scope checks found changes only within the six-file allowlist.

No `mfg.py check`, `mfg.py refresh`, full library build, review, approval, audit record,
ledger regeneration, landing, or push was run. Formal challenge/proof comparison and
independent fidelity review remain for the normal landing and review process.

## Commit status

`git add` of the six allowed files failed because the sandbox blocks `.git` writes:
`Unable to create .../.git/index.lock: Operation not permitted`.
All six files are left uncommitted on `work/TORUS-LIPSCHITZ-CHAIN-RULE-CONTRACT`.
Nothing was pushed. A suitable commit message is
`docs(sobolev): add torus Lipschitz chain rule contracts`, with trailer `Agent: codex`.

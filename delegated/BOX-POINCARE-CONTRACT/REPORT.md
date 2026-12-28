# BOX-POINCARE-CONTRACT report

Date: 10 November 2026. Agent: codex.

## Completed

The initial branch check returned `work/BOX-POINCARE-CONTRACT`; the working tree
was clean. Read `AGENTS.md`, the task packet, the applicable plan sections, the
proposal, and the proved module. Changed only the six allowed files.

Added these notes, each for an existing public theorem:

| Note | Declaration in `AnalysisBase.Sobolev` |
| --- | --- |
| `Interval-C1-Poincare` | `interval_c1_poincare` |
| `Box-C1-Poincare-Face` | `box_c1_poincare_face` |
| `Box-C1-Poincare-Wirtinger` | `box_c1_poincare_wirtinger` |

Each note has JSON-valued front matter, `authored_by: ["codex"]`, the four required
sections, existing bibliography keys, and no task field or generated section.
The signatures use only Mathlib definitions, so no project-definition links are
missing and no definition needs moving or copying.

Added `Challenges/AnalysisBase/Sobolev/BoxPoincare.lean` and its JSON configuration.
The challenge imports only Mathlib and copies all three production signatures
exactly, in the original namespace, with `sorry` proofs. The configuration names
all three targets and the solution module `AnalysisBase.Sobolev.BoxPoincare`.
No production proof, existing challenge, `Spec/`, or `Interface/` file changed.

## Coverage and fidelity

No proposed headline result was omitted: all three are proved in the module.
Private helper results remain internal and receive no separate public contract.
Both source keys exist in `bibliography/mfgv10_nn.bib`.

The source pages were checked against text extraction and rendered images of
the local copies under the main checkout's `literature/books/foundations/`:

- `Brezis2011.pdf`, printed pp. 217–218 (PDF pp. 232–233): Proposition 8.13
  controls the full Sobolev norm for functions vanishing at both endpoints.
  The interval result here instead extracts the one-endpoint argument from its
  proof and controls only the function's Lp norm with explicit factor `b - a`.
  The face result applies that argument fibrewise. These distinctions are
  recorded rather than calling either result a literal restatement.
- `Evans2010.pdf`, printed p. 290 (PDF p. 305): §5.8.1, Theorem 1 assumes a
  bounded connected open domain with C¹ boundary. Boxes in dimension at least
  two have corners, so the present theorem is a separately proved box analogue,
  not the direct specialization suggested by the proposal. Its stronger
  function regularity, sum of coordinate derivative norms, and explicit
  nonoptimal constant are recorded. Both source results use finite exponents.

The Statements retain ambient C¹ regularity near the closed domains and every
boundary case. Zero side lengths give ambient measure zero; the box mean is
then zero. Dimension zero is different: the box is a singleton of volume one,
the function equals its mean, and both coordinate sums are empty. These are
explicit conventions, not an unacknowledged positivity assumption. Regularity
ensures that derivatives and integrals are genuine, and the norms are finite.

## Validation

- `lake build Challenges.AnalysisBase.Sobolev.BoxPoincare` passed. Its warnings
  were the three expected target `sorry` warnings and Mathlib's module-system
  import advisory. No other Lean build was run.
- A read-only Python check verified exact signature equality with production,
  the Mathlib-only import, complete target coverage, valid source keys, required
  front matter and sections, and the project's restricted Statement grammar.
- The repository's Statement converter and book preamble produced a temporary
  LaTeX PDF with all three statements and their bibliography. `latexmk` passed
  without LaTeX warnings or overfull boxes; the rendered pages were inspected.
  All temporary typesetting output was kept outside the repository.
- A second Codex agent independently compared the signatures and source pages,
  then reviewed the finished notes. It found no remaining discrepancy. This
  was consultation, not a recorded or cross-family fidelity audit.
- `git diff --check` passed; final scope inspection confirmed only the six
  authorized files were added.

Did not run `mfg.py check`, `mfg.py refresh`, a bare library build, review or
approval commands, or any landing or push command. General setup/build examples
in repository documentation were treated as background; the task's narrower
checking instructions were followed.

## Remaining status

No unresolved statement or source question was found. Formal fidelity review,
human approval where required, and the full landing gates remain for the normal
project workflow. The proposal and production docstrings retain their original
source descriptions because they are outside this packet's allowed paths.

Work is left uncommitted: staging the six allowed files failed with
`Unable to create '.git/index.lock': Operation not permitted`, confirming the
sandbox's read-only Git metadata restriction. Nothing was pushed. Suggested
commit message:

```text
feat(sobolev): add public contracts for box Poincare inequalities

Agent: codex
```

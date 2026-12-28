# MFG-SYSTEMS-FIRST-THEOREMS report

Date: 20 November 2026. Agent: codex.

## Result

Completed `docs/proposals/MFG-SYSTEMS-FIRST-THEOREMS.md`, proposing ten public
theorems beginning with Lasry–Lions stationary torus density uniqueness. Each
has a mathematical contract with hypotheses and setting, canonical source
keys, existing declaration dependencies, actual or prospective paper-package
uses, missing work, and non-vacuity considerations. The three existing
Hamiltonian challenge contracts are retained. No Lean signatures were added;
all proposed contracts are explicitly marked not compiled.

Uniqueness keeps its canonical home in `MFG/Uniqueness`, as the book map
requires, with Systems introducing the hypotheses and cross-referencing the
capstones. The proposal distinguishes existing proof bodies, absent public
interfaces, queued challenges, and review status. It does not claim new
proofs or verified current compilation.

Only the proposal and this report were changed. No push, landing, approval,
review, audit record, budget change, dependency change, or build was attempted.

## Reading and checks

- The first command was `git branch --show-current`; it returned exactly
  `work/MFG-SYSTEMS-FIRST-THEOREMS`. The initial working tree was clean.
  The source snapshot was `e3e3c20710579cd7a9f59063d5dc78da81f46990`.
- Read `AGENTS.md`, the task packet, the relevant plan rules including §14,
  `book.md`, and `book/structure.toml`.
- Inventoried all 20 MFG Lean source files and read the relevant uniqueness,
  pairing and supporting definitions/statements. Read all three MFG vault
  notes, their challenge/configuration and ledger evidence.
- Inspected all five example packages, including READMEs, Spec/challenge
  structure and relevant proofs. In particular, compared FGU/draft convexity,
  growth, operator monotonicity, transport, mass and energy arguments. Read
  supporting torus, integration-by-parts and convexity APIs as needed.
- Used three read-only parallel investigations for library inventory, paper
  reuse and source verification; two subsequently reviewed the draft. No
  sub-agent edited a file or ran a build/test command.
- Checked all six citation keys used in the proposal against
  `bibliography/mfgv10_nn.bib`. The initially considered key for the draft failed this
  check because it exists only in `bibliography/proposed.bib`; it was removed
  as a citation. The draft remains package evidence and a proposed consumer.
- Consulted primary FGU arXiv v3 HTML and GU arXiv v1 PDF, with equation and
  version locators recorded in the proposal. Checked original Lasry–Lions
  bibliographic metadata and the GPV publisher contents, without claiming
  unavailable original full-text/theorem-number verification.
- A read-only Python text check passed for the ten numbered targets, all six
  canonical citation keys, explicit repository file references, balanced math
  delimiters and absence of control characters. Checked whitespace and final
  changed-file scope separately. These are document checks, not Lean tests.

No `lake`, `lean`, `mfg.py` command, or test suite was run. This intentionally
leaves elaboration, kernel checking, independent challenge checking and
source-to-formal-statement audits for later authorized work.

## Assumptions and remaining uncertainty

- Existing proof bodies and module comments were read as source evidence.
  They were not treated as proof that the current checkout compiles or that
  the theorems have passed their independent challenges or current reviews.
- The proposed public wrappers use genuine derivatives, explicit classical
  regularity or integrability, and the existing hybrid torus model. Their
  elaboration and exact conversion APIs remain untested. In particular,
  restricted-density coupling extensions, a.e. representative linearity,
  gradient/supporting-plane conversions and norm/exponent changes need proofs.
- The classical uniqueness contracts apply to smooth subclasses. They do
  not establish FGU/draft weak-solution uniqueness or GU's BV value/density
  results. GPSM15/16 currently contain parameter lemmas only, so their
  system-level reuse is prospective.
- The shared operator and energy contracts isolate integral cancellation;
  they do not assert boundedness of a dual operator from integrability alone,
  or allow nonsmooth values to be tested in a smooth-test equation without
  an extension argument. Discrete reuse is through admissible-test helper
  lemmas, not by pretending a finite-element test class is the full Sobolev
  or classical test class.
- All three registered FGU/draft/GU TeX source paths are absent in this clone.
  Public FGU/GU texts were available, but exact registered-source hash/diff
  verification was not possible. The GU registry says its newer snapshot
  changes wording only; that claim was recorded, not independently proved.
  the draft's manuscript labels remain checked only through its registry and code.
- Original Lasry–Lions full-text access failed and full GPV text was not
  available. Their exact printed theorem/page correspondence remains open;
  the proposal identifies the repository's GPV pagination as version-specific.
- This proposal does not register a review or alter an existing statement.
  Later public promotion will need the prescribed independent challenge,
  definition notes, interface placement, change log and review process.

## Findings that changed the proposal

- The overview that says MFG has no Lean is stale: this clone contains 20 MFG
  files, including the requested stationary uniqueness proof. The draft's README
  likewise understates its existing supporting proofs. The proposal therefore
  emphasizes public promotion and extraction, rather than re-proving them.
- The three Systems notes remain queued, with lapsed review leases. Their
  configured solution module does not exist. They were not described as proved.
- No example imports MFG yet. FGU/draft have explicitly documented duplicated
  convexity and monotonicity proofs, making those strong extraction targets.
- At zero density, one cannot cancel the density factor to obtain momentum
  convexity. The queued theorem requires the separate continuity argument.
  The two-sided growth hypotheses are inconsistent for `0 < C < 1`; the
  proposal flags these vacuous parameter cases while preserving the contract.
- FGU's chosen `Lp` representatives are linear only a.e., and its regularized
  mass equation retains a nonlinear Sobolev-regularizer correction. The draft has
  a different correction. Those distinctions are now explicit.
- Source numbering has drifted: the draft's operator lemma is numbered differently
  in its registry and code, FGU v3 differs from some comments, and the GU
  notes cite an older snapshot. Stable labels and source versions are retained.
- The draft bibliography entry is not canonical, despite the registry using it.
  No bibliography file was changed and no new key was invented.

Package READMEs contain directions to run builds or book generation, which
would be outside this task. They were treated as documentation and not
executed. No other apparent attempt to redirect the task was encountered.

## Commit status

Both files are complete and **left uncommitted**. Staging exactly the two
authorized paths failed with exit code 128:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox blocks `.git` writes, as anticipated by the task. No commit was
created and nothing was pushed. Suggested commit message for the external
commit-worker is `docs(mfg): propose first public systems theorems`, with
trailer `Agent: codex`.

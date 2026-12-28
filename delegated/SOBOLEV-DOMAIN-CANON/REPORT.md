# SOBOLEV-DOMAIN-CANON report

Date: 2026-11-05. Branch verified first: `work/SOBOLEV-DOMAIN-CANON`.

Completed `docs/proposals/SOBOLEV-DOMAIN-CANON.md`: exact definition comparisons
for all four pinned sources; a complete Mathlib-only proposed Domain specification;
28 definition-note mappings; 29 bridge contracts with proof provenance; measured
TauCeti port inventories and packet split; and two owner decisions about norm and
endpoint naming conventions. The recommendation retains TauCeti's scalar graph
spaces on Euclidean open sets, with Banach-valued weak differentiation.

Validation:

- The complete proposed Spec and all 29 bridge types compile at Lean/Mathlib
  v4.35.0 with explicit-binder settings, `LEAN_NUM_THREADS=4`, one Lean process
  at a time. No full build was run.
- TauCeti/ERL/DeGiorgi source-form contracts use transparent definition fixtures;
  their upstream packages were not compiled. EllipticPDE contracts use actual
  compiled declarations from the existing read-only compatibility probe, at the
  same Mathlib revision. All torus/cylinder imports were compiled individually
  into `/tmp` from unchanged repository sources.
- These are definition/signature checks, not proofs of the bridge propositions.
  Independent read-only reviews checked source quotations and mathematical
  fidelity, including endpoint, empty-domain, dimension-zero and periodic-seam cases.
- All proposed code and reproduction instructions are in the proposal; temporary
  files and logs are under `/tmp/sobolev-domain-canon/`.

Important findings and remaining uncertainty:

- TauCeti's bundled W1p/Wkp are scalar. Its higher-order operator graph norm is
  generally not Hilbert at p=2; only H¹ gets the usual energy norm here.
- W₀ at infinity is strong norm closure of smooth compactly supported functions,
  not every zero-trace Lipschitz function. The proposal preserves that convention.
- EllipticPDE's H1Graph is ambient; W12 membership must accompany its bridge.
  DeGiorgi's arbitrary measure affects Lp membership while weak derivatives still
  use volume, so the proposed bridge specializes to volume.
- The existing box material is classical C¹ theory, not a bundled box Sobolev
  space. Bridges start from the actual classical/weak-coordinate statements.
- The zero-boundary presentation needs smooth-lift existence and value injectivity
  to identify it with TauCeti's range closure. Those explicit bridge obligations
  remain for phase B′; elaboration alone does not establish them.
- TauCeti's local snapshot lacks 11 core helper modules, growing to 21 in the
  Meyers–Serrin file closure. Retrieval attempts failed. Available core totals are
  12 files / 4,668 lines; the larger closure is 30 / 9,627. These are not complete
  declaration closures. No post-v4.35 API is needed by the proposed definitions;
  compatibility of the source proofs remains untested. Wkp/Basic has 499 lines,
  correcting the survey's 615.

Only the two authorized Markdown files were changed. No source code, dependency,
Spec, challenge, vault note, bibliography, review record or ledger was changed.
No new bibliography key is needed: existing Evans/Brezis/Adams keys are used;
software credit is recorded by repository, author and pinned commit. No source
comment asking for actions outside this task was encountered. Nothing was pushed.

Documentation scope/whitespace checks passed. Commit status: **uncommitted**.
`git add` failed because the sandbox could not create `.git/index.lock`
(`Operation not permitted`). No commit was attempted after staging failed, and no
permission escalation or push was attempted.

# ELLIPTIC-PORT-PROBE report

Completed 5 November 2026 on `work/ELLIPTIC-PORT-PROBE`.

Wrote [the port probe](../../docs/ELLIPTIC_PORT_PROBE.md), covering all seven
requested sections: build diagnoses; all 117 README rows and exact import sets;
overlap classifications; definitions/fidelity risks; spatial versus abstract
generality; file sizes; and 30 revised packet proposals with the eight queued-task
dispositions. Only the two authorized Markdown files were changed.

Main findings:

- The raw log has **72 built, 8 failed, 134 skipped**, correcting the summary's
  71-built count. There are 55 source error diagnostics; the 56th error line is the
  final build-failed message. The probe's additional `autoImplicit = false`
  explains most failures. Module syntax works; a stripped build was not tested.
- The source contains **214 files / 48,970 lines**. The literal headline union is
  **187 files / 44,086 lines**; 27 files are outside it. No file exceeds 1,000 lines.
- Reuse our Kolmogorov–Riesz, Lyapunov and reflexive weak-compactness results.
  Mathlib supplies several primitives and smooth GNS/Lax–Milgram/spectral cores;
  open-domain Sobolev graphs and their weak calculus still need a port.
- Review the three weak-derivative encodings, compact support inside the domain,
  integrability and p=∞ carefully. H⁻¹ prose has a sign mismatch with its pairing.
  The operator's transport drift is not directly conservative Fokker–Planck drift.
  Unshifted c≥0 existence also requires zero drift.
- Literal phase order does not follow source dependencies. Extract interfaces and
  split mixed files; bring embedding/extension slices forward where required.
  Boundary H² and Schauder estimates are not proved by this source.
- Most queued tasks retain distinct torus, ACL, Lipschitz/trace or Hölder-space
  scope. Replace overlapping proof work without silently dropping those targets.

Verification used read-only source/log inspection and standard-library scripts.
A separate read-only reviewer independently checked all 117 headline mappings,
214 inventory entries, 84 headline-root closure sets, phase counts, and the
187-file union. Another review checked all 38 Analysis/Poincare/Sobolev
classification rows and the positive Mathlib claims. The 28 proof/reference
packet groups partition all 214 files exactly once; the two Spec rows deliberately
overlap source containers. No Lean or Lake process, project build, or test suite
was run, as the task forbids compilation.

Uncertainties: file-import closures overestimate declaration dependencies;
adapter fixes, narrowed imports and output-size ranges remain uncompiled proposals.
Skipped modules may reveal further failures. This is not a passing fidelity audit.
The external source snapshot lacks `.git`, so its stated commit identity relies
on the supplied provenance; the installed Mathlib HEAD was read directly.

Instruction-like material encountered included upstream build/lint commands, the
broader plan's compile/strip directions, and other queued TASKs' branch/write/build
instructions. These were treated only as reference data and were not followed.

Commit status: `git add` failed because the sandbox could not create
`.git/index.lock` (`Operation not permitted`). Both files remain uncommitted.
No push or landing was performed.

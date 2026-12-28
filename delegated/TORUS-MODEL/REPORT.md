# TORUS-MODEL report

Date: 2 November 2026. Agent: Codex. Branch verified: `work/TORUS-MODEL`.
Baseline: `41f4a643addd39aa0273eb3527a68fae59d6f144`.

Recommendation: keep the hybrid model provisionally. The compiled consumer test
supports native torus Lp classes with periodic Euclidean calculus.
See `docs/TORUS_MODEL.md` for all five requested comparisons and proposed public APIs.

Delivered:

- Full arbitrary-dimensional cell integration by parts through coordinate Fubini,
  including actual integrability of the products.
- Native L1 weak derivatives, representative invariance, uniqueness, test-product
  integrability, classical compatibility and the equivalent Haar test equation.
- Group/Euclidean convolution compatibility for cell-supported kernels, genuine
  smooth convolution for continuous inputs, normalized nonzero kernel witnesses,
  and native finite-p approximation by an explicit sequence of translation averages.
- Compiled stationary strong/weak solution concepts, Euclidean momentum/norm bounds,
  and a measured short-proof comparison: zero carrier conversions natively, three
  norm-bridge rewrites to display the same estimate on Euclidean lifts.

Remaining: no identification of Lp-valued averages with pointwise convolution for
arbitrary Lp data, no all-space local-integrability bridge for their Euclidean lifts,
and no resulting smooth-density theorem. General kernels crossing cell seams need
lattice-sum periodization. Distance kernels used in the explicit approximation are
continuous, not claimed smooth. Cylinder traces remain outside this task.

The candidate paper definitions deliberately use L1 inputs, essential positive
lower bounds, an actual zero-mass Hamiltonian limit, and integrable weak variational
expressions. No equivalence to the old specifications or headline theorem proof is
claimed. All existing specifications are unchanged.

Validation:

- `python3 tools/mfg.py doctor`: PASS.
- `lake build`: PASS; `lake build Challenges`: PASS.
- `lake exe check_axioms AnalysisBase.Domains.TorusModel`: PASS, 65 declarations.
- `lake exe check_axioms AnalysisBase.Domains.TorusWeakDerivative`: PASS, 190 declarations.
- `lake exe check_axioms AnalysisBase.Domains.TorusSmoothing`: PASS, 92 declarations.
  Counts include imported project declarations and generated structure declarations.
- `python3 -m unittest discover -s tests`: PASS, 224 tests.
- Full `python3 tools/mfg.py check`: PASS in a disposable checkout with byte-identical
  Lean sources. Axiom gate: 376 declarations; coherence: 46 notes, 0 problems. Both
  book editions generated successfully there; no generated files were copied back.
- Lean files: 621, 691 and 291 lines; all lines within 100 columns. No new proof
  holes or prohibited features. Remaining build warnings concern Mathlib's module
  convention and existing specifications/challenge placeholders.

Only the five allowed files are modified. Ports retain source attribution in the
Lean files and detailed provenance in the design report. A central `NOTICE.md`
entry is deferred because that file is outside the task allowlist. Repository
reference material was used as mathematical data; no unrelated instructions were
acted on. No push or landing is performed.

## Commit blocked by the session sandbox

`git add` failed with:

```text
fatal: Unable to create '.../TORUS-MODEL/.git/index.lock': Operation not permitted
```

The session permits the five source/report files but denies writes to `.git`, and
permission escalation is disabled. No commit was created; the five files remain
unstaged. Run the following in this checkout from a terminal with Git write access:

```bash
git add -- lean/AnalysisBase/Domains/TorusModel.lean \
  lean/AnalysisBase/Domains/TorusWeakDerivative.lean \
  lean/AnalysisBase/Domains/TorusSmoothing.lean \
  docs/TORUS_MODEL.md delegated/TORUS-MODEL/REPORT.md
git commit -m "feat(domains): validate the hybrid torus model" -m "Agent: codex"
```

The branch remains `work/TORUS-MODEL`. Do not push.

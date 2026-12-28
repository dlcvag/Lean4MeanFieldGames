# P-INFTY-TORUS-MORREY report

Date: 5 December 2026. Agent: codex.

The initial branch check printed `work/P-INFTY-TORUS-MORREY`. Only the eight paths
authorized by the packet were changed. No push, landing, audit, approval, objection,
refutation, full check, refresh, or dependency update was run.

## Result

`AnalysisBase.Sobolev.torus_sobolev_embedding_ge_dim` now includes the target exponent
`r = ⊤` whenever `(d : ℝ≥0∞) < p`, including `p = ⊤`. It proves both `MemLp` at the
target exponent and the bound by a positive constant times the Sobolev graph norm.
The critical case `p = d ≥ 2`, `r = ⊤` remains excluded.

- `lean/AnalysisBase/Sobolev/TorusMorrey.lean` proves `torus_morrey_smooth`. It uses
  the specified bump with inner radius `d + 1` and outer radius `d + 2`, applies
  `morrey_inequality_c1`, and controls the cutoff and its derivative by the same
  finite lattice cover. The torus section lies where the bump is one. The new
  module has 335 lines and imports Mathlib, MorreyC1, and TorusDensity only.
- `lean/AnalysisBase/Sobolev/TorusSobolevEmbedding.lean` extends that smooth bound
  using the existing private density lemma with target exponent `⊤`. For input
  exponent `⊤`, it lowers to `q = ENNReal.ofReal (d + 1)` and transfers the result
  through `value_monoExponent` and `norm_monoExponent_le`. The old finite-target
  proof body is unchanged. This module has 805 lines.
- The two existing callers pass `Or.inl` around their old finite-target hypotheses.
  The box theorem's statement and range are unchanged. The caller search found
  no other uses in `lean/` or `examples/`.

## Adapted and duplicated material

All copied proof material comes from this project's
`lean/AnalysisBase/Sobolev/TorusSobolevEmbedding.lean`; nothing was ported from
Mathlib, TauCeti, or an external project.

- Copied private helpers: `E`, `norm_le_add_one_of_mem_euclideanCell`,
  `norm_fderiv_le_sum_partialDeriv`, `latVec`, `cellIcoSet`, and
  `measurableSet_cellIcoSet`.
- `coverIndices` extracts the existing subcritical proof's finite set `F`.
  `eLpNorm_le_card_mul_of_cover` adapts its `hpointwise`, `hdf_lp`, and translated
  indicator argument into one lemma used for both the scalar cutoff and its
  operator-valued derivative.
- `eLpNorm_cell_majorant_le` adapts its `hG_lift` and `hG_cell`, including the value
  and coordinate derivative bounds by `Torus.ofSmooth`'s graph norm.
- The cutoff construction and product-rule bound adapt the subcritical proof's
  bump construction and `hdf_bound`. Morrey replaces its Gagliardo–Nirenberg step.
- The density helper, `smoothSub`, and `ofSmooth_smoothSub` were reused in their
  original module, without copying or changing them. No proof of the subcritical
  embedding was refactored. Consolidating the duplicated geometry is future work.

## Challenge and note

The only challenge signature change is the authorized replacement
`hr_top : r ≠ ⊤` by `hr_top : r ≠ ⊤ ∨ (d : ℝ≥0∞) < p`. The theorem name, other
hypotheses, conclusion, and challenge JSON are unchanged. The challenge and
implementation module descriptions and target docstrings describe the endpoint.

The note's summary, Statement, Why it matters, Proof idea, and Fidelity describe
the proved endpoint, the cutoff/lattice/Morrey argument, and the finite-exponent
reduction at `p = ∞`. Its critical log-log counterexample is retained, with its
relationship to the printed example clarified. Codex was added to `authored_by`.

The dated `docs/SPEC_CHANGES.md` entry names the objecting comparison, ruling R15,
the exact strengthening, the critical exception, and both callers. It records no
approval. No audit was recorded; this version needs fresh audits.

## Source verification and qualifications

Read the formulas in the registry's Brezis (2011) PDF,
`literature/books/foundations/Brezis2011.pdf` in the main checkout, including visual
inspection of printed pp. 281–287 (PDF pp. 296–302). No statement or proof text was
copied into the repository.

- Theorem 9.12, printed pp. 282–283, gives the whole-space supremum and Hölder
  estimates. The torus norm bound is a project lemma obtained by the cutoff and
  lattice cover, not a printed torus theorem. Hölder regularity is not claimed by
  the new torus target.
- The density step is for finite input exponent. The Euclidean supremum bound at
  input exponent `∞` follows directly from its Sobolev norm. The requested Lean
  route on the probability torus uses `W^{1,∞} → W^{1,d+1}` before density.
- Corollary 9.14, printed pp. 284–285, obtains domain estimates through extension
  and the preceding Euclidean embeddings; it does not itself print the torus
  argument.
- Remark 16, printed pp. 286–287, uses a logarithmic-power example. The retained
  log-log example is a valid variant: its critical derivative integral near zero
  is proportional to `∫ dt / (t (log(1/t))^d)`, finite for `d ≥ 2`.
- No definite source misprint was found. In particular, a prime lost by PDF text
  extraction in a Hölder exponent was present in the rendered formula.

## Validation and remaining work

The generated formal-status block in the note was left byte-for-byte unchanged,
as required by its generated ownership and the packet's prohibition on `refresh`.
It still displays the old signature and needs regeneration by the normal project
gates. The new statement requires fresh audits. No unresolved mathematical
obstruction was found.

`python3 tools/mfg.py seed-build` copied the main checkout's compiled Lean. Each
Lake command below was run sequentially from the clone root through
`python3 tools/mfg.py with-slot --purpose "P-INFTY-TORUS-MORREY" --`.

1. Preliminary build:
   `lake build Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding check_challenge check_axioms`
   — exit 0, `Build completed successfully (9061 jobs).`
2. Full targeted build:

   ```text
   lake build AnalysisBase.Sobolev.TorusMorrey \
     AnalysisBase.Sobolev.TorusSobolevEmbedding \
     AnalysisBase.Sobolev.BoxSobolevEmbedding \
     MFG.TimeDependentExistence.SecondOrderComplements \
     Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding check_challenge check_axioms
   ```

   The first attempt compiled TorusMorrey, then failed because the integration
   referred to the nonexistent `mul_le_mul_left'`. Replacing it with
   `mul_le_mul' le_rfl`, removing an instance-style warning, and wrapping three
   long lines in the new module resolved the diagnostics. The final invocation
   exited 0: `Build completed successfully (9096 jobs).` Remaining warnings are
   the repository's Mathlib module-system warnings, existing warnings in caller
   dependencies and SecondOrderComplements, and the challenge's intentional
   target `sorry`s. The new proof module has no proof-specific warnings.
3. `lake exe check_challenge Challenges/AnalysisBase/Sobolev/TorusSobolevEmbedding.json`
   — exit 0:

   ```text
   PASS AnalysisBase.Sobolev.torus_sobolev_mono_exponent
   PASS AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical
   PASS AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical_le
   PASS AnalysisBase.Sobolev.torus_sobolev_embedding_ge_dim
   PASS AnalysisBase.Sobolev.torus_sobolev_embedding_dim_one
   ```

4. `lake exe check_axioms AnalysisBase.Sobolev.TorusSobolevEmbedding`
   — exit 0: `check_axioms: OK (571 declarations)`.
5. `python3 tools/mfg.py preflight` — exit 0:
   `Pre-flight: no problems found. This doesn't compile anything: mfg.py check does.`
6. `git diff --check` — exit 0. A separate path check confirmed that exactly the
   eight authorized paths changed; the generated note block is unchanged; both
   new/expanded torus modules are below 1,000 lines and at most 100 columns.

Sandbox limitation: seeding and all `with-slot` invocations reported
`Can't reach the build slot at ~/WorkLocal/lean4mfg/build.lock
(Operation not permitted), so going ahead without it.` This is the tool's
built-in sandbox fallback. No lock path or token was changed. Our Lake commands
were sequential, but the tool could not enforce the shared machine lock.

## Commit status

The work is **uncommitted**. Staging the eight authorized paths failed with
exit 128:

```text
fatal: Unable to create '.../P-INFTY-TORUS-MORREY/.git/index.lock': Operation not permitted
```

No push was attempted. Suggested commit subject:
`feat(sobolev): prove the supercritical torus Morrey endpoint`, with trailer
`Agent: codex`.

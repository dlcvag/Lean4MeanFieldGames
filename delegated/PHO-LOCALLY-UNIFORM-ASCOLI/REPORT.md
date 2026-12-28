# Report: PHO-LOCALLY-UNIFORM-ASCOLI

Clean room: I did not consult na0b/phigherorder-lean in any form.

## Summary of Implementation

Implemented the diagonal locally uniform Arzelà–Ascoli theorem (with eventual `n ≥ N` hypotheses on compact sets) and the uniform-margin compactness lemma in `lean/AnalysisBase/FunctionalAnalysis/LocallyUniformAscoli.lean` (namespace `AnalysisBase.FunctionalAnalysis`), documented in `docs/proposals/PHO-LOCALLY-UNIFORM-ASCOLI.md`.

1. **Diagonal extraction (`exists_diagonal_subseq`):** Extracts a single strictly increasing subsequence `φ : ℕ → ℕ` for a family of predicates `P m σ` closed under further subsequence extraction and tail truncation.
2. **Locally uniform Arzelà–Ascoli:**
   - `exists_subseq_tendstoUniformlyOn_of_isCompact`: compact-domain Arzelà–Ascoli assuming equicontinuity on `K` and pointwise compact containment for `n ≥ N`.
   - `exists_subseq_tendstoUniformlyOn_compact`: diagonal exhaustion over `CompactExhaustion.choice X`, returning `StrictMono φ`, `Continuous g`, and `TendstoUniformlyOn (fun i => f (φ i)) g atTop K` for every compact `K`.
   - `exists_subseq_tendstoUniformlyOn_isOpen`: open-subset version `W ⊆ E`, returning `ContinuousOn g W` and uniform convergence on every compact `K ⊆ W`.
   - `uniformEquicontinuousOn_iff_dist`, `exists_subseq_tendstoUniformlyOn_of_uniformEquicontinuousOn`, `exists_subseq_tendstoUniformlyOn_of_proper_ball`, and `exists_subseq_tendstoUniformlyOn_of_proper_normed`: metric/proper specializations matching both `dist (f n x) y₀ ≤ A` and `‖f n x‖ ≤ A` with uniform `ε–δ` equicontinuity for `n ≥ N`.
3. **Uniform margin:**
   - `exists_pos_sublevel_subset_of_lowerSemicontinuousOn`: for `K` compact, `U` open, `F : X → ℝ` lower semicontinuous on `K`, and `{z ∈ K | F z ≤ c} ⊆ U`, yields `δ > 0` with `{z ∈ K | F z ≤ c + δ} ⊆ U`.
   - `exists_pos_sublevel_subset_of_continuousOn`: specialization to continuous nonnegative `F` with `{z ∈ K | F z = 0} ⊆ U`.

## Generalizations and Reuse

- **Generalizations:** `exists_subseq_tendstoUniformlyOn_compact` applies to any `[WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]` and `[UniformSpace Y] [T2Space Y] [IsCountablyGenerated (𝓤 Y)]`; `exists_subseq_tendstoUniformlyOn_isOpen` applies to any open `W ⊆ E` with `[LocallyCompactSpace E] [SecondCountableTopology E]`; `EquicontinuousOn.continuousOn` removes any separate continuity hypothesis on `fₙ` (`n ≥ N`); and `exists_pos_sublevel_subset_of_lowerSemicontinuousOn` weakens continuity to `LowerSemicontinuousOn` at any threshold `c : ℝ`.
- **Reused from Mathlib / existing library / TauCeti:** Reused `ArzelaAscoli.isCompact_closure_of_isClosedEmbedding`, `CompactExhaustion.choice`, `ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn`, `IsCompact.tendsto_subseq`, `TendstoUniformlyOn.continuousOn`, `LowerSemicontinuousOn.exists_isMinOn`, and `IsCompact.diff`. `TauCeti/Topology/ContinuousMap/Ascoli.lean` and `TauCeti/Topology/EMetricSpace/Ascoli.lean` were checked and not imported (`AnalysisBase` does not import TauCeti). `lean/AnalysisBase/FunctionalAnalysis/AscoliArzela.lean` covers only compact metric `C(K, ℝ)` sets without subsequence extraction, exhaustion, or uniform margin.

## Changed Files and New Definitions

- `lean/AnalysisBase/FunctionalAnalysis/LocallyUniformAscoli.lean` (created; 365 lines, max line length ≤ 100 columns)
- `docs/proposals/PHO-LOCALLY-UNIFORM-ASCOLI.md` (created; all 10 verbatim signatures)
- `delegated/PHO-LOCALLY-UNIFORM-ASCOLI/REPORT.md` (this report)

No new definitions (`0` new `def` or `structure` declarations), and `bibliography/proposed.bib` needed no edits (`evansPartialDifferentialEquations2010` and `brezisFunctionalAnalysisSobolev2010` already exist in `bibliography/mfgv10_nn.bib`). Nothing from the task brief is left unproved.

## Checks

All builds and axiom checks were run through `python3 tools/mfg.py with-slot --light`:

- `python3 tools/mfg.py with-slot --light --purpose "build LocallyUniformAscoli and check_axioms" -- lake build AnalysisBase.FunctionalAnalysis.LocallyUniformAscoli check_axioms`: exited 0 (`Build completed successfully (9053 jobs).`), zero errors, only the standard `import Mathlib` module-system warning.
- `python3 tools/mfg.py with-slot --light --purpose "check axioms for LocallyUniformAscoli" -- lake exe check_axioms AnalysisBase.FunctionalAnalysis.LocallyUniformAscoli`: exited 0 (`check_axioms: OK (15 declarations)`).
- Line length & hygiene: `365` lines, `0` lines over 100 columns; static hygiene scan clean.
- `docs/proposals/PHO-LOCALLY-UNIFORM-ASCOLI.md`: verified all 10 fenced Lean signatures match `lean/AnalysisBase/FunctionalAnalysis/LocallyUniformAscoli.lean` verbatim in order.
- `python3 tools/mfg.py preflight`: `Pre-flight: no problems found. This doesn't compile anything: mfg.py check does.`

## Unsure

- Full `python3 tools/mfg.py check` was not run per `AGENTS.md` ("Don't run a full `mfg.py check` on a branch before landing it on this machine").
- `literature/` is not present in delegated clones, so citations `evansPartialDifferentialEquations2010` and `brezisFunctionalAnalysisSobolev2010` were verified against `bibliography/mfgv10_nn.bib` rather than reading the PDFs here.

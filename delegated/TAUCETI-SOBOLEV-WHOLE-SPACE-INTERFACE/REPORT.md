# Report: TAUCETI-SOBOLEV-WHOLE-SPACE-INTERFACE

## Summary of Results and Verdicts

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (`Evans2010.pdf`, Chapter 5; PDF offset +15 near p. 265).
Interface file: [SobolevWholeSpace.lean](~/WorkLocal/lean4mfg/delegated/TAUCETI-SOBOLEV-WHOLE-SPACE-INTERFACE/lean/AnalysisBase/Interface/SobolevWholeSpace.lean) (`namespace AnalysisBase.Sobolev`).

| Evans Result | Printed Page | Verdict | Restated Declarations | Upstream TauCeti Declarations |
|---|---|---|---|---|
| §5.3.2, Theorem 2 (Global interior smooth approximation / Meyers–Serrin) | p. 265 | **more general** | `exists_contDiffOn_approximation`, `dense_contDiffOn_representatives` | `TauCeti.Wkp.exists_contDiffOn_approximation`, `TauCeti.Wkp.dense_contDiffOn_representatives` (`Wkp/MeyersSerrin.lean`) |
| §5.3.3, Theorem 3 (Global approximation smooth up to $C^1$ boundary) | p. 266 | **absent** | — | None found in `Wkp/` or `W1p/` |
| §5.6.1, Theorem 1 (Gagliardo–Nirenberg–Sobolev on $W^{1,p}(\mathbb{R}^n)$) | p. 277 | **more general** | `gagliardo_nirenberg_sobolev_wholeSpace` | `TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient` (`Embedding.lean`) + `TauCeti.W1p.mem_w1p0Submodule_top` (`W1p/Density.lean`) |
| §5.6.1, Theorem 3 (Estimates for $W_0^{1,p}(U)$, $1 \le p < n$, and Poincaré) | p. 281 | **more general** | `gagliardo_nirenberg_sobolev_w1p0`, `gagliardo_nirenberg_sobolev_w1p0_of_isBounded`, `w1p0_sobolevEmbeddingL`, `coeFn_w1p0_sobolevEmbeddingL`, `norm_w1p0_sobolevEmbeddingL_le`, `poincare_w1p0_of_subset_slab` | `TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient`, `TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded`, `TauCeti.W1p0.sobolevEmbeddingL` (`Embedding.lean`), `TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab` (`Poincare/W1p0.lean`) |
| §5.6.2, Theorem 5 (Morrey embedding for $W^{1,p}$, $n < p \le \infty$) | p. 283 | **narrower** | `morreyEmbedding`, `value_ae_eq_morreyEmbedding`, `morreyEmbedding_injective`, `exists_holderWith_ae_eq_value` | `TauCeti.W1p.morreyEmbedding`, `TauCeti.W1p.value_ae_eq_morreyEmbedding`, `TauCeti.W1p.morreyEmbedding_injective` (`W1p/HolderEmbedding.lean`), `TauCeti.W1p.exists_holderWith_ae_eq_value` (`W1p/Morrey.lean`) |
| §5.6.3, Theorem 6 (General Sobolev inequalities) | p. 284 | **narrower** | `wkp_toZeroAtInfty`, `value_ae_eq_wkp_toZeroAtInfty`, `wkp_toZeroAtInfty_injective`, `exists_continuousOn_ae_eq_of_wkp_two`, `exists_contDiffOn_ae_eq_of_wkp_two` | `TauCeti.Wkp.toZeroAtInfty`, `TauCeti.Wkp.value_ae_eq_toZeroAtInfty`, `TauCeti.Wkp.toZeroAtInfty_injective` (`BesselPotential/Embedding.lean`), `TauCeti.Wkp.exists_continuousOn_ae_eq`, `TauCeti.Wkp.exists_contDiffOn_ae_eq` (`Wkp/ContDiffRepresentative.lean`) |

## TauCeti Modules Imported

All seven imported modules were already built in the read-only shared store:
1. `TauCeti.Analysis.Sobolev.BesselPotential.Embedding`
2. `TauCeti.Analysis.Sobolev.Embedding`
3. `TauCeti.Analysis.Sobolev.Poincare.W1p0`
4. `TauCeti.Analysis.Sobolev.W1p.Density`
5. `TauCeti.Analysis.Sobolev.W1p.HolderEmbedding`
6. `TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative`
7. `TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin`

## What Is Narrower or Absent (and Exactly How)

- **§5.3.3, Theorem 3 (absent):** Searched `TauCeti/Analysis/Sobolev/Wkp/` (`MeyersSerrin.lean`, `SmoothDensity.lean`, `Approximation.lean`, `Density.lean`, `LocalApproximation.lean`, `Extension.lean`) and `W1p/` (`Density.lean`, `Extension.lean`, `CompactSupport.lean`). TauCeti has interior $C^\infty(\Omega)$ density on arbitrary open sets and whole-space $C^\infty(\mathbb{R}^n)$ density, but no global approximation by $C^\infty(\overline{U})$ functions on bounded $C^1$ domains.
- **§5.6.2, Theorem 5 (narrower):** `W1p.morreyEmbedding` and `W1p.exists_holderWith_ae_eq_value` hold only on the **whole space** ($\Omega = \top$) and for **finite** $n < p < \infty$. Missing: bounded $C^1$ domains $U$ with $C^{0,1-n/p}(\overline{U})$ estimates up to the boundary, and the endpoint $p = \infty$ in `morreyEmbedding` (note: TauCeti's `W1p/InteriorMorrey.lean` does have interior local Hölder/Lipschitz estimates on compact subsets of arbitrary open $\Omega$ including $p = \infty$, but not up to $\partial U$).
- **§5.6.3, Theorem 6 (narrower):** TauCeti provides only **$p = 2$** cases of Clause (ii) ($2k > n$): the whole-space bounded linear map `W^{k,2}(E) →L[ℝ] C₀(E, ℝ)` and interior qualitative $C^j(\Omega)$ representatives for `W^{k+j, 2}(Ω)` on arbitrary open $\Omega$. Missing: all of Clause (i) ($k < n/p$, $W^{k,p} \hookrightarrow L^q$), all $p \ne 2$ cases of Clause (ii), Hölder exponents $\gamma$, and $C^{m,\gamma}(\overline{U})$ norm bounds on bounded $C^1$ domains.

## New Definitions (Awaiting Owner Approval)

All new definitions in `lean/AnalysisBase/Interface/SobolevWholeSpace.lean` are `abbrev`s of TauCeti declarations and require owner approval:
- `AnalysisBase.Sobolev.W1p` (`TauCeti.W1p`)
- `AnalysisBase.Sobolev.w1p0Submodule` (`TauCeti.w1p0Submodule`)
- `AnalysisBase.Sobolev.W1p0` (`TauCeti.W1p0`)
- `AnalysisBase.Sobolev.Wkp` (`TauCeti.Wkp`)
- `AnalysisBase.Sobolev.HolderSpace` (`TauCeti.HolderSpace`)
- `AnalysisBase.Sobolev.w1p0_sobolevEmbeddingL` (`TauCeti.W1p0.sobolevEmbeddingL`)
- `AnalysisBase.Sobolev.morreyEmbedding` (`TauCeti.W1p.morreyEmbedding`)
- `AnalysisBase.Sobolev.wkp_toZeroAtInfty` (`TauCeti.Wkp.toZeroAtInfty`)

A dated entry was added to `docs/SPEC_CHANGES.md`.

## Useful Future Bridges to Existing Library Spaces

As instructed, no bridge was stated here between TauCeti's open-set Sobolev spaces and this library's separate definitions in `AnalysisBase.Spec.Sobolev.{Torus, Cylinder}` and `AnalysisBase.Sobolev.IntervalBanach`. The most useful future bridges would be:
1. **Box/rectangle open-set bridge:** Continuous linear equivalence between our `AnalysisBase.Sobolev.Box*` / open-rectangle weak-derivative spaces and `AnalysisBase.Sobolev.W1p volume (openBox ...) p`, allowing direct use of `gagliardo_nirenberg_sobolev_w1p0`, `poincare_w1p0_of_subset_slab`, and `exists_contDiffOn_approximation` on boxes.
2. **Periodic lift bridge (Torus):** Lifting a periodic `AnalysisBase.Sobolev.Torus.W1p d p` function multiplied by a smooth cutoff to `W1p volume ⊤ p` (whole space), which would immediately transfer whole-space Morrey and `W^{k,2} → C₀` embeddings to periodic functions.
3. **Cylinder interior bridge:** Restricting `AnalysisBase.Sobolev.Cylinder` elements to open time-space slabs to transfer interior `Cʲ` regularity (`exists_contDiffOn_ae_eq_of_wkp_two`) and Meyers–Serrin density.

## Verification

- `lake build AnalysisBase.Interface.SobolevWholeSpace check_axioms`: succeeded (9135 jobs, zero warnings in `SobolevWholeSpace.lean` apart from the standard `imports Mathlib` notice).
- `lake exe check_axioms AnalysisBase.Interface.SobolevWholeSpace`: `check_axioms: OK (24 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (12550 declarations in 535 modules)`, `check_axioms: OK (9856 declarations)`, `coherence: 456 notes, 0 problems`).

## Uncertainties

- **Readability of `Wkp` and `W1p`:** Downstream consumers of `AnalysisBase.Sobolev.Wkp` and `W1p` still refer to `TauCeti.Wkp.value`, `TauCeti.W1p.value`, and `TauCeti.W1p.gradient` in theorem statements (unless thin `abbrev`s for those projections are also added later). The owner may decide whether to keep the TauCeti projection names or add `abbrev`s for them in a follow-up.
- **No vacuity issues found** in any restated declaration: `TauCeti.W1p` and `TauCeti.Wkp` bundle weak derivatives as `Lp` classes satisfying distributional integration by parts, `gagliardo_nirenberg_sobolev_wholeSpace` derives `p ≠ ⊤` directly from the exponent relation, and `morreyEmbedding`/`wkp_toZeroAtInfty` produce genuine continuous representatives agreeing a.e. with the Sobolev value.

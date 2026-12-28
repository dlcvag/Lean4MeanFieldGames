# Report: BREZIS-UNBOUNDED-ADJOINT-CONTRACT

## Files written

### Definition note (`vault/AnalysisBase/FunctionalAnalysis/`, no `challenge`)
- `vault/AnalysisBase/FunctionalAnalysis/Banach-Adjoint.md` — `banachAdjoint` and its three characterization lemmas (`mem_banachAdjoint_domain_iff`, `banachAdjoint_apply_eq_and_unique`, `toPMap_banachAdjoint_eq_precomp`)

### Theorem note with challenge (`vault/AnalysisBase/FunctionalAnalysis/`)
- `vault/AnalysisBase/FunctionalAnalysis/Closable-Operator-Sequential-Criterion.md` — `isClosable_iff_exists_least_closed_extension` and `isClosable_iff_tendsto_eq_zero` (`challenge: "Challenges.AnalysisBase.FunctionalAnalysis.UnboundedAdjoint"`)

### Theorem notes without challenge (blocked by `banachAdjoint` outside `Spec/` and `Interface/`)
- `vault/AnalysisBase/FunctionalAnalysis/Banach-Adjoint-Graph-Orthogonal.md` — `mem_banachAdjoint_graph_iff`, `banachAdjoint_graph_skewSwap_eq_orthogonalBilin`
- `vault/AnalysisBase/FunctionalAnalysis/Banach-Adjoint-Is-Closed.md` — `banachAdjoint_isClosed`
- `vault/AnalysisBase/FunctionalAnalysis/Banach-Adjoint-Bidual-Reflexive.md` — `banachAdjoint_domain_dense_of_reflexive`, `banachAdjoint_bidual_graph_eq`, `banachAdjoint_bidual_eq`

### Challenge files
- `Challenges/AnalysisBase/FunctionalAnalysis/UnboundedAdjoint.lean` — declares the 2 unblocked closability theorems (`isClosable_iff_exists_least_closed_extension`, `isClosable_iff_tendsto_eq_zero`)
- `Challenges/AnalysisBase/FunctionalAnalysis/UnboundedAdjoint.json` — configuration targeting `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint`

## Blocking definitions, left-out challenge targets, and bibliography notes

- **Blocking definition:** `AnalysisBase.FunctionalAnalysis.banachAdjoint` is defined in `lean/AnalysisBase/FunctionalAnalysis/UnboundedAdjoint.lean`, outside `Spec/` and `Interface/`.
- **Left out of `Challenges/AnalysisBase/FunctionalAnalysis/UnboundedAdjoint.lean`:** `mem_banachAdjoint_domain_iff`, `banachAdjoint_apply_eq_and_unique`, `toPMap_banachAdjoint_eq_precomp`, `mem_banachAdjoint_graph_iff`, `banachAdjoint_graph_skewSwap_eq_orthogonalBilin`, `banachAdjoint_isClosed`, all of which reference `banachAdjoint`.
- **Not created: `Challenges/AnalysisBase/FunctionalAnalysis/UnboundedAdjointReflexive.{lean,json}`:** all 3 public theorems (`banachAdjoint_domain_dense_of_reflexive`, `banachAdjoint_bidual_graph_eq`, `banachAdjoint_bidual_eq`) reference `banachAdjoint`.
- **Missing canonical bibliography key:** `friedmanFoundationsModernAnalysis1982` (Friedman, *Foundations of Modern Analysis*, 1982, §4.7, p. 145) is currently only in `bibliography/proposed.bib` and not yet in the canonical bibliography (`bibliography/mfgv10_nn.bib`), so `sources` in `Closable-Operator-Sequential-Criterion.md` was left empty (`[]`) to avoid failing `coherence.py`.
- **Unlisted headline results:** None.

## Checks run

- `lake build Challenges.AnalysisBase.FunctionalAnalysis.UnboundedAdjoint` — succeeded (only expected `sorry` warnings and standard `Mathlib` module-system warning).

## Fidelity, vacuity, and uncertainties

- All five notes match Brezis (2011) §2.6 (pp. 43–45), Proposition 2.17 (p. 45), Theorem 3.24 (p. 72), and Friedman (1982) §4.7 Definition 4.7.2 & Theorem 4.7.1 (p. 145).
- Checked non-vacuity of `banachAdjoint` (every theorem assumes `Dense (A.domain : Set E)`, and reflexive biduality first establishes `Dense (banachAdjoint A).domain`) and of the sequential closability criterion (`u : ℕ → T.domain`).
- No uncertainties.

# Fidelity comparison: Schauder-Compact-Adjoint-Normed

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Friedman1982.pdf, pp. 186–187 (PDF 97), Theorem 5.1.4.

For every normed linear space X, Banach space Y and bounded linear T:X→Y, T is compact iff its Banach dual operator T*:Y*→X* is compact. Compactness means images of bounded sets are relatively compact. X need not be complete. The conclusion concerns the full dual, not an Lp identification.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels on the carrier types | typing | Universe polymorphism adds no mathematical hypothesis. |
| 𝕜 : Type* | typing | Scalar carrier. |
| [RCLike 𝕜] | standing | Real or complex scalars; equivalently the usual scalar field up to isometric identification. |
| X : Type* | standing | Ambient space, universally quantified. |
| [NormedAddCommGroup X] | standing | Normed additive vector-space structure. |
| [NormedSpace 𝕜 X] | standing | Real/complex scalar structure and, where stated, Hilbert inner product. |
| Y : Type* | standing | Ambient space, universally quantified. |
| [NormedAddCommGroup Y] | standing | Normed additive vector-space structure. |
| [NormedSpace 𝕜 Y] | standing | Real/complex scalar structure and, where stated, Hilbert inner product. |
| [CompleteSpace Y] | standing | Completeness in the source’s Banach/Hilbert convention. |
| T : X →L[𝕜] Y | source | Linearity and boundedness/continuity bundled together. |

## Comparison and adversarial checks

Source → note: the actual p.187 explicitly says X normed and Y Banach. Thus dropping completeness of X is not a generalization beyond Friedman, although it generalizes another project theorem. The source’s compact terminology is relative compactness of images of bounded sets.

Note → Lean: `FunctionalAnalysis/CompactComplements.lean:211` and its challenge line 30 have the same signature. `T.precomp 𝕜` acts on the full continuous scalar dual by y*↦y*∘T, with the norm topology on both duals. This is the Banach adjoint, not a Hilbert-space adjoint. For a linear map, upstream `IsCompactOperator` (some zero-neighborhood has image in a compact set) is equivalent by scaling to the required bounded-set formulation. Linearity is essential and is present.

Independent check: a finite ε-net of T(unit ball) makes the adjoint image of the dual unit ball totally bounded, using finite coordinate evaluations and their uniformly bounded values. The dual is complete. Conversely apply the forward argument to T*, use J_Y T=T** J_X and the isometric canonical inclusions, and obtain total boundedness of T(unit ball). Completeness of Y gives compact closure; no completeness of X was used. This also verifies both scalar cases without an extra reflexivity assumption.

Vacuity: T=0, and any finite-rank bounded T, satisfy both compactness predicates. No partial operation or project-defined bundle is involved. There are no chosen constants/witnesses in the equivalence; ε-nets in the proof may depend on T and ε. This is the full iff, not one implication or a finite-dimensional substitute. In particular it makes no claim that (L∞)*=L¹ and never replaces the full dual by integrable densities. The other listed traps do not occur.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.


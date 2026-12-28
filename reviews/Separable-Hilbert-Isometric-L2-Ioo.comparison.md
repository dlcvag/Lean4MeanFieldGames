# Fidelity comparison: Separable-Hilbert-Isometric-L2-Ioo

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Friedman1982.pdf, pp. 201,216 (PDF 104,112), Corollary 6.4.9.

For every infinite-dimensional separable Hilbert H there exists a linear isometric isomorphism onto L²(0,1). Scalars are complex by chapter convention, with all results of §§6.1–6.4 explicitly extended to real Hilbert spaces on p.201. The isomorphism need not be canonical and may depend on choices of countable orthonormal bases. L² means equivalence classes modulo almost-everywhere equality.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels on the carrier types | typing | Universe polymorphism adds no mathematical hypothesis. |
| 𝕜 : Type* | typing | Scalar carrier. |
| [RCLike 𝕜] | standing | Friedman p.201 explicitly includes the real analogues of §§6.1–6.4. |
| H : Type* | standing | Ambient space, universally quantified. |
| [NormedAddCommGroup H] | standing | Normed additive vector-space structure. |
| [InnerProductSpace 𝕜 H] | standing | Real/complex scalar structure and, where stated, Hilbert inner product. |
| [CompleteSpace H] | standing | Completeness in the source’s Banach/Hilbert convention. |
| [SeparableSpace H] | source | Explicit source data or assumption. |
| hH : ¬FiniteDimensional 𝕜 H | source | Explicit source data or assumption. |
| Existential linear isometric equivalence H ≃ₗᵢ Lp 𝕜 2 (volume.restrict (Ioo 0 1)) | source | Explicit source data or assumption. |

## Comparison and adversarial checks

Source → note: Corollary 6.4.9 and the real-space convention on p.201 match the note. Infinite-dimensionality is genuine (`¬FiniteDimensional`), not `finrank=0`, which would admit unintended spaces or junk dimensions.

Note → Lean: implementation line 378 and challenge line 49 match. The target Lp space has exponent 2, Lebesgue measure on the open interval (0,1), and the SAME scalar field. As a restricted-measure Lp space on ℝ it identifies all changes outside (0,1), as well as null changes inside it. It therefore models L²(0,1), not L²(ℝ), and its elements are equivalence classes rather than literal pointwise functions.

Independent check: separability and infinite dimension yield a countably infinite complete orthonormal family in H. L²(0,1) is separable and has infinitely many orthogonal nonzero indicators of disjoint intervals; it is infinite-dimensional and complete. Matching orthonormal bases extends by Parseval to a surjective linear isometry. The chosen equivalence may depend on both bases and on H; neither source nor Lean promises uniqueness or a canonical representative. `Nonempty` asserts genuine existence and does not collapse it to a mere embedding.

Vacuity example H=L²(0,1) is witnessed by the identity isometry. There is no nonintegrable-function integral, derivative, or division in the conclusion. The scalar codomain is complete, and exponent 2 is the fixed Hilbert exponent, not an unjustifiably omitted p=∞ endpoint. No custom bundle or hidden theorem premise occurs; no (L∞)* identification or weak L¹ subsequence claim is made.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.


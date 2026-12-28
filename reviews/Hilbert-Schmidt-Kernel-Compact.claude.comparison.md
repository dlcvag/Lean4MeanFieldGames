# Hilbert-Schmidt-Kernel-Compact: Claude's comparison

Verdict: PASS. Friedman (1982), Problem 5.1.4 (p. 188) and §6.9 (p. 238), states that the integral operator of a square-integrable kernel on bounded subsets of `Rⁿ` is compact. The note and the Lean generalize this to an `L²` kernel on a product of σ-finite measure spaces, over `ℝ` or `ℂ`. The general statement is true (sketch below), section 14 allows the generalization, and the note says what the source states. The operator `hilbertSchmidtOperator` is defined correctly: its junk integrals occur only on a null set. There is no challenge, so the note is compared with the Lean alone.

## Premises from the source, written before reading the Lean

The source is Friedman, *Foundations of Modern Analysis* (1982), `literature/books/foundations/Friedman1982.pdf`. It is a scan without a text layer, so I read it from page images: PDF page n holds printed pages 2n − 8 and 2n − 7.
- **Problem 5.1.3 (p. 188).** `X` and `Y` are compact metric spaces, with finite measures `μ` and `ν` such that open sets are measurable, and `K(x, y)` is continuous on `X × Y`. The operator `A` of Problem 4.4.9 is then compact from `L²(Y, ν)` into `L²(X, μ)`.
- **Problem 5.1.4 (p. 188).** `X = Ω₁` and `Y = Ω₂` are bounded closed sets in `Rⁿ` with Lebesgue measure. If `K ∈ L²(X × Y, μ × ν)`, then `A` is compact. The hint is to approximate `K` by continuous functions.
- **§6.9 (p. 238).** `Ω ⊂ Rⁿ` is bounded and open, and `K` is measurable with `∫∫|K|² < ∞`. Then `A` is compact in `L²(Ω)`, citing Problem 5.1.4.
- Scalars: complex, since Chapter 6 works in complex Hilbert space.
- `A g(x) = ∫ K(x, y) g(y) dy`.

## Comparison

**The definition used, `hilbertSchmidtOperator` in `Spec/FunctionalAnalysis/HilbertSchmidtKernel.lean`.**
- **Body.** `f ↦` the `L²(μ)` class of `x ↦ ∫ K(x, y) f(y) dν(y)`, bundled with `mkContinuous` and the bound `‖K‖_{L²}`.
- **Junk values.** The Bochner integral is 0 where `y ↦ K(x, y) f(y)` isn't integrable. By Fubini and Tonelli the slice `K(x, ·)` is in `L²(ν)` for μ-almost every `x` (`kernel_slice_memLp_ae`), and then the product is integrable by Cauchy–Schwarz. So the junk occurs only on a μ-null set, and the `L²` class is the genuine one.
- **Well defined on classes.** Changing `f` on a ν-null set doesn't change the integral, and `map_add` and `map_smul` are proved with `ae` congruences.
- **Arbitrary choice.** `hK.toLp` is used only for the norm bound. No `Classical.choose` affects the value.

**Source against note.** The note says that for σ-finite `(X, μ)` and `(Y, ν)`, `𝕂 ∈ {ℝ, ℂ}` and `K ∈ L²(μ × ν)`, the operator `T : L²(ν) → L²(μ)` is compact. Friedman has bounded closed (or open) subsets of `Rⁿ` with Lebesgue measure. The note's Fidelity section names the generalization.

`sources: []` is empty because Friedman's key is only proposed (`bibliography/proposed.bib`), and the Fidelity section cites it explicitly. That is consistent with the rule against inventing keys.

**Note against Lean.** The Lean is `IsCompactOperator (hilbertSchmidtOperator μ ν K hK)`, with `[SigmaFinite μ]`, `[SigmaFinite ν]`, `[RCLike 𝕜]` and `hK : MemLp K 2 (μ.prod ν)`. `IsCompactOperator` is Mathlib's notion (the image of a neighbourhood of 0 is relatively compact), which for a continuous linear map between normed spaces is compactness in Friedman's sense. This matches the note.

**Proof sketch of the generalization (for the `ruled` rows).**
1. Let `(b_i)` be a Hilbert basis of `L²(ν)`, possibly uncountable.
2. For almost every `x`, `T b_i(x) = ⟨conj K(x, ·), b_i⟩`. By Parseval and Bessel, `Σ_i |T b_i(x)|² ≤ ‖K(x, ·)‖²_{L²(ν)}`.
3. Integrating in `x`, with Tonelli, which needs σ-finiteness, gives `Σ_i ‖T b_i‖² ≤ ‖K‖²_{L²(μ×ν)} < ∞`.
4. Then the finite-rank truncations `T P_F`, over finite sets `F` of basis indices, converge to `T` in operator norm, because `‖T(1 − P_F)‖² ≤ Σ_{i∉F} ‖T b_i‖²`. So `T` is compact.

Nothing uses the Euclidean structure, boundedness of the domain, or separability. The real case is the same argument.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `X`, `[MeasurableSpace X]`, `μ`, `[SigmaFinite μ]` | ruled | plan.md section 14 (measure theory with general measures and the hypotheses actually needed). It generalizes Friedman's bounded `Ω ⊂ Rⁿ` with Lebesgue measure. σ-finiteness is what Fubini and Tonelli need, by the sketch above. |
| `Y`, `[MeasurableSpace Y]`, `ν`, `[SigmaFinite ν]` | ruled | plan.md section 14, as for `X`. |
| `𝕜`, `[RCLike 𝕜]` | ruled | plan.md section 14 (target spaces: ask only for the structure used). Friedman's scalars are complex, and the real case is used for real `L²`. The proof is identical. |
| `K : X × Y → 𝕜` | source | The kernel `K(x, y)`. |
| `hK : MemLp K 2 (μ.prod ν)` | source | "K ∈ L²(X × Y)", or "measurable with ∫∫ K² (squared modulus) < ∞" (§6.9). |

**Vacuity.** `MemLp K 2` is satisfiable, for example by `K = 0` or by `1_{A×B}` with finite-measure `A` and `B`. The integral junk occurs only on a null set, as explained above.

**Constants and witnesses.** None: compactness is qualitative. The operator norm bound `‖T‖ ≤ ‖K‖_{L²}` is in the definition.

**Readability.** "σ-finite measure spaces" is standard language.

**Weak target.** No: it is the source's statement, generalized.

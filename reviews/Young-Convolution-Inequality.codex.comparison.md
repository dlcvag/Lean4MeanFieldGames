# Fidelity comparison: Young-Convolution-Inequality

Auditor: codex. Date: 2026-11-27.

## Source premises reconstructed before formal inspection

Source inspected: literature/books/foundations/Brezis2011.pdf, Theorem 4.33, printed p.117, and Theorem 4.15, printed p.104. For all scalar f∈L^p(R^N), g∈L^q(R^N), 1<=p,q<=infinity and 1/r=1/p+1/q-1>=0, convolution exists a.e., lies in L^r, and has norm at most ||f||_p||g||_q. Lebesgue measure is both translation and reflection invariant. General groups and Banach-valued g are not the printed setting; any extension needs an explicit ruling and independent argument. Every exponent endpoint allowed by the relation is included, and the constant is exactly one.

These premises were written before opening the Lean statement or challenge. Citation metadata and source-location prose were consulted to locate the sources; no other comparison was read.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| G : Type* | ruled | General measurable group; docs/SPEC_CHANGES.md, 1 November 2026 Young entry; independent proof below. |
| [AddCommGroup G] | ruled | Abelian group setting; same docs/SPEC_CHANGES.md entry. |
| [MeasurableSpace G] | typing | Sigma algebra for μ. |
| [MeasurableAdd₂ G] | ruled | Joint measurable addition in the general group; docs/SPEC_CHANGES.md, 1 November 2026. |
| [MeasurableNeg G] | ruled | Measurable reflection in that generalization; docs/SPEC_CHANGES.md, 1 November 2026. |
| μ : Measure G | ruled | Invariant measure in the general group; docs/SPEC_CHANGES.md, 1 November 2026. |
| [SigmaFinite μ] | ruled | Tonelli/Fubini measure setting; docs/SPEC_CHANGES.md, 1 November 2026. |
| [μ.IsAddLeftInvariant] | ruled | Translation invariance replaces Lebesgue invariance; docs/SPEC_CHANGES.md, 1 November 2026. |
| [μ.IsNegInvariant] | ruled | Reflection invariance needed for x-y substitution; docs/SPEC_CHANGES.md, 1 November 2026 and plan.md section 14; proof below. |
| F : Type* | ruled | Real Banach-valued extension under plan.md section 14 target-space rule; norm-majorant proof below. |
| [NormedAddCommGroup F] | ruled | Normed additive structure in that plan.md section 14 Banach extension. |
| [NormedSpace ℝ F] | ruled | Real scalar multiplication for the kernel action; plan.md section 14. |
| [CompleteSpace F] | ruled | Completeness for Bochner integration; plan.md section 14; no finite-dimensional restriction. |
| p : ℝ≥0∞ | source | First exponent, including infinity. |
| q : ℝ≥0∞ | source | Second exponent, including infinity. |
| r : ℝ≥0∞ | source | Output exponent, including infinity. |
| hp : 1 ≤ p | source | Source lower bound on p. |
| hq : 1 ≤ q | source | Source lower bound on q. |
| hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹ | source | Exact source reciprocal identity with inverse infinity equal to zero. |
| f : G → ℝ | source | First scalar function, on the ruled group carrier. |
| g : G → F | ruled | Banach-valued second function on the ruled carrier; plan.md section 14, proof below. |
| hf : MemLp f p μ (volume in Euclidean form) | source | Real input membership, including a.e. measurability. |
| hg : MemLp g q μ (volume in Euclidean form) | source | Second input membership; the target extension is ruled above. |
| x in ∀ᵐ x, ConvolutionExistsAt ... | source | Almost every output point, as required for the defining integral. |
| y inside ConvolutionExistsAt and convolution | typing | Bound integration variable; lsmul implements real scalar multiplication. |

## Comparison and independent argument

Verdict: PASS

The statement in `lean/AnalysisBase/Lp/Young.lean:261`, the challenge and the note agree binder-for-binder. The note explicitly discloses the extension from Brezis's Euclidean scalar theorem to a measurable abelian group with a sigma-finite translation- and reflection-invariant measure and a real Banach target. The 1 November SPEC_CHANGES entry records the group change and its torus use. Unlike Haar measure on a locally compact abelian group, a general invariant measure here is not silently assumed to have reflection invariance: the separate instance is present. No project-defined bundle or predicate appears.

The source's scalar convolution may be written ∫f(x-y)g(y) or ∫f(y)g(x-y); the measure-preserving change y↦x-y makes these agree in the scalar case. The reviewed Banach-valued formulation consistently uses the second expression. Unfolding Mathlib's `ConvolutionExistsAt` gives `Integrable (fun y => f y • g (x-y)) μ`, and unfolding `convolution` gives its Bochner integral. `ContinuousLinearMap.lsmul ℝ ℝ` is precisely the real scalar action, with operator norm at most 1. These are upstream definitions, not project bundles or a hidden assumed inequality.

Independent proof of the extension: set φ=abs(f), ψ=norm(g). For r<infinity the exponent relation forces p,q finite, 1≤p,q≤r. When r=1 it forces p=q=1, and Tonelli and translation invariance give ∫∫φ(y)ψ(x-y)=||φ||_1||ψ||_1. Otherwise, generalized Hölder applied in y to

φ(y)ψ(x-y) = [φ(y)^p ψ(x-y)^q]^(1/r) φ(y)^(1-p/r) ψ(x-y)^(1-q/r)

gives the pointwise bound by (∫φ^p ψ_x^q)^(1/r) times ||φ||_p^(1-p/r)||ψ||_q^(1-q/r). The Hölder reciprocal weights sum to 1 by hpqr. Factors with zero exponent are omitted, and zero input norms are handled by a.e. zero functions. Raise to r, integrate x, and use Tonelli and translation invariance to obtain the norm bound with constant 1. The finite right side also shows the nonnegative convolution is finite a.e. This is an integrable norm majorant for the strongly measurable Banach-valued integrand, so completeness of F gives the actual Bochner convolution a.e. Its norm is bounded by that scalar majorant. Sigma-finiteness supplies the product-measure measurability/Fubini steps; a.e. strongly measurable representatives suffice.

If r=infinity, hpqr is the conjugate relation. Hölder and invariance of y↦x-y bound the norm integral at each x by ||f||_p||g||_q, including p=1,q=infinity and p=infinity,q=1. The convolution is measurable and essentially bounded with the same bound. This proves the entire generalization, including endpoints, without assuming the desired norm bound or integrability. It uses neither geometry of the domain nor reflexivity or finite dimension of the target, so it is suitable for the Euclidean and periodic applications allowed by section 14.

The reciprocal identity also excludes r=0: its inverse would be infinity, whereas p⁻¹+q⁻¹≤2. It gives r≥1, so the absence of a separate hr premise is correct. p=q=infinity is impossible under the identity, as it should be. The finite-exponent proof must not use infinity.toReal=0; the actual proof splits r=infinity first and only converts the finite exponents afterwards. All source endpoint cases remain stated.

Junk values and representative independence: the first conclusion conjunct explicitly proves the defining integrand integrable a.e. Consequently the Bochner integral's zero fallback outside the integrability domain changes only a null set. `MemLp` supplies measurability and finite norm of the output, rather than merely asserting a numerical bound. Finite input eLpNorm values also exclude ambiguous infinity times zero products. Translation and reflection preserve null sets, so changes of input representatives do not change the convolution a.e. No choice of a representative is part of the mathematical conclusion.

The constant is literally 1, independent of d, G, μ, F, exponents and functions. There are no existential constants or auxiliary witnesses in the conclusion. Zero functions witness every admissible exponent triple. For a nonzero example, take compactly supported bounded scalar functions on R and p=q=r=1; the positive convolution has the expected integral product. The degenerate target F={0} is valid and does not weaken the assertion for other Banach spaces. No compact-support restriction is imposed, no L^infinity duality is asserted, and no L^1 boundedness-to-weak-compactness inference occurs. All target assumptions have standard mathematical meaning; the full inequality and existence statement are present.

## Mechanical checks and review scope

Ran `python3 -B tools/mfg.py coherence` without `--write`. It reported no statement-specific warning for this note, and no no-argument Prop in any of the ten audited statement closures. The run exited 1 because the built book edition is out of date. Its three open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; none is a premise or dependency of this statement. The aggregate message that 388 upstream declarations lack notes is a documentation backlog, not an extra hypothesis or a semantic pass certificate. These global issues were not changed.

This is a source/statement fidelity audit, not a fresh Lean build or an audit-record operation. The production signatures and definitions were read directly and compared with their challenges where present. No other review comparison or seeded-test fixture was read. Only the ten requested comparison files were written; no audit, approve, review, commit or other Git write was run.

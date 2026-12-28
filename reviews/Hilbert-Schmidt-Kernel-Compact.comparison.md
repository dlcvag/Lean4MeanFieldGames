# Independent fidelity comparison

Auditor: codex (OpenAI), 2026-11-24.

## Source premises recorded before reading the statement or Lean

Only note metadata and citation/Fidelity locator lines were inspected to locate the source. The following reconstruction was written before opening the full note, target Lean, or challenge. No existing comparison or seeded fixture was read.

The source is Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), `literature/books/foundations/Friedman1982.pdf`. The key `friedmanFoundationsModernAnalysis1982` exists in `bibliography/proposed.bib`. The scan has two sideways printed pages per PDF page; I visually inspected PDF pp. 98, 122, 123, containing printed pp. 188–189, 236–239.

Problem 5.1.4 takes bounded closed subsets Ω₁, Ω₂ of Rⁿ, Lebesgue measure, and an arbitrary K∈L²(Ω₁×Ω₂). The integral operator maps L²(Ω₂) to L²(Ω₁), and the conclusion is compactness. Its suggested argument approximates K by continuous kernels. §6.9, printed p.238, states the same compactness fact for bounded open Ω, K measurable and square-integrable on Ω×Ω. Self-adjointness is a separate subsequent condition and is not needed for compactness. The scalars in §6.9 are complex, with the real specialization immediate. There is no fixed kernel, geometric constant, or extra compactness hypothesis on the operator. General sigma-finite spaces would be a generalization requiring an independent proof.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels | typing | Universe polymorphism introduces no mathematical restriction. |
| `X : Type*` | ruled | General measurable domain: plan.md section 14; proof below. |
| `Y : Type*` | ruled | Independent measurable domain: plan.md section 14; proof below. |
| `𝕜 : Type*` | typing | Carrier for the scalar field. |
| `[MeasurableSpace X]` | typing | Sigma algebra for μ and measurability. |
| `[MeasurableSpace Y]` | typing | Sigma algebra for ν and measurability. |
| `[RCLike 𝕜]` | ruled | Real or complex scalars, plan.md section 14; proof uses only conjugation, Cauchy–Schwarz and completeness. |
| `μ : Measure X` | ruled | General measure, plan.md section 14; proof below. |
| `ν : Measure Y` | ruled | General measure, plan.md section 14; proof below. |
| `[SigmaFinite μ]` | ruled | Replaces the finite Lebesgue-domain setting under plan.md section 14. |
| `[SigmaFinite ν]` | ruled | Replaces the finite Lebesgue-domain setting under plan.md section 14. |
| `K : X × Y → 𝕜` | source | Arbitrary scalar kernel, with generalized carrier accounted for above. |
| `hK : MemLp K 2 (μ.prod ν)` | source | Measurability modulo null sets and finite squared norm are the L² hypothesis. |
| `hilbertSchmidtLinearMap.toFun` | source | Defining integral formula; this is constructed, not a free operator parameter. |
| `hilbertSchmidtLinearMap.map_add'` | typing | Proved linear-map field; no extra hypothesis. |
| `hilbertSchmidtLinearMap.map_smul'` | typing | Proved linear-map field; no extra hypothesis. |
| Continuity field supplied by `mkContinuous` | typing | Proved norm bound, not an assumed conclusion. |

## Source against note; note against Lean

The Statement explicitly announces the sigma-finite generalization. It does not impose symmetry, same-domain, compactness of X/Y, finite measure, or separability of the L² spaces. Its compactness conclusion is exactly `IsCompactOperator` of the constructed continuous linear map in production lines 207–215. There is no challenge for this note, as specified in the request. The Fidelity sentence claiming the operator lies outside Spec/Interface is stale: it now lives in the Spec file inspected below; this does not change the mathematical assertion.

Independent proof of the section-14 generalization: finite sums of scalar rectangle kernels a·1_E(x)1_F(y), with μ(E),ν(F)<∞, are dense in L²(μ×ν) on sigma-finite spaces. Their integral operators have finite-dimensional ranges. Cauchy–Schwarz gives ‖T_K−T_L‖op≤‖K−L‖₂, so approximating K in L² produces an operator-norm limit of finite-rank operators. Such a limit is compact. Equivalently, finite Bessel sums over an arbitrary Hilbert basis are bounded by ‖K‖₂² and their tails control operator-norm truncations. Neither argument assumes the ambient L² space is separable. This serves the same reusable kernel-operator theory on restricted Euclidean, periodic and sigma-finite spaces.

There are no existential witnesses or constants in the conclusion. Compactness depends on the specified measures and kernel; the auxiliary approximation may depend on K. The target is the full claimed compactness theorem, not an estimate substituted for it, and its hypotheses are readable in standard measure-theoretic language.

## Definitions used by the theorem

I inspected `lean/AnalysisBase/Spec/FunctionalAnalysis/HilbertSchmidtKernel.lean:145–204`. The project defines no hypothesis structure or bundle in this statement. `hilbertSchmidtOperator` is obtained from `hilbertSchmidtLinearMap` using `mkContinuous`; the linear map's fields are `toFun`, `map_add'`, `map_smul'`, and continuity is proved by the bound ‖K‖₂‖f‖₂, not assumed as an extra premise.

- Body: PASS. The map sends f to the L² class of x↦∫K(x,y)f(y)dν(y).
- Carrier/type: PASS. Domain L²(ν;𝕜), codomain L²(μ;𝕜), scalar field 𝕜, and direction of integration agree.
- Representatives: PASS. Replacing f on a ν-null set leaves each integral unchanged; replacing K on a product-null set leaves almost every row unchanged by Fubini. Thus the output class is independent of representatives.
- Characterization: PASS. The construction supplies the actual integral operator, not an arbitrary bounded map satisfying only a norm inequality. The separately inspected coeFn identity at production lines 132–143 identifies its value almost everywhere.
- Choice/junk: PASS. `MemLp.toLp` makes an equivalence class, with proof irrelevance for its membership proof. The coercion of an L² class chooses a representative, but that choice has no effect on the operator. Nonintegrable exceptional rows can produce Lean's default zero integral; Fubini and Cauchy–Schwarz prove genuine integrability on almost every row, so this cannot alter the class or the asserted result. There is no project `Classical.choose` fallback or nullary assumed proposition.

## Vacuity and known traps

The four listed section-7 traps do not apply: this is scalar L² Hilbert-space mathematics, not compact-support density on a restricted domain, L∞ duality, unsupported vector-valued analysis, or weak compactness from an L¹ bound. Empty/zero-measure spaces are harmless boundary cases; on nonzero finite spaces K=0 and nonzero finite-rank kernels show the premises are satisfiable. No derivative, division-by-zero, or infinity endpoint is used.

## Mechanical checks and scope

The read-only `python3 tools/mfg.py coherence` run completed with exit status 1. It reported stale generated book/status-edition output, unrelated GPSM task warnings, and an aggregate upstream-definition coverage count. It emitted no warning naming this statement and no nullary-`Prop` warning for its closure. These comparisons do not repair those unrelated generated files. No build, audit-recording command, approval command, or git-writing command was run.

Verdict: PASS

The source's compactness result is correctly generalized, the note states that generalization, and the actual Lean statement proves it without excess premises or a junk integral loophole. The stale challenge-location explanation should be corrected separately.

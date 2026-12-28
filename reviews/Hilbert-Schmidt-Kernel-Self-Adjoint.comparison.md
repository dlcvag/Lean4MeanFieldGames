# Independent fidelity comparison

Auditor: codex (OpenAI), 2026-11-24.

## Source premises recorded before reading the statement or Lean

Only note metadata and citation/Fidelity locator lines were inspected to locate the source. The following reconstruction was written before opening the full note, target Lean, or challenge. No existing comparison or seeded fixture was read.

The source is Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), `literature/books/foundations/Friedman1982.pdf`. The key `friedmanFoundationsModernAnalysis1982` exists in `bibliography/proposed.bib`. The scan has two sideways printed pages per PDF page; I visually inspected PDF pp. 98, 122, 123, containing printed pp. 188–189, 236–239.

Friedman §6.9, printed pp.237–238, uses complex L²(Ω), Ω bounded open in Rⁿ, Lebesgue measure, and a measurable K with finite integral of |K|² on Ω×Ω. For the kernel operator A, it states A is self-adjoint if and only if K is symmetric in the Hermitian sense K(x,y)=conj(K(y,x)). Since operators act on L² classes, the mathematical invariant condition is product-almost-everywhere symmetry; individual representative values cannot be detected. No uniform slice bound is needed for this criterion (that bound is introduced afterward for expansion). The universal quantifier ranges over every such K; there is no existential choice of a more favorable representative. General sigma-finite spaces would need the usual adjoint identity and injectivity of the kernel-to-operator correspondence.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels | typing | Universe polymorphism introduces no mathematical restriction. |
| `X : Type*` | ruled | General measurable domain: plan.md section 14; proof below. |
| `𝕜 : Type*` | typing | Carrier for the scalar field. |
| `[MeasurableSpace X]` | typing | Sigma algebra for μ and measurability. |
| `[RCLike 𝕜]` | ruled | Real or complex scalars, plan.md section 14; proof uses only conjugation, Cauchy–Schwarz and completeness. |
| `μ : Measure X` | ruled | General measure, plan.md section 14; proof below. |
| `[SigmaFinite μ]` | ruled | Replaces the finite Lebesgue-domain setting under plan.md section 14. |
| `K : X × X → 𝕜` | source | Arbitrary scalar kernel, with generalized carrier accounted for above. |
| `hK : MemLp K 2 (μ.prod μ)` | source | Measurability modulo null sets and finite squared norm are the L² hypothesis. |
| `p : X × X` in the a.e. conclusion | source | The symmetry criterion quantifies over pairs, modulo product-null sets. |
| `hilbertSchmidtLinearMap.toFun` | source | The kernel-integral formula, constructed rather than hypothesized. |
| `hilbertSchmidtLinearMap.map_add'` | typing | Proved linear-map field. |
| `hilbertSchmidtLinearMap.map_smul'` | typing | Proved linear-map field. |
| Continuity supplied by `mkContinuous` | typing | Proved field, not an additional assumption. |

## Source against note; note against Lean

The note correctly uses Hermitian rather than real symmetry and states an if-and-only-if. The product-almost-everywhere qualification is essential because the source operator acts on equivalence classes. This is the natural representative-invariant reading of its symmetry criterion. The Lean statement at production lines 431–439 uses `IsSelfAdjoint`, which unfolds to equality to the star/adjoint, and `K =ᵐ[μ.prod μ] fun p => conj (K p.swap)`, exactly as the note says. It does not demand every row be integrable or impose the later uniform-slice expansion hypothesis. There is no challenge for this note. Its assertion that the operator is outside Spec/Interface is outdated documentation, as the inspected definition shows.

Independent proof of the section-14 generalization: for f,g∈L², the product integrand conj(g(x))K(x,y)f(y) is integrable by Cauchy–Schwarz on X×X. Fubini then identifies T_K* with T_{K*}, where K*(x,y)=conj(K(y,x)). The map from product-L² kernels to operators is injective: if T_H=0, testing the inner-product pairing against indicators of finite-measure sets makes H orthogonal to all rectangle simple functions; these are dense in product L² by sigma-finiteness. Thus H=0 a.e. Hence T_K*=T_K iff K*=K a.e. This argument does not assume separability of L². It applies over ℝ as well as ℂ and supplies a reusable result within plan.md section 14.

No constant or existential witness is returned; the equivalence holds for every admissible K. It is a full characterization, not merely the easy symmetric-implies-self-adjoint direction.

## Definitions used by the theorem

I inspected `lean/AnalysisBase/Spec/FunctionalAnalysis/HilbertSchmidtKernel.lean:145–204`. The project defines no hypothesis structure or bundle in this statement. `hilbertSchmidtOperator` is obtained from `hilbertSchmidtLinearMap` using `mkContinuous`; the linear map's fields are `toFun`, `map_add'`, `map_smul'`, and continuity is proved by the bound ‖K‖₂‖f‖₂, not assumed as an extra premise.

- Body: PASS. The map sends f to the L² class of x↦∫K(x,y)f(y)dν(y).
- Carrier/type: PASS. Domain L²(ν;𝕜), codomain L²(μ;𝕜), scalar field 𝕜, and direction of integration agree.
- Representatives: PASS. Replacing f on a ν-null set leaves each integral unchanged; replacing K on a product-null set leaves almost every row unchanged by Fubini. Thus the output class is independent of representatives.
- Characterization: PASS. The construction supplies the actual integral operator, not an arbitrary bounded map satisfying only a norm inequality. The separately inspected coeFn identity at production lines 132–143 identifies its value almost everywhere.
- Choice/junk: PASS. `MemLp.toLp` makes an equivalence class, with proof irrelevance for its membership proof. The coercion of an L² class chooses a representative, but that choice has no effect on the operator. Nonintegrable exceptional rows can produce Lean's default zero integral; Fubini and Cauchy–Schwarz prove genuine integrability on almost every row, so this cannot alter the class or the asserted result. There is no project `Classical.choose` fallback or nullary assumed proposition.

## Vacuity and known traps

A nonzero real symmetric matrix on a finite counting space gives a nonvacuous positive example, and a nonsymmetric matrix verifies that the criterion is not tautological. A kernel changed on one null row can fail pointwise symmetry while leaving the same self-adjoint operator; the note correctly avoids that stronger false claim.

The four listed section-7 traps do not apply: this is scalar L² Hilbert-space mathematics, not compact-support density on a restricted domain, L∞ duality, unsupported vector-valued analysis, or weak compactness from an L¹ bound. Empty/zero-measure spaces are harmless boundary cases; on nonzero finite spaces K=0 and nonzero finite-rank kernels show the premises are satisfiable. No derivative, division-by-zero, or infinity endpoint is used.

## Mechanical checks and scope

The read-only `python3 tools/mfg.py coherence` run completed with exit status 1. It reported stale generated book/status-edition output, unrelated GPSM task warnings, and an aggregate upstream-definition coverage count. It emitted no warning naming this statement and no nullary-`Prop` warning for its closure. These comparisons do not repair those unrelated generated files. No build, audit-recording command, approval command, or git-writing command was run.

Verdict: PASS

The complete iff criterion, its conjugation convention, and the product-null-set qualification agree with the source's operator meaning and with Lean. The sigma-finite extension is independently justified.

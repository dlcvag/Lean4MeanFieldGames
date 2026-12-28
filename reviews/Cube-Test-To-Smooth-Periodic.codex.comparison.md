# Fidelity audit: Cube-Test-To-Smooth-Periodic

## Premises reconstructed before reading the note statement or Lean

The citation metadata identifies this as a project lemma, not a printed theorem. I checked bibliography/mfgv10_nn.bib, key brezisFunctionalAnalysisSobolev2010: the actual publication is Brezis (2011), available as literature/books/foundations/Brezis2011.pdf. Chapter 4, pp. 89–91, takes a sigma-finite measure space, defines almost everywhere by null exceptional sets, uses real-valued measurable functions, and identifies functions equal almost everywhere. Its Lp convention covers 1 <= p <= infinity. The notation preceding Proposition 4.20 takes an arbitrary open subset Omega of R^N: C_c^infinity(Omega) means smooth functions whose support lies in some compact K contained in Omega, not merely compact support in the ambient space. Exercise 4.18 uses periodicity f(x+T)=f(x) almost everywhere for an arbitrary locally Lp real function; it is not a cube-to-torus transfer theorem.

Thus the cited source supplies conventions, but no premises or quantifiers for the present transfer claim. In particular it does not assert a choice of quotient representatives or a cube-to-torus equivalence. The project-lemma ruling in plan.md section 7 permits an independently justified auxiliary statement, clearly labeled as such. The comparison below must check the actual proposed quantifiers and give its own proof, rather than attribute them to Brezis. This premises record was written before opening the full note, its Lean, or its challenge.

## Binder and hypothesis inventory

All mathematical binders below describe the explicitly labeled project lemma, rather than a theorem attributed to Brezis. No extra structure fields are omitted from `SmoothPeriodic`.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, arbitrary dimension | ruled (plan.md section 7, project-lemma ruling) |
| φ : (Fin d → ℝ) → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hφ : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ | ruled (plan.md section 7, project-lemma ruling) |
| hper: pointwise integer periodicity of φ | ruled (plan.md section 7, project-lemma ruling) |
| k : Fin d → ℤ, universally quantified in hper | ruled (plan.md section 7, project-lemma ruling) |
| x : Fin d → ℝ, universally quantified in hper | ruled (plan.md section 7, project-lemma ruling) |
| ψ : SmoothPeriodic d, existentially quantified | ruled (plan.md section 7, project-lemma ruling) |
| ψ.toFun : EuclideanSpace ℝ (Fin d) → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| ψ.smooth : ContDiff ℝ ∞ ψ.toFun | ruled (plan.md section 7, project-lemma ruling) |
| ψ.periodic : IsPeriodic ψ.toFun | ruled (plan.md section 7, project-lemma ruling) |
| k : Fin d → ℤ, universally quantified within ψ.periodic | ruled (plan.md section 7, project-lemma ruling) |
| x : EuclideanSpace ℝ (Fin d), universally quantified within ψ.periodic | ruled (plan.md section 7, project-lemma ruling) |
| x : Fin d → ℝ, universally quantified in value equality | ruled (plan.md section 7, project-lemma ruling) |
| i : Fin d, universally quantified coordinate in derivative equality | ruled (plan.md section 7, project-lemma ruling) |
| x : Fin d → ℝ, universally quantified in derivative equality | ruled (plan.md section 7, project-lemma ruling) |

## Source against note and note against Lean

The title and Statement say globally smooth integer-periodic coordinate functions; despite the historical filename, they do not claim that arbitrary smooth functions on a bounded cube admit periodic extensions. The note is tagged `project-lemma` and explicitly says Brezis is background only. Its use of smooth functions is consistent with the source convention, but this bridge is not represented as a printed source result. In particular no compact support condition is claimed or needed.

I inspected `lean/AnalysisBase/Domains/CubeTorus.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`, the coordinate derivative transfer in `Domains/TorusModel.lean`, and `Challenges/AnalysisBase/Domains/CubeTorus.lean`. The theorem and challenge have matching binders and conclusions: one ψ works for all x and all i, with both value equality and classical directional derivative equality. The order of quantifiers matters and matches the prose. The explicit coercion from top in ℕ∞ to ℕ∞ω means smoothness to every finite order, not analyticity. Fin d indexes d coordinates, equivalent to the prose's 1 through d. The challenge imports Mathlib and Spec only, not the solution. Its introductory comment about cubeToTorus still living outside Spec is stale, but does not alter this target or introduce a dependency on its proof.

## Independent proof and dependence of witnesses

Let e be the continuous linear equivalence from Euclidean ℝ^d to supremum-norm coordinate ℝ^d, which preserves coordinates. Set ψ(y) = φ(e(y)). Composition with a continuous linear equivalence preserves C-infinity smoothness. Since e(y + k) = e(y) + k for integer-coordinate k, hper proves ψ.periodic. For all coordinate x, e(WithLp.toLp 2 x) = x, giving the first equality. The chain rule gives Dψ(y)v = Dφ(e(y))(e(v)). For the Euclidean coordinate vector v = single i 1, e(v) is precisely Pi.basisFun i. This proves the derivative equality, simultaneously for every i and x. It requires continuity of the linear identification, not an isometry between sup and Euclidean norms.

The function ψ depends only on d and φ through this fixed identification. Its proof fields use hφ and hper; no mathematical constant depends on i or x, and ψ is not chosen anew at each point. There is no unspecified quantitative bound. This proves the exact project lemma and justifies every ruled row above.

## Definition checks

- Body: PASS. `SmoothPeriodic` has exactly toFun, smooth, periodic; `IsPeriodic` is equality under every integer-vector translation. `partialDeriv i f x` is the Fréchet derivative applied to the Euclidean standard coordinate vector.
- Carrier/type: PASS. SmoothPeriodic uses EuclideanSpace over the reals, while φ uses finite real coordinate space; the theorem explicitly supplies the identification. The range is real, so no missing vector-valued target assumptions arise.
- Well-definedness independently of representatives: PASS. These are global Euclidean functions, not functions defined by arbitrary quotient representatives. Periodicity would make their values invariant on quotient fibres, but the asserted equality itself needs no section.
- Characterization: PASS. The bundle describes all globally smooth lattice-periodic real functions, without additional support, mean-zero, normalization, or hidden proof-of-conclusion fields. Its derivative is the classical coordinate derivative on these functions.
- Arbitrary choice: PASS. ψ is explicitly φ composed with e; neither the witness function nor its values use a junk fallback or Classical.choose. The totalized fderiv definition is harmless here because both φ and ψ are differentiable everywhere by their smoothness hypotheses.

## Vacuity, boundary cases, readability and known traps

φ = 0 satisfies all hypotheses, with ψ = 0; in positive dimension sine of 2π times a coordinate gives a nonconstant example. For d = 0 the domain is a singleton and value transport still has content, while the coordinate derivative quantifier is correctly empty. No positive-dimension premise is needed. Arbitrary nonperiodic coordinate tests are not covered: φ(x) = x in dimension one cannot satisfy hper, as expected.

The full global smoothness hypothesis rules out junk fderiv values, and the conclusion retains both values and all coordinate derivatives, not only a weaker pointwise or almost-everywhere statement. There are no integrals, division, exponents or endpoints to totalize. Compact support on a restricted measure is not confused with C_c on an open set: neither appears. No scalar duality or weak L1 compactness is asserted. Each hypothesis is standard smoothness or integer periodicity in a concrete finite-dimensional setting, with an identified use linking paper tests to library tests.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. No warning concerned this statement or a nullary Prop in its closure. The command exited 1 for two unrelated stale generated editions (book and status). Five unrelated warnings concerned FGU/GPSM results whose tasks remained open; a general notice counted 422 upstream declarations without notes. These do not add assumptions to this theorem. No generated edition was changed.

This audit checks source fidelity, actual statement bodies, definitions and proof reasoning, not a new compilation or kernel replay. No other comparison was read and no audit record was written.

Verdict: PASS

The source attribution is honest, and the note, Lean theorem and independent challenge express the same fully justified project bridge, including the witness's smoothness and periodicity fields.

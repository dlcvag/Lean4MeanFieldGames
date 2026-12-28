# Fidelity comparison: Sobolev-Restricted-To-Lines

Auditor: codex.

## Source premises reconstructed before reading the note or Lean

Evans–Gariepy, literature/books/foundations/EvansGariepy2015.pdf, §4.9.2 Theorem 4.21, printed pp. 189–190 (PDF 205–206), with 1≤p<∞ as in §4.9.1: every real f∈W¹ᵖ_loc(Rⁿ) has its precise representative f* absolutely continuous on every compact subinterval of almost every line parallel to each coordinate axis. For each k, the exceptional transverse basepoints have (n−1)-dimensional Lebesgue measure zero. The proof identifies the line derivative with the kth weak partial derivative almost everywhere; those derivatives belong to Lᵖ_loc(Rⁿ). Conversely, an almost-everywhere equal representative with this property in every direction and Lᵖ_loc derivatives yields full W¹ᵖ_loc membership. Positive integer dimension, scalar real functions, Lebesgue measure, and C¹ compactly supported distributional tests are conventions. Full Sobolev membership and a single precise representative are stronger than separate one-direction assertions.

This reconstruction was written before opening the note body, target Lean, or challenge; only citation locators were consulted beforehand.

Verdict: PASS — the explicitly directional characterization is mathematically valid, with correct almost-everywhere quantifier order and endpoint coverage.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `i : Fin n` | ruled (plan.md, section 14, concrete Sobolev settings; proof sketch below) | A fixed coordinate direction; its existence entails n>0. Other derivatives are not required. |
| `p : ℝ≥0∞` | typing | Extended exponent encodes infinity. |
| `hp : 1 ≤ p` | ruled (docs/SPEC_CHANGES.md, 5 December 2026, SobolevLines endpoints) | Finite source range plus justified infinity endpoint. |
| `u` (real-valued function) | source | The given almost-everywhere Sobolev value representative. |
| `g` (real-valued function) | ruled (plan.md, section 14, concrete Sobolev settings; proof sketch below) | One prescribed coordinate derivative, without assuming other weak derivatives. |
| `hu : ∀ K, IsCompact K → MemLp u p (volume.restrict K)` | source | Local Lᵖ assumption on u. |
| `K` in `hu` | source | Every compact subset of the whole Euclidean domain. |
| `IsCompact K` in `hu` | source | Finite-measure localization. |
| `hg : ∀ K, IsCompact K → MemLp g p (volume.restrict K)` | source | Local Lᵖ assumption on the prescribed derivative. |
| `K` in `hg` | source | Every compact subset, independently of the set in hu. |
| `IsCompact K` in `hg` | source | Local integrability follows because p≥1. |
| `∀ φ` on the left of the equivalence | source | Every scalar real test function. |
| `ContDiff ℝ 1 φ` | source | C¹ test regularity. |
| `HasCompactSupport φ` | source | Compact support in the whole Euclidean domain. |
| `∃ v` on the right of the equivalence | ruled (plan.md, section 14, concrete Sobolev settings; proof sketch below) | A representative for the fixed direction, not a common precise representative for all directions. |
| `u =ᵐ[volume] v` | source | Correct almost-everywhere representative relation. |
| `∀ a : ℝ` | source | Every left interval endpoint. |
| `∀ b : ℝ` | source | Every right interval endpoint, for the same representative. |
| `a ≤ b` | source | Every compact ordered interval, including singletons. |
| `∀ᵐ x : EuclideanSpace ℝ (Fin n)` | ruled (plan.md, section 14, concrete Sobolev settings; proof sketch below) | One exceptional set of ambient base points, equivalent to a.e. transverse lines. |
| `AbsolutelyContinuousOnInterval (fun t => v (x+t eᵢ)) a b` | source | Local absolute continuity along the whole good line. |
| `t : ℝ` in the line profile | typing | Free line parameter. |
| `∀ᵐ t : ℝ` in the derivative clause | source | A one-dimensional null exceptional set on each good line. |
| `s : ℝ` in the differentiated line profile | typing | Differentiation variable, distinct from the point t. |
| `HasDerivAt (fun s => v (x+s eᵢ)) (g (x+t eᵢ)) t` | source | Classical line derivative equals the selected weak derivative. |
| `x : EuclideanSpace ℝ (Fin n)` in the weak integrals | typing | Ambient Lebesgue integration variable. |

## Source against note; note against Lean

The note explicitly contrasts its one-direction formulation with Theorem 4.21: the source assumes full W¹ᵖ_loc and obtains the same precise representative in every direction, whereas here i,g are fixed and v may depend on i. The Statement says this plainly. The geometric setting remains concrete Euclidean space as allowed by plan.md section 14; the proof below verifies the strengthened premise scope rather than assuming full Sobolev membership. No claim is made that the full common-precise-representative theorem has been formalized. Endpoint removal is logged in docs/SPEC_CHANGES.md, 5 December 2026.

The signatures at `lean/AnalysisBase/Sobolev/SobolevLines.lean:106` and `Challenges/AnalysisBase/Sobolev/SobolevLines.lean:38` agree. Both have the equivalence, all compact sets in the local assumptions, all C_c¹ tests, negative sign, one v, and then a.e. x outside both the universal interval clause and a.e. t derivative clause. The exceptional x-set therefore cannot depend on the chosen interval. The derivative is of the translated profile at parameter t and is evaluated against g(x+t eᵢ), not g(x). The chosen basis vector is the Euclidean unit coordinate vector. If n=0 there is no i, matching the source's positive-dimensional coordinate discussion.

## Independent directional proof and quantifier check

Use the measure-preserving coordinate splitting (t,y) with y∈R^(n−1). Local Lᵖ gives local L¹ for u,g. On good fibers define P(t,y)=∫₀ᵗg(s,y)ds. It is locally absolutely continuous in t. The distribution identity tested against separated tests η(t)ψ(y) says ∂ₜ(u−P)=0. On a countable exhaustion, choose a countable dense family of compactly supported one-dimensional tests; Fubini and continuity of the resulting L¹ test pairings give, outside one null transverse set, all those identities simultaneously. The one-dimensional zero-derivative argument then gives u(t,y)−P(t,y)=c(y) for a.e. t. A fixed smooth weighted average of u−P in t with integral-one weight gives a measurable c(y). Set v=c(y)+P, assigning arbitrary values on the null exceptional fibers. This supplies one measurable a.e.-equal v, locally AC on every compact interval of each good line, with derivative g a.e.

Both line properties are invariant under translating the base point along its line. A transverse null set times R is ambient null by sigma-finiteness. Conversely, from a conull ambient set of good base points, Fubini supplies a good base point on almost every transverse line, and translation invariance gives the whole-line property. Thus the ambient-a.e. formulation is correct even though a single line has n-dimensional measure zero. For the converse implication, transfer u=v a.e. to almost every fiber, integrate the one-dimensional integration-by-parts identities for each compactly supported test, and apply Fubini. Local integrability justifies all steps. This proof requires only the one derivative g and applies unchanged at infinity.

There is no numerical constant. The witness v may depend on n,i,u,g and the fixed exponent, but not on x,t,a,b or test φ. No uniformity across i is claimed. This is a useful partial-derivative characterization, not a tautological assertion that assumes absolute continuity in its weak-derivative premise.

## Definitions, nonvacuity and junk values

All signature definitions are upstream. `AbsolutelyContinuousOnInterval` is the epsilon-delta interval notion; `HasDerivAt` asserts actual differentiability, so an everywhere-nondifferentiable function cannot pass through a zero derivative fallback. The only `fderiv` in the hypothesis is on a C¹ test. On the compact support of φ, local L¹ u,g and bounded φ,∂ᵢφ make both pairings integrable. Euclidean space is the whole domain, so compact support needs no additional interior-support premise. A representative equal a.e. to locally measurable u is a.e. measurable; the proof can and does select a measurable version, rather than relying on Fubini for an arbitrary nonmeasurable representative.

The functions u(x)=xᵢ, g=1 and v=u give a nonzero example for every allowed p and n>0. To test the one-direction distinction, in R² take i=0 and u(x₀,x₁)=1_{x₁>0}, g=0. It is locally bounded and has zero first partial derivative, with constant profiles along that axis, but lacks the second Lᵖ weak derivative across x₁=0. The audited statement correctly includes it and does not falsely assert full Sobolev membership. A.e. representative changes are essential: a modification on a hyperplane can spoil pointwise line regularity, while the existential v repairs it. No integrability, derivative or normalization junk value is used.

## Mechanical checks and known traps

The export is current and the production/challenge exported signatures agree. `mfg.py coherence` has no warning or problem for this statement and no argument-free project `Prop` in its closure. The two global failures are stale generated book editions, not this statement; the upstream-note backlog is global. No other system's comparison was opened. This was a fidelity review with no build or audit-record mutation. `mfg.py audit-form` checks the completed comparison's form.

The target is scalar real. There is no vector-valued differentiation issue, assertion that the dual of L∞ is L¹, or L¹ weak subsequence argument. Compact support and integrability are checked explicitly above rather than inferred from a restricted measure.

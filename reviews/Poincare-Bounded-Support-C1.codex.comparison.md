# Fidelity comparison: Poincare-Bounded-Support-C1

Auditor: codex.

## Source premises reconstructed before reading the note or Lean

Brezis, literature/books/foundations/Brezis2011.pdf, Corollary 9.19, printed p. 290 (PDF 305): for every bounded open Ω⊂Rᴺ and every 1≤p<∞, there exists C depending on Ω,p such that for every u∈W₀¹ᵖ(Ω), ‖u‖ₚ≤C‖∇u‖ₚ. The domain need not be connected or smooth. N is a positive integer; functions are real and norms use Lebesgue measure. The immediately preceding discussion allows zero extension from W₀¹ᵖ on arbitrary open domains. Remark 21 extends to finite-measure domains or domains with a bounded projection. The source does not print a bounded arbitrary support-set statement for global C¹ functions, nor the infinity endpoint.

This reconstruction was written before opening the note body, target Lean, or challenge; only citation locators were consulted beforehand.

Verdict: PASS — this is an accurately disclosed C¹ compact-support case of Poincaré, with a valid infinity extension and a function-independent constant.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `hn : 0 < n` | standing | The source works in positive dimension; mathematically necessary here. |
| `U : Set (EuclideanSpace ℝ (Fin n))` | source | The bounded open domain. |
| `hU_open : IsOpen U` | source | No boundary regularity, connectedness or nonemptiness is assumed. |
| `hU_bdd : Bornology.IsBounded U` | source | The source boundedness assumption. |
| `p : ℝ≥0∞` | typing | Encoding of finite exponents and infinity. |
| `hp : 1 ≤ p` | ruled (docs/SPEC_CHANGES.md, 6 December 2026, SobolevInequalitiesC1 endpoints) | Source finite range plus the recorded infinity extension. |
| `∃ C : ℝ` | source | Chosen after n,U,p, before the universal function. |
| `0 < C` | source | A genuinely positive Poincaré constant. |
| `∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}` | standing | All scalar real functions subject to the following restrictions. |
| `ContDiff ℝ 1 u` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Globally C¹ stepping stone, disclosed in the title and Statement. |
| `HasCompactSupport u` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Compact topological support in ambient Euclidean space. |
| `tsupport u ⊆ U` | ruled (plan.md, section 7, Restricted statements and project lemmas) | The closed support lies inside the open domain, not merely its closure. |

## Source against note; note against Lean

Brezis Corollary 9.19 is for all W₀¹ᵖ(U), whereas this note explicitly claims only global C¹ functions with compact support inside U. Its title, Statement and Fidelity all say so. This is the restricted-case permission in plan.md section 7, not an assertion of the full W₀¹ᵖ theorem. The endpoint extension is documented. No arbitrary bounded-set generalization is actually made: the formal U is open, as in the source.

The signature at `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean:444` equals that at `Challenges/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean` (the `poincare_bounded_support_c1` target). Its existential constant precedes every function u and every regularity/support proof. It may depend on n,U,p, exactly as the Statement says, and cannot depend on u. The proof chooses 2 diam(U)+1, but the signature does not assert uniformity across sets of equal diameter; the note explicitly distinguishes this. The norm of `fderiv ℝ u` is the continuous-linear-map operator norm from Euclidean space to ℝ, equal to the usual Euclidean gradient norm. There is no unintended sup norm on the spatial gradient.

## Independent proof, endpoints and uniformity

If U is nonempty, choose x₀∈U and a coordinate axis (using n>0). All support coordinates in that direction lie in [x₀ᵢ−D,x₀ᵢ+D], D=diam(U). FTC along each line from a point outside this slab, Hölder, and Fubini give the finite-p function bound by slab width times the directional-derivative norm, hence by (2D+1) times the full derivative norm. Outside the closed support, u is identically zero on a neighborhood, so Du=0 there; global and U-restricted norms therefore agree. At infinity, move to the fixed coordinate value x₀ᵢ+D+1 outside the slab, at distance at most 2D+1 for a point in the support. FTC bounds u by that distance times the derivative supremum. Continuity of Du and full support of Lebesgue measure identify the supremum with the essential supremum. This proof is scalar and does not use density in W¹∞. Empty U forces u=0; C=1 works.

## Nonvacuity, definitions and junk values

A nonzero smooth bump supported in a smaller ball inside a nonempty bounded open U satisfies the hypotheses for every p, so the result does real work. Dimension zero is correctly excluded: R⁰ has mass one, and U=R⁰, u=1 would have function norm one and zero derivative. This diagnostic counterexample explains the premise; it is not a counterexample to the stated theorem.

`HasCompactSupport` is ambient, and `tsupport u ⊆ U` supplies exactly the interior-support condition needed for C_c¹(U); the restricted-measure trap is absent. Continuous differentiability prevents junk `fderiv`. Compact support of u and of its derivative gives finite eLpNorm at all p. The domain is bounded, so `diam U` in the proof is not an infinite-diameter fallback; it does not occur in the statement anyway. No project definition, choice-dependent quantity or hidden bundle occurs in the signature.

## Mechanical checks and known traps

The export is current and the production/challenge exported signatures agree. `mfg.py coherence` has no warning or problem for this statement and no argument-free project `Prop` in its closure. The two global failures are stale generated book editions, not this statement; the upstream-note backlog is global. No other system's comparison was opened. This was a fidelity review with no build or audit-record mutation. `mfg.py audit-form` checks the completed comparison's form.

The target is scalar real. There is no vector-valued differentiation issue, assertion that the dual of L∞ is L¹, or L¹ weak subsequence argument. Compact support and integrability are checked explicitly above rather than inferred from a restricted measure.

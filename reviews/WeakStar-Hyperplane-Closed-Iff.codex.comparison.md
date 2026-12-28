# Fidelity comparison: WeakStar-Hyperplane-Closed-Iff

Audit system: codex. Date: 2026-11-23. Source reconstructed before reading the note body, Lean statement, or challenge. Only citation metadata was consulted first. Source: `literature/books/foundations/Brezis2011.pdf`, checked against bibliography key `brezisFunctionalAnalysisSobolev2010` (the bibliography correctly records publication year 2011 despite the key suffix). No other comparison was read.

## Source premises and quantifiers (recorded first)

Brezis §3.4, Corollary 3.15 and its proof, printed p.65; Proposition 3.14 pp.64–65. Standing setting is a real Banach space E, continuous dual E′, and weak-star topology σ(E′,E). An affine hyperplane H⊂E′ is represented by H={f:φ(f)=α}, where φ:E′→ℝ is an algebraic linear functional with φ≠0 and α∈ℝ arbitrary. If H is weak-star closed, its given functional φ is weak-star continuous by the symmetric-neighborhood argument, and Proposition 3.14 gives some x₀∈E with φ(f)=f(x₀) for every f∈E′. Nonzero φ implies x₀≠0. Conversely such evaluations are continuous by the definition of weak-star topology, so every level set is closed. The existential x₀ depends on φ (and the closedness evidence), while equality must hold uniformly for every f; there is no norm-continuity hypothesis on φ. The printed corollary states the representation of the set; its proof gives the stronger representation of the specified φ with the original α preserved.

## Source against note; note against Lean

The theorem Statement and `lean/AnalysisBase/FunctionalAnalysis/WeakTopologyBasics.lean:288` match the challenge: φ is an arbitrary algebraic real linear functional on the continuous dual, φ≠0, α is arbitrary, and weak-star closedness is equivalent to evaluation at some nonzero primal point. No continuity of φ is assumed. Although the numbered source corollary gives a representation of the set H, its actual proof first proves continuity of the given φ and obtains φ(f)=f(x₀) for all f; hence retaining the original α and identifying the given φ is supported by the source. The converse follows directly from its definition of weak-star topology. The note explicitly states its seminormed-space generalization.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe level needed to represent the source space in Lean. |
| `E : Type u_1` | source | The arbitrary underlying vector space E of the source. |
| `[SeminormedAddCommGroup E]` | ruled | Plan.md section 14 allows the structure the argument needs; independent proof below works without completeness or separation. |
| `[NormedSpace ℝ E]` | standing | The real norm-compatible vector-space structure; no new scalar generality. |
| `φ : StrongDual ℝ E →ₗ[ℝ] ℝ` | source | The source proof represents H using an algebraic linear functional on E′. |
| `hφ : φ ≠ 0` | source | H is a hyperplane, so its defining functional is nonzero. |
| `α : ℝ` | source | Arbitrary affine level. |
| `f : WeakDual ℝ E` in the level set | source | All elements of E′, equipped with the weak-star topology. |
| `φ (WeakDual.toStrongDual f) = α` | source | Defining equation of the given affine hyperplane. |
| `x₀ : E` in the existential conclusion | source | The representing primal point from Proposition 3.14 and Corollary 3.15. |
| `x₀ ≠ 0` | source | Explicit nonzero conclusion in Corollary 3.15. |
| `f : StrongDual ℝ E` in the universal equality | source | Representation holds for every continuous functional on E. |

The two directions of the equivalence respectively assume closedness of the given hyperplane and existence of the stated evaluation representation; both are the source's geometric characterization. There is no project-defined bundle and thus no bundled field that adds a hypothesis.

## Independent proof of the generalized setting; witness dependence

Let E be any real seminormed space and φ≠0 on E′. Select g∈E′ with φ(g)≠0 and set f₁=αg/φ(g), so φ(f₁)=α. Translation by f₁ is a weak-star homeomorphism, reducing closedness to that of ker φ. On the locally convex space E′ with its weak-star topology, a nonzero real linear functional with closed kernel is continuous: choose a symmetric convex neighborhood of a point outside the kernel disjoint from it; linearity bounds φ on a zero neighborhood, hence proves continuity. Equivalently one can use the symmetric convex-neighborhood argument in Brezis p.65 unchanged.

Continuity supplies finitely many primal vectors x₁,…,x_k whose simultaneous evaluation kernel lies in ker φ. Indeed scaling any functional vanishing on those vectors stays in the controlling neighborhood and forces its φ-value to be zero. Linear algebra on the finite-dimensional evaluation map then gives φ=Σ_i a_i ev_{x_i}=ev_{Σ_i a_i x_i}. Put x₀=Σ_i a_i x_i. Since φ≠0, x₀ cannot be zero. Conversely any evaluation is weak-star continuous, so its α-level set is closed. Neither completeness nor separation of E entered. This is a valid generalization for the library's weak-duality setting under plan.md section 14.

The witness x₀ may depend on φ and E; α and the proof of closedness may be used to obtain it, but its equality is uniform for every f. No uniqueness is claimed, which is essential in a nonseparated seminormed space: vectors differing by a zero-seminorm vector have the same evaluations. The source does not demand a quantitative norm bound for x₀, and neither does the formal target.

## Definitions, vacuity, and junk values

The upstream definition `StrongDual ℝ E = E →L[ℝ] ℝ` gives the continuous dual of E. The arrow `→ₗ[ℝ]` defining φ is algebraic, so an unproved continuity theorem has not been smuggled into the hypotheses. `WeakDual ℝ E` is the same continuous-dual carrier equipped with the topology induced by evaluation at all primal vectors. `WeakDual.toStrongDual` is the inverse identity linear equivalence of the two carrier copies, not a noncanonical chosen map. These definitions were inspected in Mathlib's continuous-linear-map and weak-dual files.

Definition-body check: correct algebraic functional and affine level set. Carrier/type check: the hyperplane lies in E′, not the algebraic dual of E and not E″ with its norm topology. Representative-independence check: no representative choice enters, and possible nonuniqueness of x₀ does not change the represented functional. Characterization check: both directions of the closed-hyperplane criterion are present. Choice check: the target uses an existential witness, not a chosen junk value.

Nonvacuity: take E=ℝ, φ(f)=f(1), and any α. Then φ≠0 and the α-level hyperplane is nonempty and weak-star closed. More generally φ≠0 guarantees surjectivity onto ℝ and hence nonemptiness of every level set, so closedness cannot be obtained from an empty level by a hidden inconsistency. The actual proof's division by φ(g) is justified by φ(g)≠0; no division occurs in the target. There are no integral, derivative, or conditional-order fallback values.

A qualification to the note's explanatory “Why it matters” paragraph: in the seminormed generality, saying that the weak-star continuous dual “is E” must mean the image of the evaluation map, or E modulo its zero-seminorm subspace; it is not a faithful identification with E itself. For example ℝ with the zero seminorm has continuous dual {0}, so its weak-star bidual is {0}, while its underlying E is not zero. This does not contradict the audited Statement, which asserts only existence of a representing x₀ and no uniqueness or injectivity. The Statement and formal target are correct as written; the explanatory identification should be qualified if that paragraph is revised.

The target is the full affine-hyperplane characterization, not just a kernel direction. The assumptions are standard and readable. Compact-support, scalar L∞-duality, vector-target, and L¹ subsequence traps do not apply.

## Mechanical warnings

The centrally run `python3 tools/mfg.py coherence` completed with exit 1 because the built book edition is out of date. Its only named warnings concerned unrelated open tasks `GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, and `GPSM16-Lemma-Parameters`; its global informational inventory lists 331 upstream declarations without notes. It printed no warning for this statement and no zero-argument `Prop` warning. No build, audit-record command, or git write was run.

Verdict: PASS
The audited Statement, challenge, and Lean theorem faithfully express the source proof's characterization, with a justified seminormed-space generalization. The explanatory identification caveat above does not enter the Statement or its quantifiers.

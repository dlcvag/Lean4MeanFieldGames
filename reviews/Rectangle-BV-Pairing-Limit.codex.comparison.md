# Fidelity comparison: Rectangle-BV-Pairing-Limit

## Source premises and quantifiers

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex:900`, BV definition and trace theorem; lines 943–957, Lemma 3.8; lines 1502–1538, Appendix A. For every bounded Lipschitz open U in real n-space, every f in BV(U), every sequence f_k in W¹,¹₀(U) converging weak-star to f in BV (L¹ convergence and weak-star convergence of derivative measures), and every sequence of continuous weights φᵏ on the closure converging uniformly to continuous φ, the coordinate pairings converge for each i=1,…,n. The limit is the interior derivative pairing minus the outward-normal trace pairing. The trace is determined by f and U before any approximation or weights are chosen. BV means L¹ with finite distributional derivative measure; outward normals and Hausdorff boundary measure are the conventions. Appendix A uses a uniform total variation bound M and a functional bound depending on the derivative mass and trace norm. No positivity or PDE assumptions enter this lemma. The given-traces version isolates the Gauss–Green and approximation argument; it is not the full trace theorem.

Process limitation: the initial note read exposed its generated Lean excerpt before this source reconstruction was written. No other auditor’s comparison was read. Thus the requested source-before-any-Lean exposure protocol was not fully met; the mathematical comparisons below do not erase that limitation.

## Source-to-note and note-to-Lean checks

`lean/AnalysisBase/BoundedVariation/RectangleLimit.lean:702` matches the note’s rectangle version of Lemma 3.8. It obtains four L¹ side functions before universally quantifying over approximations, the common derivative bound, and weights. Both derivative equations are required for the approximations, so here the zero-trace description is appropriate. Distributional measures are supplied, with compact support tests and concentration inside Ω; the note expressly discloses that they are not constructed by this target. The closed-rectangle restriction is named in the title and Statement and contrasted with the bounded Lipschitz domain in Fidelity, so it falls under plan.md section 7’s restricted-case ruling. It must not count as coverage of the arbitrary-domain source lemma.

The C¹ tests with compact support contained in Ω characterize the same distributional derivatives as the source’s C∞ compact tests: mollification on a smaller neighbourhood of the compact support approximates the test and its first derivative, and the L¹ function and finite measures permit the limit. Conversely smooth tests are C¹. Specifying the derivative by a finite signed measure on the whole plane with zero mass outside Ω is its zero extension, not a requirement that its topological support stay a positive distance away from the boundary. The hypotheses use every measurable disjoint set, which rules out cancellation disguising exterior positive and negative mass.

The conclusion does not separately assert the trace’s Gauss–Green characterization, exactly as the note discloses. The proof chooses the traces from the actual trace theorem at :753, independently of all future sequences. All pairings are integrable even though this combined conclusion keeps only the two limit assertions: f is L¹ by MemBV and the coordinate change, weights are bounded on the compact closure, derivative measures have finite Jordan mass concentrated there, and the side functions are L¹. There is no hidden nonintegrable-integral shortcut.

## Binder and hypothesis table

`Ω=(a,b)×(c,d)` and `K=[a,b]×[c,d]`. The following table expands the predicates and all quantified hypotheses. In the two coordinate statements, repeated binders have the same classifications.

| Binder or hypothesis | Classification |
|---|---|
| a : ℝ, arbitrary rectangle endpoint | ruled (plan.md section 7, disclosed rectangle restriction) |
| b : ℝ, arbitrary rectangle endpoint | ruled (plan.md section 7, disclosed rectangle restriction) |
| c : ℝ, arbitrary rectangle endpoint | ruled (plan.md section 7, disclosed rectangle restriction) |
| d : ℝ, arbitrary rectangle endpoint | ruled (plan.md section 7, disclosed rectangle restriction) |
| hab : a < b | standing |
| hcd : c < d | standing |
| f : ℝ × ℝ → ℝ | source |
| hf : MemBV of the pullback of f to E 2 | source |
| hf, integrability conjunct in MemBV | source |
| hf, variation finite conjunct in MemBV | source |
| E.d = 2 and coordinate map x ↦ (x 0,x 1) | typing |
| μ_t : finite signed measure | source |
| hμ_t_disj : μ_t vanishes on measurable sets disjoint from Ω | standing |
| μ_x : finite signed measure | source |
| hμ_x_disj : μ_x vanishes on measurable sets disjoint from Ω | standing |
| hμ_ibp : both compact-test distributional derivative identities | source |
| ζ in hμ_ibp | source |
| ContDiff ℝ 1 ζ in hμ_ibp | standing |
| HasCompactSupport ζ in hμ_ibp | source |
| tsupport ζ ⊆ Ω in hμ_ibp | source |
| f_a, existentially produced before sequences | source |
| f_a integrable on the corresponding open side | source |
| f_b, existentially produced before sequences | source |
| f_b integrable on the corresponding open side | source |
| f_c, existentially produced before sequences | source |
| f_c integrable on the corresponding open side | source |
| f_d, existentially produced before sequences | source |
| f_d integrable on the corresponding open side | source |
| A : measurable-set variable in hμ_t_disj | typing |
| MeasurableSet A in hμ_t_disj | typing |
| Disjoint A Ω in hμ_t_disj | standing |
| A : measurable-set variable in hμ_x_disj | typing |
| MeasurableSet A in hμ_x_disj | typing |
| Disjoint A Ω in hμ_x_disj | standing |
| f_k : ℕ → ℝ² → ℝ | source |
| f_k integrable on Ω for every k | source |
| g_k : ℕ → ℝ² → ℝ | source |
| g_k integrable on Ω for every k | source |
| h_k : ℕ → ℝ² → ℝ | source |
| h_k integrable on Ω for every k | source |
| k in each integrability hypothesis | source |
| hzero_k in each coordinate : zero-boundary coordinate integration-by-parts identity | source |
| k in each hzero_k | source |
| ζ in each hzero_k | source |
| ContDiff ℝ 1 ζ in each hzero_k | standing |
| hf_tendsto : integrals of absolute differences tend to zero | source |
| M : real common derivative bound | source |
| hM for g_k : L¹ derivative bound at every k | source |
| hM for h_k : L¹ derivative bound at every k | source |
| k in each derivative bound | source |
| φ_k : sequence of weights | source |
| φ : limiting weight | source |
| hφ_k_cont : each weight continuous on K | source |
| k in hφ_k_cont | source |
| hφ_cont : limit continuous on K | source |
| hφ_unif : uniform convergence on K | source |
| ε in hφ_unif | typing |
| ε > 0 in hφ_unif | typing |
| eventually k atTop in hφ_unif | typing |
| z in hφ_unif | typing |
| z ∈ K in hφ_unif | standing |
| variation: φ : UnitField 2 Ω in supremum | source |
| UnitField.d and UnitField.Ω parameters | typing |
| UnitField.val : E 2 → E 2 | source |
| UnitField.regular : globally C¹ field | standing |
| UnitField.compact : compact support | source |
| UnitField.inside : tsupport val ⊆ Ω | source |
| UnitField.bound : norm at most one everywhere | source |
| x in UnitField.bound | typing |
| coordDeriv.d, inherited dimension | typing |
| coordDeriv.f : real scalar component function | typing |
| coordDeriv.i : Fin d, coordinate index | typing |
| coordDeriv.x : point of E d | typing |
| div.d, inherited dimension | typing |
| div.φ : vector field | typing |
| div.x : point of E d | typing |
| i in finite divergence sum | typing |
| variation.d, inherited dimension | typing |
| variation.Ω : open domain in this use | standing |
| variation.u : pullback scalar function | source |
| MemBV.d, inherited dimension | typing |
| MemBV.Ω : open domain in this use | standing |
| MemBV.u : pullback scalar function | source |
| z in bulk/Jordan integral | typing |
| x in t-boundary integral | typing |
| t in x-boundary integral | typing |
| k in limit functions | typing |

## Independent proof and dependency check

The classical BV trace theorem on the Lipschitz rectangle gives four integrable side traces and Gauss–Green for all C¹ tests. Its coordinate measures agree with the supplied ones by uniqueness of distributions represented by finite measures on Ω. The traces depend only on f and Ω up to sidewise almost-everywhere equality. Use them in the following argument independently for each coordinate.

For a fixed globally C¹ test ζ, its derivative is bounded on K, so L¹ convergence of f_k implies convergence of -∫f_k∂ζ to -∫f∂ζ. Gauss–Green identifies this with Λ(ζ), the Jordan derivative pairing minus the side pairing. Λ is bounded in the uniform norm on K by the sum of the total variation mass and the two side L¹ norms. Polynomials are uniformly dense on the compact rectangle (they separate points and include constants), hence every continuous φ has globally smooth approximants ζ_ε. The estimate

    abs(∫φ_k g_k − Λ(φ)) ≤ M sup_K abs(φ_k − ζ_ε)
        + abs(∫ζ_ε g_k − Λ(ζ_ε)) + C sup_K abs(ζ_ε − φ)

first passes k to infinity and then ε to zero. M is supplied and can depend on the sequence; C depends only on the given derivative measure and traces. No rate or bound uniform over all f is asserted. A common M for two coordinates loses nothing: take the maximum of their bounds. No positivity assumption on M is needed, since nonnegative L¹ norms and the bound at k=0 force M≥0. The proof uses scalar finite measures and uniform approximation, not a false weak-subsequence theorem for L¹ or a representation of the dual of L∞ as L¹.

Vacuity and nontrivial instance: on the unit square f=t belongs to BV, with μ_t the interior Lebesgue measure and μ_x=0. Choose smooth coordinate cutoffs χ_k, equal to one away from shrinking endpoint layers, and f_k=tχ_k(t)χ_k(x). Their classical coordinate derivatives are integrable, both L¹ norms are uniformly bounded, they have zero trace on all sides, and f_k→f in L¹. With φ_k=φ=1, the t pairings are zero while the interior derivative integral is 1 and the right-edge trace integral is 1. This checks the necessary boundary subtraction rather than just the all-zero instance. The same sequence shows that the universal conclusion is not vacuous for this nonzero f. Standard zero-extension BV mollification and cutoffs supply such bounded approximations for general BV functions on a rectangle.

Definition body: PASS. `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean:49` defines variation by the supremum of ∫u div φ over compactly supported C¹ unit fields; the sign is immaterial since -φ is also allowed, and ENNReal.ofReal truncation does not change the nonnegative supremum (zero field is allowed). MemBV requires L¹ AND finite variation. Carrier/type: PASS, E 2 is the Euclidean plane; the coordinate identification with the product plane preserves Lebesgue measure and coordinate derivatives. Representative independence: PASS, changing u on a Lebesgue null set leaves all test pairings and integrability unchanged. Characterization: PASS, finite variational supremum is equivalent to a finite distributional gradient by extending the bounded divergence functional to continuous compactly supported vector fields and representing its coordinate functionals by Radon measures; conversely the measure pairing is bounded by its total variation. C¹ rather than C∞ tests give the same supremum by smooth approximation with support remaining in Ω and an arbitrarily small rescaling to preserve the unit bound. Arbitrary choice: PASS, no Classical.choose appears in these bodies; derivatives are evaluated on globally C¹ test fields. UnitField’s five fields were expanded above. ScalarTest and HasBVGradient are not in the definition closure of this target and add no hidden hypothesis.

Jordan integral definitions: PASS for body and carrier (positive part minus negative part of a finite signed Borel measure); representative independence holds modulo the corresponding measures. Lebesgue-a.e. equality of a weight alone is NOT sufficient for a singular derivative measure, but weights here are continuous on K. Characterization and arbitrary-choice checks: PASS; Jordan decomposition is canonical, and all asserted integrals are integrable by boundedness on K and concentration there. Arbitrary values outside K do not affect these integrals. Side integrals over open intervals agree with oriented interval integrals because endpoints have zero Lebesgue measure and the endpoints are ordered. The compact-test trap is explicitly avoided by BOTH HasCompactSupport and tsupport containment in Ω in the combined theorem. There are no unparameterized project propositions assumed in either target.

Mechanical evidence: `mfg.py coherence` printed no nullary-Prop or other target-specific warning. It exited 1 for stale generated book and status editions, and reported a global backlog of 475 upstream declarations without notes. No generated file was changed. Every production signature in RectangleLimit was compared textually, modulo whitespace, with `Challenges/AnalysisBase/BoundedVariation/RectangleLimit.lean` and agreed. No new build or kernel check was run for this fidelity comparison.

Verdict: PASS — faithful disclosed rectangle restriction of Lemma 3.8, with both derivative identities, correct boundary signs, and traces selected before all approximation and weight data. Definitions and integral existence exclude the known vacuity traps. This mathematical verdict remains subject to the process limitation above.

Form validation: `mfg.py audit-form` accepted this comparison’s verdict line, binder table, classifications, ruling references and relative paths. No audit record was made.

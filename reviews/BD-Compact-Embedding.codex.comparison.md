# Fidelity comparison: BD-Compact-Embedding

Auditor: codex. Date: 2026-12-10.

## Source premises recorded before reading the note, challenge or Lean

Source: `literature/papers/TemamStrang1980/TemamStrang1980.pdf`, Temam and
Strang, *Functions of Bounded Deformation*, Archive for Rational Mechanics
and Analysis 75 (1980), 7–21. The worktree has no literature directory; the
paper was read in the main checkout's literature collection. Text extraction
was checked against the page images, especially printed pp. 9 and 19.

Section 1.1 assumes an open bounded subset Ω of real Euclidean N-space;
(1.1) assumes a C¹ boundary manifold of dimension N−1, with Ω locally on
one side. Functions have values in the same real N-space. BD means L¹
functions whose distributional symmetric gradient components are finite
measures. Formula (1.4) uses the L¹ norm plus the sum of component total
variations; no classical differentiability of u is assumed.

Remark 2.3, p. 19, states compact embedding in Lᵖ for every
1 ≤ p < N/(N−1). Remark 2.4 explicitly asserts that every sequence bounded
in BD has a subsequence converging strongly in L¹ to a BD function.
Thus, after fixing Ω and N, for every sequence (uₖ) and uniform finite BD
bound M, there exist a strictly increasing subsequence selector and a BD
limit. They may depend on the sequence; no common selector for all sequences
is asserted. The critical exponent is excluded from compactness. In dimension
one the interpretation is compactness at every finite p, not at infinity.


## Source against note; note against Lean

The title and Statement select the exact L¹ conclusion of Remark 2.4, not an
unannounced truncation of Remark 2.3. No compactness at the critical exponent
is claimed. The only domain enlargement is C¹ to Lipschitz, explicitly disclosed
and justified below. The cited journal, year, volume and pages agree with the
local PDF and `bibliography/proposed.bib:217`; the absent Temam book is expressly
not relied on. Different but equivalent strain norms are harmless here.

`Challenges/AnalysisBase/BoundedVariation/DeformationLipschitz.lean:32` agrees
with the note's current generated signature and prose. Its conclusion gives a
strictly increasing selector, a BD limit, and strong L¹ convergence via the
extended L¹ norm. There is no weak-L¹ substitution and no assumed compactness.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source correspondence / explanation |
|---|---|---|
| `n : ℕ` | standing | Ambient dimension N=n+1, including dimension one. |
| `Ω : Set (E (n+1))` | standing | The fixed Euclidean domain. |
| `hΩ : IsOpen Ω` | standing | Section 1.1. |
| `hb : Bornology.IsBounded Ω` | standing | Section 1.1 and Remark 2.3. |
| `hL : HasLipschitzBoundary Ω` | ruled (plan.md, section 14) | Explicit Euclidean Lipschitz generalization, proved in the sketch below. |
| `u : ℕ → E (n+1) → E (n+1)` | source | Arbitrary sequence in Remark 2.4. |
| `hu : ∀ k, MemBD Ω (u k)` | source | Each term is BD. |
| Sequence index `k : ℕ` | typing | Natural indexing in the hypothesis and limiting statement. |
| `C : ℝ≥0∞` | source | A uniform norm bound for the given sequence. |
| `hC : C < ⊤` | source | Bounded means finite, not a bound by infinity. |
| `hbd : ∀ k, bdNorm Ω (u k) ≤ C` | source | Boundedness in the BD norm. |
| Selector witness `φ : ℕ → ℕ` | source | The subsequence in Remark 2.4. |
| `StrictMono φ` | source | Strict increase excludes repeatedly selecting a single term. |
| Limit witness `v : E (n+1) → E (n+1)` | source | The limit field in Remark 2.4. |
| Conclusion `MemBD Ω v` | source | The limit belongs to BD. |
| L¹ `Tendsto ... atTop (𝓝 0)` | source | Strong convergence, not convergence in measure alone. |
| `bdNorm` parameter `d` | typing | Reuses the already quantified dimension; the body is L¹ norm plus variation. |
| `bdNorm` parameter `Ω` | typing | Reuses the already quantified domain; the body is L¹ norm plus variation. |
| `bdNorm` parameter `u` | typing | Reuses the already quantified field; the body is L¹ norm plus variation. |
| `MemBD` parameter `d` | typing | Reuses the already quantified dimension. |
| `MemBD` parameter `Ω` | typing | Reuses the already quantified domain. |
| `MemBD` parameter `u` | typing | Reuses the already quantified field. |
| `MemBD` conjunct `Integrable u (volume.restrict Ω)` | source | L¹ membership in Definition 1.1. |
| `MemBD` conjunct `deformationVariation Ω u < ⊤` | source | Finite strain measure in Definition 1.1, expressed by its dual variation. |
| Boundary point `x` | standing | Every point on the topological boundary, as in source (1.1). |
| Membership `x ∈ frontier Ω` | standing | Limits charts to boundary points. |
| Chart witness `c : LipschitzChart n` | ruled (plan.md, section 14) | Local Euclidean graph representation; Lipschitz extension justified below. |
| `LipschitzChart` parameter `n` | typing | Tangential dimension, one less than the ambient dimension. |
| `LipschitzChart.motion` | standing | Affine Euclidean isometry to normal/tangential coordinates; reflections cause no restriction. |
| `LipschitzChart.graph` | ruled (plan.md, section 14) | Real graph on tangential Euclidean space; a local graph has a global Lipschitz extension. |
| `LipschitzChart.lip` | typing | A finite nonnegative Lipschitz bound, selected per chart. |
| `LipschitzChart.radius` | typing | The neighborhood size, selected per chart. |
| `LipschitzChart.lipschitz` | ruled (plan.md, section 14) | Lipschitz regularity in place of C¹; see the proof sketch. |
| `LipschitzChart.radius_pos` | standing | A genuine neighborhood, not a zero-radius chart. |
| `LipschitzChart.Fits c Ω x` | standing | Exact local equality with the one-sided graph region in an open ball. |
| `Fits` parameter `n` | typing | Reuses the already quantified tangential dimension. |
| `Fits` parameter `c` | typing | Reuses the already quantified chart. |
| `Fits` parameter `Ω` | typing | Reuses the already quantified domain. |
| `Fits` parameter `x` | typing | Reuses the already quantified boundary point. |
| `graphRegion` parameter `E` | typing | Model-space carrier; the body is the strict epigraph inequality. |
| `graphRegion` parameter `φ` | typing | Graph function; the body is the strict epigraph inequality. |
| `graphRegion` parameter `x` | typing | Point in the model space; the body is the strict epigraph inequality. |
| `SymUnitTensorField` parameter `d` | typing | Ambient finite dimension; instantiated by the theorem. |
| `SymUnitTensorField` parameter `Ω` | typing | The same domain, not a second domain assumption. |
| Supremum binder `Φ : SymUnitTensorField d Ω` | standing | Dual characterization of the variation of a distribution. |
| `SymUnitTensorField.val` | typing | Real matrix component functions indexed by `Fin d`. |
| `SymUnitTensorField.smooth` | standing | Smooth distributional tests; every component is C∞. |
| `SymUnitTensorField.compact` | standing | Every component has compact support. |
| `SymUnitTensorField.inside` | standing | Each topological support is contained in Ω, hence genuinely compactly supported in Ω. |
| `SymUnitTensorField.symm` | source | Testing the symmetric gradient uses symmetric tensors. |
| `SymUnitTensorField.bound` | standing | Unit Frobenius ball in the dual norm; norm equivalence is checked below. |
| Component index `i` in test fields and finite sums | typing | The source's 1,…,N coordinates, indexed from zero. |
| Component index `j` in test fields and finite sums | typing | The source's 1,…,N coordinates, indexed from zero. |
| Points `x` in the test bounds and pairings | typing | All ambient points; integration is restricted to Ω. |
| `coordDeriv` parameter `d` | typing | Ambient dimension. |
| `coordDeriv` parameter `f` | typing | Smooth scalar component being differentiated. |
| `coordDeriv` parameter `i` | typing | Coordinate direction. |
| `coordDeriv` parameter `x` | typing | Integration point. |

## Constants, witnesses and boundary cases

The initial C may depend on the sequence. The witnesses φ and v are chosen
only after Ω, the sequence and its bound, and may depend on them. No assertion
of uniqueness of v or a universal selector is made. The modulus in the proof
may depend on the fixed domain and dimension; it is not a theorem hypothesis.
The zero sequence on a ball, with C=0, satisfies all hypotheses. The empty open
set also causes no problem: restricted volume is zero, every field is zero as
an L¹ class, and one can take φ(k)=k and v=0. Dimension one is included; higher
p and the noncompact critical endpoint are not the result this note names.


## Definitions, junk values and representatives

The relevant bodies are in
`lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean:38`–83,
`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean:24`–29, and, when used,
`lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean:25`–65.

- **Bodies: PASS in the hypotheses of this target.** `coordDeriv` is the
  derivative in a Euclidean coordinate unit vector. In `deformationVariation`
  it is applied only to C∞ tests. Every derivative is bounded and compactly
  supported, so integrability of u makes every pairing a genuine integral.
  The test set is symmetric under Φ ↦ −Φ. Consequently the supremum of
  `ENNReal.ofReal` of the pairings equals the supremum of their absolute
  values: neither the sign nor clipping negative numbers loses information.
  The Frobenius bound controls both off-diagonal entries, as it should.
- **Carriers/types: PASS.** `E d` is real Euclidean d-space with its Euclidean
  norm, not a coordinate sup-norm replacement. The extended nonnegative
  variation accommodates infinity outside BD; the target excludes it wherever
  finiteness matters. Ambient functions and zero-extended measures represent
  functions and measures on Ω without imposing boundary conditions.
- **Independence of representatives: PASS.** All volume pairings and Lᵖ norms
  depend only on almost-everywhere classes on Ω. Values outside Ω play no
  role. No pointwise regularity of u is inferred from its arbitrary representative.
- **Characterization: PASS.** For integrable u the distributional strain acts
  on symmetric tests by minus the displayed pairing. Finiteness of this dual
  supremum gives a bounded functional on continuous symmetric tensor fields
  vanishing at the boundary; density and the finite-dimensional Riesz
  representation give exactly a finite symmetric matrix-valued Radon measure.
  Conversely that measure bounds all such pairings. Thus this is BD, not a
  smaller smooth class or a class defined by the conclusion. If V is its
  Frobenius variation and S is the sum of component variations used in (1.4),
  then V ≤ S ≤ d V by the pointwise inequalities between Frobenius and entrywise
  ℓ¹ norms of the polar matrix. This changes allowed domain/dimension constants,
  not the theorem. The test-space zero field exists even on the empty set.
- **Arbitrary choice: PASS.** These definitions contain no `Classical.choose`
  fallback. `noncomputable` supremum/integration is not selection of a convenient
  strain. Used outside its integrability hypotheses the totalized pairing could
  be junk; none of these targets makes that use. A fitting Lipschitz chart is
  only geometric data: its six fields do not assume a trace, compactness, or a
  Korn estimate. Exact local equality and positive radius prevent vacuous charts.

## Independent check of the Lipschitz generalization

The C¹-to-Lipschitz change is disclosed in the note and retains the concrete
Euclidean setting of `plan.md`, section 14. This use is the BD boundary theory
needed for plasticity. It is not justified by treating Lipschitz as synonymous
with C¹. Here is my proof sketch of the added setting.

On a Lipschitz graph patch, choose d linearly independent directions in a small
cone about the inward vertical direction. The graph remains a Lipschitz graph
in each of these directions, with a transverse angle bounded away from zero.
For a smooth w, differentiate w·ξ along ξ; its derivative is ξᵀEwξ, so one
never estimates the full gradient by the symmetric gradient. Integrating along
short segments and then over the graph, and using that these ξ span the target,
gives the localized trace estimate

    ‖γw‖_{L¹(∂Ω)} ≤ Aδ⁻¹ ‖w‖_{L¹(Uδ)} + A |Ew|(Uδ),

for small δ, with an interior boundary collar Uδ and constants depending only
on a finite set of domain charts. Partitions of unity add terms controlled by
‖w‖₁. Smooth approximation up to the boundary is obtained by shifting each
localized field a short distance inward and mollifying, then summing; the
cutoff derivative errors converge in L¹, giving strict approximation. For two
approximants the estimate bounds their boundary difference by their L¹
difference and the sum of their strain masses in Uδ. Weak convergence of
strains plus convergence of their total variations prevents mass escaping to
the boundary. Choose the collar first, with small limiting strain mass, and
then the approximation index. Boundary values are therefore Cauchy in L¹.
This constructs one trace from the whole smooth vector field, avoiding any
assumption that separately chosen directional traces are already consistent.
The smooth integration-by-parts identities pass to the limit. The usual BD
trace bound follows, as does bounded extension by zero to a fixed ball.

For compactness, the zero extensions have uniformly bounded strain and support
in that ball. The distribution identity
Δwᵢ = Σⱼ ∂ⱼ(2Eᵢⱼw − δᵢⱼ tr Ew) gives a convolution representation using first
derivatives of the Laplace fundamental solution. These kernels are locally
integrable. Their translations converge in local L¹, uniformly after integration
against measures of bounded total variation. Hence a modulus tending to zero,
not a linear-in-translation estimate, controls translations of the extended
fields. The L¹ compactness criterion applies. In dimension one use the usual
BV translation estimate. Lower semicontinuity of the variational supremum
puts the limit back in BD. This proves the compactness assertion on precisely
the displayed Lipschitz domains, including disconnected ones.

## Mechanical checks and audit boundary

`mfg.py coherence` reported 1097 notes, zero problems, and no warning about a
zero-argument Prop in any of these statement closures. It separately reported
426 upstream declarations without notes across the project; that inventory
warning is not a mathematical assumption. The target-specific upstream entries
are addressed below. The exported local closures were inspected as well as the
source files, so structure fields were not hidden by abbreviated signatures.

The target exists only in its challenge, with `sorry` as the target proof.
There is no production implementation of this declaration under `lean/`.
This is a fidelity verdict on the statement, not a claim of a checked proof.
No other auditor's comparison or seeded-test fixture was read. No audit record,
approval, or Git write was made. The only repository files changed are the four
requested comparisons. The completed comparison is checked with `mfg.py audit-form`.

The target's unnoted upstream inventory consists of `Real`, `StrictMono`,
`nhds`, `MeasureTheory.Measure.restrict`, `Bornology.IsBounded`, `Filter.atTop`,
`Filter.Tendsto`, `ENNReal`, `IsOpen`, `MeasureTheory.eLpNorm`, and `Set`.
Their roles are scalar/carrier, domain boundedness and openness, subsequence
order, restricted measure, and the ordinary L¹ convergence statement. None is
an additional mathematical premise or a disguised compactness assertion.

Verdict: PASS

The note and target state Remark 2.4's full sequential L¹ result. The disclosed
Lipschitz extension is mathematically valid by the above sketch, all norms and
integrals are guarded, and no excess hypothesis or weak target was found.

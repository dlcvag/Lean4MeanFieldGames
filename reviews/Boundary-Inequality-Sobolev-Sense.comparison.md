# Boundary-Inequality-Sobolev-Sense — fidelity comparison

Audit by codex (OpenAI), 3 December 2026. Independent review; no other comparison or seeded-test fixture was read.

## Source premises (recorded before opening the note body or Lean)

The cited books were read in the shared checkout at `literature/books/foundations/`; this worktree has no literature directory. Bibliography keys and editions were checked against `bibliography/mfgv10_nn.bib`.

GilbargTrudinger2001.pdf §8.1, p. 179: Ω⊂R^d is a domain; for u∈W^{1,2}(Ω), u≤0 on ∂Ω means u^+∈W_0^{1,2}(Ω). Inequalities u≤v are interpreted by applying this to u−v; comparison with a real constant k is used there. These definitions do not require an elliptic equation or its coefficient assumptions. The Sobolev spaces and the closure definition are those in §7.5, pp. 153–154. Section 8.10 p. 202, visually checked (PDF p. 214), gives a definition on T⊂closure Ω by approximation of u^+ in W^{1,2}(Ω) by C_0^1(closure Ω−T) functions. This is an approximation condition away from T, not pointwise evaluation of an arbitrary representative. Localizing to a relatively open boundary portion can be expressed with smooth cutoffs supported in an ambient open neighborhood. Extending the exponent beyond 2, allowing unbounded Ω with negative k, and using p=∞ require separate justification: constants need not be integrable on unbounded Ω, and strong W^{1,∞} closure is stricter than zero continuous boundary values.

## Binder and hypothesis inventory

Shared rows apply to both BoundaryLE and BoundaryLEOn; rows naming one definition apply only there. The bundled W1p and closure conditions are expanded explicitly.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level | typing | No mathematical premise. |
| E : Type | ruled | docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on the setting of the TauCeti Sobolev spaces. |
| MeasurableSpace E | typing | Measurable structure, identified with Borel below. |
| NormedAddCommGroup E | ruled | docs/SPEC_CHANGES.md, same setting ruling. |
| InnerProductSpace ℝ E | ruled | docs/SPEC_CHANGES.md, same setting ruling. |
| FiniteDimensional ℝ E | ruled | docs/SPEC_CHANGES.md, same setting ruling. |
| BorelSpace E | typing | Fixes the measurable structure to Borel sets. |
| mu : Measure E | ruled | docs/SPEC_CHANGES.md, same setting ruling. |
| mu.IsAddHaarMeasure | ruled | docs/SPEC_CHANGES.md, same setting ruling; positive locally finite Haar measure. |
| Omega : Opens E, underlying set | source | The open domain in the source's Sobolev definition. |
| Omega.isOpen | source | Openness, with no boundary regularity. |
| p : ENNReal | ruled | plan.md section 14 exponent range; the generalization and the distinct ∞ interpretation are checked below. |
| Fact (1 ≤ p) | ruled | plan.md section 14; GT's p=2 is extended to Sobolev exponents ≥1 with the justification below. |
| u : W1p mu Omega p | source | The function being compared on the boundary. |
| u's Lp value component | source | Integrability of the function. |
| u's Lp gradient component | source | Integrability of its weak gradient. |
| u's weak-derivative graph membership | source | Distributional first derivatives. |
| Weak derivative: ∀ v : E | source | Every derivative direction. |
| Weak derivative test: toFun | source | Arbitrary real test function. |
| Weak derivative test: contDiff' | source | Smoothness. |
| Weak derivative test: hasCompactSupport' | source | Compact support. |
| Weak derivative test: tsupport_subset' | source | Closed support inside Omega, not just compact support in a restricted measure. |
| k : ℝ | source | Arbitrary comparison level; the infinity caveat below is essential. |
| BoundaryLEOn: B : Opens E, underlying set | ruled | docs/SPEC_CHANGES.md, 25 November 2026, “the portion B in BoundaryLEOn becomes open”; only relatively open portions are claimed. |
| BoundaryLEOn: B.isOpen | ruled | docs/SPEC_CHANGES.md, same expressly approved open-portion ruling. |
| BoundaryLEOn: ∀ ζ : E → ℝ | ruled | docs/SPEC_CHANGES.md, 24 and 25 November 2026 entries recording the cutoff definition and its open-portion restriction. |
| BoundaryLEOn: ContDiff ℝ ∞ ζ | ruled | docs/SPEC_CHANGES.md, same cutoff definition; smooth localization. |
| BoundaryLEOn: HasCompactSupport ζ | ruled | docs/SPEC_CHANGES.md, same cutoff definition; global compact support. |
| BoundaryLEOn: tsupport ζ ⊆ B | ruled | docs/SPEC_CHANGES.md, same open-portion ruling; localization inside B. |
| BoundaryLEOn: ∀ x, 0 ≤ ζ x | ruled | docs/SPEC_CHANGES.md, same cutoff definition; restriction to nonnegative tests loses nothing, as checked below. |
| BoundaryLE: ∃ w : W1p mu Omega p | source | A Sobolev representative of the positive part. |
| BoundaryLE: w ∈ w1p0Submodule mu Omega p | source | The positive part lies in the norm closure of test functions. |
| BoundaryLE: value w =ᵐ[mu.restrict Omega] max (value u − k) 0 | source | Exact a.e. identification with the positive part, not an inequality or integral surrogate. |
| BoundaryLEOn: ∃ w : W1p mu Omega p, after the cutoff hypotheses | ruled | docs/SPEC_CHANGES.md, cutoff definition; w may depend on ζ. |
| BoundaryLEOn: w ∈ w1p0Submodule mu Omega p | ruled | docs/SPEC_CHANGES.md, cutoff definition; local product is in the norm closure. |
| BoundaryLEOn: value w =ᵐ[mu.restrict Omega] ζ * max (value u − k) 0 | ruled | docs/SPEC_CHANGES.md, cutoff definition; exact local positive part. |
| Each w's Lp value field | source | Actual Lp membership of the positive part or localized product, not a hidden hypothesis on u. |
| Each w's Lp gradient field | source | A gradient in Lp for that witness. |
| Each w's weak-derivative graph membership | source | The recorded gradient weakly differentiates the recorded value. |
| w1p0Submodule: membership in the closure of the range of test-function jets | source | The source's W_0 definition in §7.5; p=∞ retains the literal norm closure. |
| W1p / w1p0Submodule vector-subspace and closedness proof fields | typing | Constructed packaging of the displayed graph and closure. |

The nonnegative-test row includes its point binder x. The test-function fields listed for the weak derivative also apply to the test-function range whose closure defines w1p0Submodule. No unlisted structure imposes an elliptic equation, an energy estimate, or a trace theorem.

## Source against note; note against Lean

`lean/AnalysisBase/Spec/Sobolev/BoundaryInequality.lean` implements the two numbered conditions in the note literally. Both ask for a W1p element belonging to the zero submodule, then identify its value with the appropriate expression a.e. for mu restricted to Omega. The cutoff universal quantifier precedes the existential w, so there is no erroneous requirement that one w work for every cutoff. Every cutoff has actual compact closed support inside the open B. No pointwise values of an arbitrary Sobolev representative on frontier Omega occur.

For p=2, k=0, BoundaryLE is exactly GT §8.1. A general level is the same condition on (u−k)^+. For finite p this definition and its local cutoff form are meaningful without smooth boundary or a trace theorem. The note explicitly identifies the local definition as a cutoff version on relatively open portions and says it is not literally GT §8.10, does not cover singletons in general, and does not prove equivalence to GT's more general approximation definition. I am not recording an equivalence theorem or coverage of GT's full arbitrary-T definition. The 25 November ruling specifically authorizes this open-portion scope.

Independent checks on the generalization: finite-dimensional coordinates and positive rescaling of Haar measure preserve a.e. equality, weak derivatives, and Sobolev norm closures. For any 1≤p<∞, the Lipschitz positive-part chain rule gives local W1p regularity of (u−k)^+. Multiplication by a smooth compactly supported cutoff gives global Lp value and gradient even for negative k: the extra constant and its cutoff derivative are supported in a compact set of finite measure. If the support lies inside Omega, zero extension and mollification within Omega place the product in W_0^{1,p}; hence the local condition is automatic on portions entirely inside Omega. Near the boundary it requires precisely local approximation by functions vanishing there. The same argument works for p=1; it requires no reflexivity or weak subsequence argument.

For signed tests, given smooth ζ with compact support in B choose nonnegative smooth η supported in B with η=1 on tsupport ζ. The nonnegative-test condition supplies η(u−k)^+ in W_0. Multiplying by ζ, a smooth bounded function with bounded derivative, preserves W_0 by multiplying an approximating test sequence. Its value is ζ(u−k)^+. Thus limiting to ζ≥0 loses no local test. Existence of η is guaranteed because B is open and tsupport ζ is compactly contained in B.

For p=∞ this mollification argument is not valid in general in the strong W1∞ norm. The note does not use it: both definitions at that exponent mean literal membership in the strong norm closure and explicitly are not boundary-only conditions. A W1∞-convergent sequence of smooth functions has locally uniformly convergent values and gradients, because continuous differences have supremum equal to essential supremum on open sets. Its limit has a C^1 representative in Omega. Therefore the note's interior regularity warning is mathematically correct. It does not assert that C^1 regularity alone is sufficient for membership in W_0^{1,∞}.

The unbounded-domain caveat is also real and explicitly retained in Fidelity. With finite p, negative k may make (u−k)^+ fail Lp on an infinite-measure domain. The global condition then includes a condition at infinity; its informal boundary reading in Statement must be read with this stated caveat. The exact numbered condition remains correct without any boundedness assumption. For k≥0, (u−k)^+≤|u|, so that particular integrability obstruction disappears. Finite-p Lp tails and cutoffs at infinity allow the usual removal of compact support at infinity without extra boundary data. The note does not claim that global and local conditions coincide on every unbounded domain.

The additional Ladyzhenskaya–Ural'tseva mention is explicitly marked unverified because its book is absent from literature. It supplies no premise or claimed equivalence in this audit; the cited GT passages are present and were checked.

## Separate definition judgments

- Body: PASS for both definitions, with their literal closure meanings and the caveats explicitly stated by the note.
- Carrier/type: PASS. W1p supplies real Lp values and gradients. The existential w must genuinely be in W_0, so nonintegrable positive parts cannot be accepted by a totalized coercion. B is a bundled open set.
- Independence of representatives: PASS. A.e.-equal value representatives remain a.e. equal after subtraction, max and multiplication. All identifications use the same restricted bulk measure, and gradient uniqueness prevents hidden choices of a gradient for w.
- Characterization: PASS. The global predicate is the GT positive-part condition in its stated source case and the declared finite-p generalization. The local predicate is the expressly delimited cutoff condition, not a claim to have formalized every subset T allowed by §8.10. At ∞ the note expressly changes the interpretation to strong closure.
- Arbitrary choice: PASS. Existential w is identified exactly a.e.; no `Classical.choose`, zero fallback, or arbitrary boundary representative determines truth. Every allowable cutoff is tested.

## Counterexample probes, vacuity, and known traps

These are probes of tempting stronger interpretations, not failures of the note's qualified definitions:

1. On Omega=ℝ, u=0, k=−1 and p=2, BoundaryLE is false because its witness would have value 1 in L2(ℝ). The topological boundary is empty. This is exactly the note's condition-at-infinity caveat; the local cutoff condition holds for every B because each compactly supported ζ is itself a test function on ℝ.
2. On (−2,2), u=max(0,1−|x|), k=0, p=∞, the global condition fails although the continuous boundary values vanish. The local condition also fails for B=(−3/2,3/2): choose ζ=1 on the support of u. Its weak gradient jumps at 0, and continuous derivatives cannot converge to that jump in essential supremum norm. This is the note's explicit endpoint example, so no incorrect density conclusion is needed.
3. For an arbitrary B with empty interior only ζ=0 would be allowed. The new `Opens E` binder excludes the problematic singleton B={0} on Ω=(0,1), and an open neighborhood of 0 tests the nonzero boundary value of u=1. B=empty still gives the correctly empty portion.

Both predicates are satisfiable: u=0, k=0 admits w=0 for the global condition and for every local cutoff, with no geometric hypothesis. For p<∞ on (0,1), u=1, k=0 violates both the global condition and the local condition near an endpoint, so neither relation is identically true. Nonzero smooth compactly supported functions give further examples.

There is no numerical integral in these predicates and no division or default derivative. In their Sobolev dependencies the weak pairings are integrable by Hölder and test functions have tsupport inside Omega. Scalar codomains are fixed; no false L∞ duality identification or weak compactness assertion occurs. This is a definition note, with no theorem estimate to weaken. The witness w depends on u, k and the fixed domain/exponent/measure, and locally also on ζ, exactly as required. No uniform bound independent of ζ is asserted.

## Mechanical warning check and scope

The full coherence run was blocked before analysis by permissions on the shared memory lock. Streaming the requested records and their local closures in the stored production export found no non-theorem `prop: true` entries. Inspection of the current source likewise finds no argument-free proposition hidden as an assumption; both predicates have their displayed arguments. This targeted check is not a fresh export or build. No other comparison was read.

Verdict: PASS

The Lean matches the literal definitions, and the note explicitly states the two material limitations: its open-portion scope and the failure of a boundary-only reading at p=∞ or, globally, at negative levels on infinite-measure domains. Those limitations are not silently treated as the full source theorem.

# Sobolev-Spaces-Open-Sets — fidelity comparison

Audit by codex (OpenAI), 3 December 2026. Independent review; no other comparison or seeded-test fixture was read.

## Source premises (recorded before opening the note body or Lean)

The cited books were read in the shared checkout at `literature/books/foundations/`; this worktree has no literature directory. Bibliography keys and editions were checked against `bibliography/mfgv10_nn.bib`.

Evans2010.pdf, §5.2.1 pp. 256–257 and §5.2.2 pp. 258–259: U is an open subset of real Euclidean space; scalar functions are real valued, Lebesgue measure is understood. For every 1 ≤ p ≤ ∞ and nonnegative integer k, W^{k,p}(U) consists of locally integrable u whose distributional partial derivatives D^αu exist and belong to L^p(U) for every multiindex |α| ≤ k, including α=0. For every test function φ∈C_c^∞(U), ∫uD^αφ=(-1)^|α|∫D^αu φ. Derivatives and functions are identified a.e. W_0^{k,p} is the norm closure of C_c^∞(U), including the p=∞ norm closure; this is not automatically the class of all zero-trace Lipschitz functions. No boundedness or boundary regularity is required for the definitions. The endpoint signs were verified visually on printed p. 258 (PDF page 273), because OCR changes ≤ to <.

## Binder and hypothesis inventory

The shared parameter rows apply separately to each of `W1p`, `w1p0Submodule`, and `Wkp`. The remaining rows expand their carriers and defining conditions, including the upstream bundles reached by these abbreviations. No challenge is associated with this definition note.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of E | typing | Universe polymorphism has no mathematical premise. |
| E : Type | ruled | docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces. |
| MeasurableSpace E | typing | Supplies the measurable structure, fixed to the Borel structure below. |
| NormedAddCommGroup E | ruled | docs/SPEC_CHANGES.md, same owner ruling. |
| InnerProductSpace ℝ E | ruled | docs/SPEC_CHANGES.md, same owner ruling. |
| FiniteDimensional ℝ E | ruled | docs/SPEC_CHANGES.md, same owner ruling; excludes the infinite-dimensional test-function collapse. |
| BorelSpace E | typing | Identifies the supplied measurable structure with the Borel sets. |
| mu : Measure E | ruled | docs/SPEC_CHANGES.md, same owner ruling, allowing additive Haar measure. |
| mu.IsAddHaarMeasure | ruled | docs/SPEC_CHANGES.md, same owner ruling; not an arbitrary possibly zero measure. |
| Omega : Opens E, underlying set | source | Evans's open domain U. |
| Omega.isOpen | source | Openness is part of the domain, not an extra regularity premise. |
| p : ENNReal | source | The extended exponent includes infinity. |
| Fact (1 ≤ p) | source | Exactly Evans's exponent range. |
| Wkp: k : ℕ | source | Every nonnegative derivative order, including zero. |
| W1p jet value u : Lp ℝ p (mu.restrict Omega) | source | Zeroth derivative is in L^p, with real scalars. |
| W1p jet gradient g : Lp E p (mu.restrict Omega) | source | First weak derivatives are in L^p. |
| W1p jet subtype membership | source | The weak integration-by-parts identity in every direction against every test function. |
| Test direction v : E | source | All coordinate directions and their real linear combinations. |
| TestFunction.toFun : E → ℝ | source | Arbitrary scalar test function; zero extension from U is understood. |
| TestFunction.contDiff' | source | Smoothness of the test function. |
| TestFunction.hasCompactSupport' | source | Compact closed support. |
| TestFunction.tsupport_subset' | source | Closed support lies inside Omega. |
| w1p0Submodule: test-function image and membership in its norm closure | source | Evans p. 259, the closure definition. |
| WeakDerivStep: previous-order component | source | All previously recorded weak derivatives remain present. |
| WeakDerivStep: highest derivative field in Lp (E →L[ℝ] F) | source | Every next weak derivative belongs to L^p; F is the preceding finite-dimensional derivative fibre. |
| WeakDerivStep: weak-derivative graph membership, for every test function and direction | source | Iterated distributional differentiation, not a free derivative witness. |
| SobolevStage: j : ℕ | typing | Recursion index for order j+1. |
| SobolevStage.Space | typing | Carrier of the recursively constructed space. |
| SobolevStage.normedAddCommGroup | typing | Constructed normed group instance, not an assumption on the Sobolev function. |
| SobolevStage.normedSpace | typing | Constructed real vector-space instance. |
| SobolevStage.completeSpace | typing | Supplied by the closed graph construction; no completeness theorem is assumed as input. |
| SobolevStage.iteratedGradientL | typing | Constructed projection to the recorded highest derivative, not an arbitrary map parameter of Wkp. |
| Submodule carrier and its zero/addition/scalar closure proofs | typing | Package the displayed weak relation as a vector subspace. |
| ClosedSubmodule closedness proof | typing | Derived from continuous test functionals or topological closure. |

## Source against note; note against Lean

The three interface abbreviations in `lean/AnalysisBase/Interface/Sobolev/WholeSpace.lean:72–97` are exactly the TauCeti declarations claimed in the note. The manifest pins TauCeti to the quoted revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`. I followed these names into `W1p/Basic.lean`, `W1p/Zero.lean`, `Wkp/Basic.lean`, `GraphStep.lean`, and the test-function definitions, rather than treating an upstream name as evidence of fidelity.

`w1pSubmodule` is the inverse image of the weak-derivative graph under the value/gradient map. Its membership characterization tests every direction against every smooth compactly supported test function. The gradient is converted to the functional v ↦ ⟨v,g⟩; over real scalars this is the note's inner product order. `w1p0Submodule` is literally the closure of the range of `W1p.ofTestFunctionₗ`, whose value and gradient are the classical test function and its gradient. The range is not all functions compactly supported relative to a restricted measure.

`Wkp` at zero is Lp, at one is W1p, and at each further order is a graph of a weak derivative of the previously highest field. By taking coordinates in an orthonormal basis, these are exactly all partial derivatives of the relevant orders. Conversely assemble the coordinate weak derivatives into multilinear fields; distributional derivatives commute and uniqueness identifies duplicate ordered partials. Finite-dimensional norm equivalence gives the same space and topology as Evans. At first order the norm is the Lp norm of the Euclidean value-gradient pair. At later orders the construction uses Euclidean products of graph norms and operator norms on derivative fibres. It need not give the standard Hilbert norm at p=2 and k≥2; the note correctly claims Banach spaces, not an isometric identification with Evans's H^k norm.

For the recorded Haar generalization, choose an orthonormal linear isometry E≃ℝ^d. Haar measure is a positive finite constant multiple of Lebesgue measure. That constant multiplies both sides of each weak identity and scales finite-p norms by a positive factor, leaving the zero subspace closure unchanged; the essential supremum is unchanged. This also explains why the extra setting does not change the source's mathematics. Dimension zero has just the zeroth value and the uniquely zero positive-order derivatives, which is consistent.

## Separate definition judgments

- Body: PASS for all three. The weak derivative, zero-boundary closure, and higher-order recursion are the stated constructions.
- Carrier/type: PASS. W1p is presented as a submodule and used through its coerced subtype; w1p0Submodule is a closed submodule of that space; Wkp is a recursively defined type. Every function and derivative has Lp membership, including local integrability for p≥1.
- Independence of representatives: PASS. All components are Lp classes. Test pairings are invariant under a.e. equality. Weak derivative uniqueness ensures that equal value classes cannot conceal distinct gradients or higher derivatives.
- Characterization: PASS. The coordinate argument above proves equivalence to Evans's weak partial derivative definition, and the closure is exactly his closure, for p=∞ as well as finite p.
- Arbitrary choice: PASS. Classical representative selection inside Lp does not affect the quotient operations or graph relations. No unsupported derivative is set to zero to admit a function.

## Vacuity, junk values, readability, and traps

Zero jets satisfy every defining identity; a nonzero smooth bump in any nonempty positive-dimensional open domain gives a nonzero member. Infinite-dimensional vacuity is excluded by the interface's finite-dimensional binder. On the empty open set the zero Lp space is the mathematically correct result.

All test-function pairings are integrable: a smooth compactly supported test function and its derivative are in the conjugate Lp space, and the value/gradient is in Lp. The proof of `mem_w1pSubmodule_iff` explicitly establishes integrability before splitting the integral. In the higher stages the same Hölder argument applies in a complete finite-dimensional derivative fibre. Differentiation is applied to smooth test functions, so `fderiv`/`lineDeriv` junk values cannot trivialize the relation. There is no division-by-zero branch. The p=1 conjugate endpoint uses L∞ tests, and p=∞ uses L1 tests; no assertion about the full dual of L∞ is made.

Each hypothesis has a standard finite-dimensional Sobolev interpretation. The exact compact-support field `tsupport_subset'` prevents the known restricted-measure support trap. No weak compactness conclusion is drawn from an L1 bound. These are definition targets, not weaker lemmas substituted for an existence or embedding theorem. No theorem constants or existential estimates are claimed.

## Mechanical warning check and scope

`python3 tools/mfg.py coherence` failed before analysis because the sandbox cannot open `~/WorkLocal/lean4mfg/memory.lock`. I did not bypass the lock to load the export. Instead I streamed only the requested records in the existing `.lake/build/lean4mfg/production.json` and inspected their local closures: none has a non-theorem entry with `prop: true`, the predicate used by `tools/coherence.py:disguised_theorems`. Direct inspection of the current definitions agrees: there is no argument-free Prop premise. This is a targeted check of the stored export plus current source, not a successful full coherence run or fresh build. No other comparison was read.

Verdict: PASS

The note accurately describes the three spaces, including the norm convention and both exponent endpoints. The only change of ambient setting is explicitly authorized in docs/SPEC_CHANGES.md and is mathematically harmless as checked above.

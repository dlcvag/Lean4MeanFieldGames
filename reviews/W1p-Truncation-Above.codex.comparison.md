# Fidelity comparison: W1p-Truncation-Above

## Premises reconstructed before opening implementation or challenge files

All requested notes declare `sources: []` and explicitly claim project-lemma or project-definition status under `plan.md` section 7. There is no printed-source theorem to reconstruct or citation in `literature/` to verify; that directory is absent in this checkout. These are independent mathematical expectations for the declared project result, not a claim to have read a printed source. The note read included its generated signature; the implementation and challenge files had not yet been opened when this premises section was written.

For a finite-dimensional real inner product space with Haar measure, open Ω, 1≤p<∞, k≥0 and real-valued W1p element u, define the W1p equivalence class represented by max(u-k,0), with weak gradient 1_{u>k}∇u. Both identities are almost everywhere. Equality of representatives a.e. must imply equality of outputs; proof arguments must not affect the class.

## Upstream definition and citation checks

Here `source` in the table refers to the explicitly identified upstream formal source, not a printed theorem. `lake-manifest.json` pins TauCeti to `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`, the revision named in the truncation note. Inspected `.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/ChainRule.lean:880`, `:913`, `:928`, `:936` and the W1p definitions in `.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean:321`, `:366`, `:567`, `:638`. No printed source is claimed by these notes. The upstream Basic module mentions Evans as background; this audit does not claim to verify that book citation in the absent literature directory.

`lean/AnalysisBase/Interface/Sobolev/WholeSpace.lean:72` is exactly an abbreviation for TauCeti.W1p. Its element has an Lp jet and a proof of weak-derivative graph membership; there are no additional project hypothesis fields. The jet has real value and E-valued gradient components. The weak graph identity is tested against smooth compactly supported functions with support inside Omega and every direction. The equivalence with HasWeakFDerivOn and the definitions in `WeakDeriv/Basic.lean:217` and `:256` include local integrability, so this is not an arbitrary gradient attached to a function. In finite dimension with Haar measure, weak gradients are unique; `W1p.ext_value` confirms equality of values determines the element.

The finite-dimensional inner product formulation is Euclidean geometry in coordinate-free notation, not an infinite-dimensional Sobolev assertion: an orthonormal basis identifies it isometrically with R^d, and Haar measure with a positive scalar multiple of Lebesgue measure. This transports the weak identities and both Lp components, so the argument applies in precisely the same Euclidean setting as plan.md section 14. The finite-dimensional assumption also prevents the vacuity of compactly supported tests in infinite dimension.

## Binder and bundle-field inventory

These rows apply to each declaration separately. Standard upstream fields determining the project abbreviation are expanded semantically as well.

| Binder or hypothesis | Classification |
|---|---|
| E : Type* | typing |
| MeasurableSpace E | typing |
| NormedAddCommGroup E | source |
| InnerProductSpace ℝ E | source |
| FiniteDimensional ℝ E | source |
| BorelSpace E | source |
| mu : Measure E | source |
| mu.IsAddHaarMeasure | source |
| Omega : Opens E, including its open-set proof | source |
| p : ENNReal | source |
| Fact (1 ≤ p), with field out : 1 ≤ p | source |
| hp : p ≠ ⊤ | source |
| k : ℝ | source |
| hk : 0 ≤ k | source |
| u : W1p mu Omega p | source |
| W1p carrier u.val: Lp value-gradient jet | source |
| Jet value component: real-valued Lp class | source |
| Jet gradient component: E-valued Lp class | source |
| Lp component measurability and finite eLpNorm | source |
| W1p membership proof u.property: weak-derivative graph identity | source |
| Weak graph tests phi : smooth test function compactly supported inside Omega | source |
| Weak graph direction v : E | source |
| Weak graph integral variable x : E | source |
| Equivalent weak-derivative field: CompleteSpace ℝ | typing |
| Equivalent weak-derivative field: value locally integrable on Omega | source |
| Equivalent weak-derivative field: every directional gradient locally integrable on Omega | source |
| Equivalent weak-derivative field: integration by parts for each test and direction | source |
| Conclusion point x : E, almost everywhere for mu.restrict Omega | ruled (plan.md section 7, project lemmas and definitions) |

## Definition verdicts and independent justification

Body: PASS. `lean/AnalysisBase/Interface/Sobolev/Boundary.lean:152` directly abbreviates `TauCeti.W1p.posPartAbove hp hk u`. The upstream body invokes posPartAboveOfMemLp using the proved Lp membership of max(u−k,0), and constructs its value-gradient pair with W1p.mk. Value and gradient identities are restated at interface lines 158 and 166. No challenge is promised for this definition.

Carrier/type: PASS. The result is the same real-valued W1p space as u, on the same domain and measure at the same exponent, not merely an unbundled function with an asserted derivative. For k≥0, 0≤max(u−k,0)≤abs(u), giving global Lp control, and the indicator gradient has norm at most the original gradient. The weak chain rule supplies the missing graph membership.

Representative independence: PASS. Changing u on a null set changes max(u−k,0) only on that null set. The value identity and W1p.ext_value therefore determine the same output element. The gradient formula is asserted a.e., not at arbitrary representatives' exceptional points. Proof irrelevance makes choices of hp and hk immaterial.

Characterization: PASS. Its a.e. value is exactly the desired scalar truncation; a.e. value uniquely determines a W1p element. The gradient is precisely 1_{u>k}∇u, including a.e. vanishing on the level set. This is more than mere consistency with a truncation axiom. Independently, approximate the positive-part function by smooth Lipschitz functions with uniformly bounded derivatives and use the finite-p weak chain rule; the resulting value and indicator gradient are Lp, giving the graph element just described. Equality on level sets follows from the Sobolev level-set property embodied in the upstream chain rule.

Arbitrary choice: PASS. Lp construction may select representatives, but the a.e. value identifies a unique class; there is no arbitrary mathematical output or zero fallback. The output depends on u,k and the ambient data, not on hp,hk proof witnesses.

The finite-exponent limitation is expressly disclosed; this definition does not claim to construct the infinity endpoint. k=0 and p=1 are covered. For k<0, u=0 on R with Lebesgue measure would produce a nonzero constant outside finite Lp, explaining the nonnegative-level condition without assuming finite measure. Zero functions, and smooth compactly supported nonnegative bumps at level zero, witness nonvacuity. The support of test functions is inside the open domain, not merely compact with respect to a restricted measure. Weak graph integrals are integrable, and no junk fderiv, division, L∞ dual representation or weak-L1-compactness premise is used. The notation and scope are mathematically readable.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. No warning specific to this note was printed. It also reported stale ledger/book output and 476 upstream declarations lacking notes globally. No argument-free Prop warning was printed for these declarations; the inspected membership predicates have the function, measure, domain and derivative parameters their meaning requires. Generated-output findings were left unchanged. No build or audit recording was performed, and no other comparison was read.

Verdict: PASS — the definition and estimates have the advertised meaning within the explicitly stated finite-exponent scope.

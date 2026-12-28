# Fidelity comparison: Truncation-Gradient-Norm

## Premises reconstructed before opening implementation or challenge files

All requested notes declare `sources: []` and explicitly claim project-lemma or project-definition status under `plan.md` section 7. There is no printed-source theorem to reconstruct or citation in `literature/` to verify; that directory is absent in this checkout. These are independent mathematical expectations for the declared project result, not a claim to have read a printed source. The note read included its generated signature; the implementation and challenge files had not yet been opened when this premises section was written.

For a finite-dimensional real inner product space with compatible Borel measurable structure and additive Haar measure, open Ω, 1≤p<∞, k≥0 and any real-valued W1p element u, truncation has gradient norm at most that of u almost everywhere on Ω, and the same inequality holds between Lp gradient norms. The omitted infinity endpoint needs the separately acknowledged construction.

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

## Comparison and independent proof

The two statements at `lean/AnalysisBase/Sobolev/PosPartGradient.lean:30` and `:42` match `Challenges/AnalysisBase/Sobolev/PosPartGradient.lean` and the prose. The pointwise result uses the restricted measure, so it says almost everywhere inside Omega, with no assertion about chosen representative values outside it. The second norm is the Lp norm of the gradient, not the full W1p norm.

The interface gradient identity is exactly 1_{u>k} times the original gradient, almost everywhere. On that set the norms are equal; outside it the new gradient has norm zero. Monotonicity of the Lp norm yields the second conclusion. This is the independent proof sketch for the project lemma. No constant is hidden: the bound has coefficient one, uniformly in all allowed data. The null exceptional set may depend on u and k, as an a.e. claim permits.

The restriction p<∞ is explicitly stated and explained in Fidelity: this constructor's chain rule is finite-exponent only; the true infinity endpoint needs a separate construction, as permitted in plan.md sections 7 and 14. p=1 and k=0 are included. k≥0 ensures global Lp membership on domains of infinite measure. The result does not claim that negative-level truncation always belongs to W1p.

Nonvacuity: u=0 works on any allowed domain; a nonnegative smooth compactly supported bump on R^d gives a nonzero example at k=0. The gradient is a weak gradient of a bundled Sobolev element, never a default-zero fderiv. Membership guarantees finite Lp norm, and the underlying integration-by-parts products are integrable by local integrability and smooth compact support (also checked by Holder in the upstream graph equivalence). There is no division, meaningless infinite norm conversion, or accidental integral zero. Changes of a.e. representatives do not change either norm or the a.e. inequality. No L∞ duality or L1 weak-compactness claim occurs; target E is finite dimensional and thus complete. The target is the full estimate stated, not a replacement for the separate endpoint result.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. The book fragment differs from this note, and task `W1P-GRADIENT-POSPART-NORM` remains open. It also reported stale ledger/book output and 476 upstream declarations lacking notes globally. No argument-free Prop warning was printed for these declarations; the inspected membership predicates have the function, measure, domain and derivative parameters their meaning requires. Generated-output findings were left unchanged. No build or audit recording was performed, and no other comparison was read.

Verdict: PASS — the definition and estimates have the advertised meaning within the explicitly stated finite-exponent scope.

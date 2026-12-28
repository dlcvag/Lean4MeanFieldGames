# Fidelity comparison: Torus-Sobolev-Smooth-Multiplier

Auditor: codex. Source premises below were written before opening the Lean or challenge; only citation-locating lines of the notes had been consulted. No other auditor's comparison was read.

## Source premises reconstructed first

Checked `literature/books/foundations/Evans2010.pdf`, §5.2.3 Theorem 1(iv), printed pp. 261–262. For an open Euclidean U, Sobolev order k, exponent 1 ≤ p ≤ ∞, every u in Wᵏᵖ(U), every compactly supported smooth scalar multiplier ζ in U, and each multiindex α with |α|≤k, ζu is in Wᵏᵖ(U) and satisfies the full Leibniz formula. The k=1 formula is ∂ᵢ(ζu)=ζ∂ᵢu+u∂ᵢζ for each coordinate i, almost everywhere. No essential boundedness of u is required. Compact support of ζ supplies bounded coefficients on an arbitrary open domain. The proof uses ζ times a test function in the weak derivative identity. On a compact torus smoothness supplies bounded coefficients without a separate support condition, but that is a periodic analogue, not literally the printed domain. The output depends on u and ζ, with no new quantitative constant.

Verdict: PASS
The note is an explicitly first-order periodic adaptation of Evans's smooth-multiplier theorem. The full weak Leibniz formula and all exponents 1≤p≤∞ are present. Smoothness and periodicity are genuine bundled hypotheses and supply the bounds needed by the proof.

## Binder and bundle inventory

The table includes output binders and expands the Sobolev subtype and the smooth-test bundle used in its defining predicate. Native Mathlib Lᵖ, continuous-linear-map and submodule implementations add no independent mathematical hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, including d=0 | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| p : ℝ≥0∞ | source |
| [Fact (1 ≤ p)], with field Fact.out : 1 ≤ p | source |
| u : Torus.W1p d p | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| φ : SmoothPeriodic d, the multiplier | ruled (plan.md section 7, disclosed first-order case; section 14, periodic calculus) |
| φ.toFun : EuclideanSpace ℝ (Fin d) → ℝ | source |
| φ.smooth : ContDiff ℝ ∞ φ.toFun | source |
| φ.periodic : IsPeriodic φ.toFun | ruled (pending_decisions.md, D1; plan.md section 14) |
| k : Fin d → ℤ in φ.periodic | typing |
| x : EuclideanSpace ℝ (Fin d) in φ.periodic | typing |
| ∃ w : Torus.W1p d p (output witness) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| i : Fin d in the derivative conclusion | source |
| x : UnitAddTorus (Fin d) in each almost-everywhere output formula | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| u.val : Ambient d p (subtype carrier) | typing |
| u.val.1 : Lp ℝ p μ (value class) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| u.val.2 : Fin d → Lp ℝ p μ (coordinate derivative classes) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| u.property : u.val ∈ weakGradientGraph d p | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| i : Fin d in the graph property for u | source |
| ψ : SmoothPeriodic d, universally quantified in the graph property for u | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| w.val : Ambient d p (subtype carrier) | typing |
| w.val.1 : Lp ℝ p μ (value class) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| w.val.2 : Fin d → Lp ℝ p μ (coordinate derivative classes) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| w.property : w.val ∈ weakGradientGraph d p | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| i : Fin d in the graph property for w | source |
| ψ : SmoothPeriodic d, universally quantified in the graph property for w | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| ψ.toFun : EuclideanSpace ℝ (Fin d) → ℝ, for every graph test | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| ψ.smooth : ContDiff ℝ ∞ ψ.toFun, for every graph test | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| ψ.periodic : IsPeriodic ψ.toFun, for every graph test | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| k : Fin d → ℤ in ψ.periodic | typing |
| x : EuclideanSpace ℝ (Fin d) in ψ.periodic | typing |
| Cell.val : Fin d → ℝ used by torusSection | typing |
| Cell.property : ∀ i, Cell.val i ∈ Ioc 0 1 | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| i : Fin d in Cell.property | typing |

## Source against note; note against Lean

Checked `vault/AnalysisBase/Sobolev/Torus-Sobolev-Smooth-Multiplier.md`, `lean/AnalysisBase/Sobolev/TorusProducts.lean:192`, and `Challenges/AnalysisBase/Sobolev/TorusProducts.lean:23`. The challenge imports specification material and not its solution.

The source has all Sobolev orders k and a multiplier compactly supported inside U; the note expressly restricts to k=1 and replaces that setting with a compact torus and a globally smooth integer-periodic lift. Its Statement uses W¹ᵖ, and its Fidelity section explicitly says the higher-order source formula is not claimed. This meets the restricted-case rule in plan.md section 7. Evans's standing exponent range is 1≤p≤∞, confirmed visually on printed p. 258; OCR alone incorrectly rendered some inequality symbols. The target has no unnecessary finite-p or bounded-u assumption.

Independent periodic proof: for every smooth periodic test ψ, φψ is another such test. Apply the weak derivative identity for u to φψ and expand ∂ᵢ(φψ). Rearranging gives ∫(φDᵢu+u∂ᵢφ)ψ=−∫φu∂ᵢψ. Compactness makes φ and each ∂ᵢφ bounded, so both the value and proposed derivatives belong to Lᵖ for every p≥1, including ∞, and all the displayed products are integrable. There is no boundary term and no need for the lift to have compact support in ℝᵈ. In dimension zero the multiplier is a scalar. This justifies the adopted periodic generalization and the omitted Euclidean support condition.

The conclusion uses `φ.toTorus` and `φ.derivToTorus`; the latter differentiates the smooth Euclidean lift before evaluating the section, not the section itself. This agrees exactly with the note's classical derivative notation. The value formula and each derivative formula are almost everywhere, as required for arbitrary Sobolev representatives.

Witness dependence: w may depend on d,p,u,φ, and its value and gradient classes are fixed by these inputs. No output constant is quantified; implicit coefficient bounds may depend on φ and its first derivatives, which is legitimate. The first-order restriction is explicit, and no stronger higher-order source result is claimed. Non-vacuity: φ=1 gives w=u for every Sobolev u, φ=0 gives zero, and nonconstant smooth periodic φ with u a nonzero constant tests the u∂ᵢφ term. The existing `constantTest` and `Torus.const` definitions provide literal Lean witnesses for the constant cases.

## Definitions, representatives and junk-value checks

The semantic closure was read in `lean/AnalysisBase/Spec/Sobolev/Torus.lean:28` and `lean/AnalysisBase/Spec/Domains/Torus.lean:24`, including the entire `SmoothPeriodic` structure at line 55. `W1p` is the subtype of the product of one native real Lᵖ class and d native derivative classes satisfying every smooth periodic integration-by-parts test. It does not assume a calculus theorem or an energy estimate. The graph's two summands have the correct sign: ∫gᵢψ+∫u∂ᵢψ=0.

Definition body: PASS. Carrier/type: PASS, this is the adopted real periodic Sobolev graph, not a space of already smooth functions. Characterization: PASS, all smooth periodic tests are present; localized tests in charts recover the distributional derivative, and conversely the distributional identities imply the periodic test identity by a partition of unity. Thus no boundary trace is silently imposed. `mem_weakGradientGraph_iff` in `lean/AnalysisBase/Sobolev/Torus.lean:68` identifies it with the integrable weak derivative predicate; `value_injective` at line 100 shows the derivative classes are determined by the value class. The source's Euclidean test convention has therefore been adapted, not replaced by an arbitrary relation. The finite maximum graph norm is equivalent to the usual finite-dimensional gradient norm and does not enter this theorem.

Representative independence: PASS. Native Lᵖ coercions choose representatives, but every output formula is almost everywhere. Changing any input representative on a null set changes the pointwise arithmetic only on that set. The torus section selects the half-open cell (0,1]ᵈ; integer periodicity makes both test values and their derivatives independent of the selected lift. `partialDeriv` is `fderiv` applied to a coordinate vector, but `SmoothPeriodic.smooth` guarantees differentiability everywhere. Differentiating the periodicity identity gives periodic derivatives, including at cell seams. No discontinuous section is itself differentiated.

Arbitrary-choice dependence: PASS. Choices of Lᵖ representatives or cell lifts do not affect a conclusion class. `value` and `gradient` are projections, not unrelated chosen functions. The measure is the product of normalized circle Haar measures, of total mass one, not the push-forward of infinite Euclidean volume. For d=0 it is the probability measure on one point; derivative quantifiers are empty but the value conclusion remains substantive.

The graph pairing is a genuine integral: Lᵖ embeds in L¹ on this probability space for every p≥1, and smooth tests and their derivatives are bounded. The Hölder conjugate in the implementation supplies the pairing, with q=∞ at p=1 and q=1 at p=∞; it is not an assumption that the full dual of L∞ is L¹. `testPairing_apply` at `lean/AnalysisBase/Sobolev/Torus.lean:50` confirms the integral interpretation. There is no division by a possibly zero quantity in the target.

## Mechanical checks and limits

`mfg.py coherence` emitted no warning about a parameter-free Prop or another semantic warning naming this statement. Its first run reported stale generated book and status editions; a later `coherence --upstream` run also reported a stale ledger. The latter reported 368 upstream declarations without notes, with no displayed example naming this target. These are repository-wide generated-record/backlog diagnostics, not hidden premises; none was repaired. Inspection of the relevant definitions found no assumed parameter-free proposition. The target and challenge signatures were compared as text and agree after whitespace normalization. This is a source/statement audit, not a new compilation or kernel replay.

Known traps: the tests are globally smooth periodic functions, not functions incorrectly called compactly supported in an open set because a restricted measure is used. The scalar range is ℝ, so there is no missing vector target hypothesis. No L¹ weak subsequence compactness is assumed: the limiting arguments use strong approximation and integrable domination. The L∞ endpoint is included. All paths here are repository-relative. The comparison is checked with `mfg.py audit-form`; no audit record or git write is made.

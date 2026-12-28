# Fidelity comparison: Torus-Sobolev-Bounded-Product

Auditor: codex. Source premises below were written before opening the Lean or challenge; only citation-locating lines of the notes had been consulted. No other auditor's comparison was read.

## Source premises reconstructed first

Checked `literature/books/foundations/EvansGariepy2015.pdf`, printed pp. 143–144 and 153, Theorem 4.4(i), and `literature/books/foundations/Brezis2011.pdf`, printed p. 269, Proposition 9.4. U (Ω in Brezis) is an arbitrary open Euclidean domain; the functions are real. For each exponent 1 ≤ p < ∞ in Evans–Gariepy, and 1 ≤ p ≤ ∞ in Brezis, and every u,v in W¹ᵖ(U) ∩ L∞(U), their product is in W¹ᵖ(U) ∩ L∞(U); for each coordinate i its weak derivative is v ∂ᵢu + u ∂ᵢv almost everywhere. There is no relation between the two input functions and no extra smoothness assumption. Weak differentiation is tested against compactly supported functions. Evans–Gariepy retains actual representatives, but the identities are almost everywhere. No quantitative norm estimate or new universal constant is asserted. The product depends on both inputs. The bibliography key ending in 2010 denotes the 2011 Brezis book, as the bibliography entry confirms.

Verdict: PASS
The source product rule, the note and Lean agree on essential boundedness of both factors, Sobolev membership and essential boundedness of the product, and the full derivative formula. The recorded periodic setting and the p=∞ endpoint introduce no excess assumption.

## Binder and bundle inventory

The table includes output binders and expands the Sobolev subtype and the smooth-test bundle used in its defining predicate. Native Mathlib Lᵖ, continuous-linear-map and submodule implementations add no independent mathematical hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, including d=0 | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| p : ℝ≥0∞ | source |
| [Fact (1 ≤ p)], with field Fact.out : 1 ≤ p | source |
| u : Torus.W1p d p | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| v : Torus.W1p d p | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| hu : MemLp (Torus.value u) ∞ μ | source |
| hv : MemLp (Torus.value v) ∞ μ | source |
| ∃ w : Torus.W1p d p (output witness) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| i : Fin d in the derivative conclusion | source |
| x : UnitAddTorus (Fin d) in each almost-everywhere output formula | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| Output MemLp (Torus.value w) ∞ μ | source |
| u.val : Ambient d p (subtype carrier) | typing |
| u.val.1 : Lp ℝ p μ (value class) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| u.val.2 : Fin d → Lp ℝ p μ (coordinate derivative classes) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| u.property : u.val ∈ weakGradientGraph d p | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| i : Fin d in the graph property for u | source |
| ψ : SmoothPeriodic d, universally quantified in the graph property for u | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| v.val : Ambient d p (subtype carrier) | typing |
| v.val.1 : Lp ℝ p μ (value class) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| v.val.2 : Fin d → Lp ℝ p μ (coordinate derivative classes) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| v.property : v.val ∈ weakGradientGraph d p | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| i : Fin d in the graph property for v | source |
| ψ : SmoothPeriodic d, universally quantified in the graph property for v | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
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

Checked `vault/AnalysisBase/Sobolev/Torus-Sobolev-Bounded-Product.md`, `lean/AnalysisBase/Sobolev/TorusProducts.lean:437`, and `Challenges/AnalysisBase/Sobolev/TorusProducts.lean:34`. The challenge imports specification material and not its solution.

Brezis's Proposition 9.4 supplies the full exponent range, and Evans–Gariepy supplies the same calculus rule in its finite-p range. Both citations and the 2011 Brezis publication date check against the local books and bibliography. The note discloses the periodic adaptation, d=0 and the change from actual representatives to Lᵖ classes. The formal `MemLp` premises require essential boundedness of values, not of gradients and not pointwise boundedness of a chosen representative everywhere. The first output conjunct retains the source's L∞ conclusion. Multiplication order in the derivative formula is immaterial over ℝ, and the displayed note uses exactly the formal order.

Independent periodic/endpoint proof: for finite p, smooth periodic convolution approximates the inputs in W¹ᵖ and preserves their essential bounds. Apply the smooth product formula, choose an almost-everywhere convergent subsequence of the strong approximations, and pass to the weak identity by dominated convergence for a bounded varying factor times a fixed Lᵖ derivative, plus strong convergence for the other terms. This is not a weak compactness assertion in L¹. Alternatively obtain that identity at p=1 alone; every input here is W¹¹ on the probability torus. Then uDv+vDu belongs to Lᵖ because u and v are essentially bounded, and uv belongs to Lᵖ and L∞, for every 1≤p≤∞. Thus the same weak identity defines the required graph element at the original p. For d=0 this is multiplication of real constants.

Witness dependence: w is allowed to depend on d,p,u,v and the boundedness evidence. Its value class is uv and its derivative classes are fixed by the displayed formula; proof choices and choices of essential bounds do not change it. There is no numerical constant in the statement and no omitted source norm estimate. Non-vacuity is witnessed by arbitrary constant inputs through `Torus.const`; in dimension one, two smooth sine/cosine inputs give a nonconstant product and nonzero derivative terms. Boundedness does not trivialize the class: nonsmooth periodic Lipschitz inputs are also allowed. This is the full bounded-product theorem in the declared periodic setting.

## Definitions, representatives and junk-value checks

The semantic closure was read in `lean/AnalysisBase/Spec/Sobolev/Torus.lean:28` and `lean/AnalysisBase/Spec/Domains/Torus.lean:24`, including the entire `SmoothPeriodic` structure at line 55. `W1p` is the subtype of the product of one native real Lᵖ class and d native derivative classes satisfying every smooth periodic integration-by-parts test. It does not assume a calculus theorem or an energy estimate. The graph's two summands have the correct sign: ∫gᵢψ+∫u∂ᵢψ=0.

Definition body: PASS. Carrier/type: PASS, this is the adopted real periodic Sobolev graph, not a space of already smooth functions. Characterization: PASS, all smooth periodic tests are present; localized tests in charts recover the distributional derivative, and conversely the distributional identities imply the periodic test identity by a partition of unity. Thus no boundary trace is silently imposed. `mem_weakGradientGraph_iff` in `lean/AnalysisBase/Sobolev/Torus.lean:68` identifies it with the integrable weak derivative predicate; `value_injective` at line 100 shows the derivative classes are determined by the value class. The source's Euclidean test convention has therefore been adapted, not replaced by an arbitrary relation. The finite maximum graph norm is equivalent to the usual finite-dimensional gradient norm and does not enter this theorem.

Representative independence: PASS. Native Lᵖ coercions choose representatives, but every output formula is almost everywhere. Changing any input representative on a null set changes the pointwise arithmetic only on that set. The torus section selects the half-open cell (0,1]ᵈ; integer periodicity makes both test values and their derivatives independent of the selected lift. `partialDeriv` is `fderiv` applied to a coordinate vector, but `SmoothPeriodic.smooth` guarantees differentiability everywhere. Differentiating the periodicity identity gives periodic derivatives, including at cell seams. No discontinuous section is itself differentiated.

Arbitrary-choice dependence: PASS. Choices of Lᵖ representatives or cell lifts do not affect a conclusion class. `value` and `gradient` are projections, not unrelated chosen functions. The measure is the product of normalized circle Haar measures, of total mass one, not the push-forward of infinite Euclidean volume. For d=0 it is the probability measure on one point; derivative quantifiers are empty but the value conclusion remains substantive.

The graph pairing is a genuine integral: Lᵖ embeds in L¹ on this probability space for every p≥1, and smooth tests and their derivatives are bounded. The Hölder conjugate in the implementation supplies the pairing, with q=∞ at p=1 and q=1 at p=∞; it is not an assumption that the full dual of L∞ is L¹. `testPairing_apply` at `lean/AnalysisBase/Sobolev/Torus.lean:50` confirms the integral interpretation. There is no division by a possibly zero quantity in the target.

## Mechanical checks and limits

`mfg.py coherence` emitted no warning about a parameter-free Prop or another semantic warning naming this statement. Its first run reported stale generated book and status editions; a later `coherence --upstream` run also reported a stale ledger. The latter reported 368 upstream declarations without notes, with no displayed example naming this target. These are repository-wide generated-record/backlog diagnostics, not hidden premises; none was repaired. Inspection of the relevant definitions found no assumed parameter-free proposition. The target and challenge signatures were compared as text and agree after whitespace normalization. This is a source/statement audit, not a new compilation or kernel replay.

Known traps: the tests are globally smooth periodic functions, not functions incorrectly called compactly supported in an open set because a restricted measure is used. The scalar range is ℝ, so there is no missing vector target hypothesis. No L¹ weak subsequence compactness is assumed: the limiting arguments use strong approximation and integrable domination. The L∞ endpoint is included. All paths here are repository-relative. The comparison is checked with `mfg.py audit-form`; no audit record or git write is made.

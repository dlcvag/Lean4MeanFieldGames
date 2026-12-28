# Fidelity comparison: Torus-Lipschitz-Chain-Rule

Auditor: codex. Source premises below were written before opening the Lean or challenge; only citation-locating lines of the notes had been consulted. No other auditor's comparison was read.

## Source premises reconstructed first

Checked `literature/books/foundations/EvansGariepy2015.pdf`, printed pp. 143–144 and 153, §4.2.2 Theorem 4.4(ii). Throughout Chapter 4, U is an arbitrary open subset of real Euclidean n-space. For every real exponent 1 ≤ p < ∞, every real f in W¹ᵖ(U), and every scalar F in C¹(ℝ) with bounded derivative and F(0)=0, F∘f belongs to W¹ᵖ(U), and for every coordinate i its weak derivative equals F′(f) times the weak derivative of f almost everywhere. If U has finite measure, the source explicitly removes F(0)=0. Weak derivatives use all compactly supported C¹ test functions and locally integrable functions; Definition 4.2 retains actual functions rather than identifying almost-everywhere equal functions. The printed theorem does not quantify over arbitrary Lipschitz F or arbitrary measurable derivative extensions. Any such extension, periodic setting, or infinite exponent requires separate justification. The composition and derivative depend on f and F; the source asserts no unrelated universal constant.

Verdict: PASS
The note and Lean state the same arbitrary-Lipschitz periodic chain rule, including p=1 and p=∞. The source's narrower C¹ theorem is identified accurately, the adopted torus setting is recorded, and the stronger rule has the independent justification below. There is no extra premise hidden in the graph or in the Lipschitz constant.

## Binder and bundle inventory

The table includes output binders and expands the Sobolev subtype and the smooth-test bundle used in its defining predicate. Native Mathlib Lᵖ, continuous-linear-map and submodule implementations add no independent mathematical hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, including d=0 | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| p : ℝ≥0∞ | ruled (docs/SPEC_CHANGES.md, 3 December 2026; plan.md section 14, Endpoints) |
| [Fact (1 ≤ p)], with field Fact.out : 1 ≤ p | source |
| u : Torus.W1p d p | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| G : ℝ → ℝ, arbitrary scalar map | ruled (plan.md section 14, real scalar Sobolev calculus; proof below) |
| K : ℝ≥0, arbitrary finite bound | typing |
| K.property : 0 ≤ (K : ℝ), the NNReal carrier condition | typing |
| hG : LipschitzWith K G | ruled (plan.md section 14; proof below of the disclosed Lipschitz extension) |
| s : ℝ in hG | typing |
| t : ℝ in hG | typing |
| ∃ v : Torus.W1p d p (output witness) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| i : Fin d in the derivative conclusion | source |
| x : UnitAddTorus (Fin d) in each almost-everywhere output formula | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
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
| ψ.toFun : EuclideanSpace ℝ (Fin d) → ℝ, for every graph test | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| ψ.smooth : ContDiff ℝ ∞ ψ.toFun, for every graph test | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| ψ.periodic : IsPeriodic ψ.toFun, for every graph test | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| k : Fin d → ℤ in ψ.periodic | typing |
| x : EuclideanSpace ℝ (Fin d) in ψ.periodic | typing |
| Cell.val : Fin d → ℝ used by torusSection | typing |
| Cell.property : ∀ i, Cell.val i ∈ Ioc 0 1 | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| i : Fin d in Cell.property | typing |

## Source against note; note against Lean

Checked `vault/AnalysisBase/Sobolev/Torus-Lipschitz-Chain-Rule.md`, `lean/AnalysisBase/Sobolev/TorusChainRule.lean:721`, and `Challenges/AnalysisBase/Sobolev/TorusChainRule.lean:36`. The challenge imports specification material and not its solution.

The Statement explicitly defines G′₀ to be the ordinary derivative where it exists and zero otherwise, exactly the meaning of `deriv G`. It does not assert ordinary differentiability everywhere. `K : NNReal` permits zero and any finite nonnegative real bound, without minimality; it excludes no globally Lipschitz real function. No G(0)=0, finite-p restriction, boundedness of u, or differentiability-on-the-range premise is present. The source's finite-measure remark is accurately cited. The note's Fidelity section discloses both the arbitrary-Lipschitz extension and the quotient-class convention.

Independent proof of the generalization: work locally on torus coordinate charts and use the absolutely-continuous-on-almost-every-coordinate-line characterization of W¹¹. A Lipschitz real G composed with an absolutely continuous scalar line function is absolutely continuous. The exceptional set N where G is not differentiable has Lebesgue measure zero. For an absolutely continuous scalar function h, h′=0 almost everywhere on h⁻¹(N), by the one-dimensional area formula (the integral of the absolute derivative over that preimage is zero). On its complement the ordinary chain rule applies. Fubini therefore gives Dᵢ(G(u))=G′₀(u)Dᵢu almost everywhere, including the exceptional preimage. The bounds abs(G(u))≤abs(G(0))+K abs(u) and abs(G′₀(u)Dᵢu)≤K abs(Dᵢu) give Lᵖ membership for all p≥1, including ∞; the constant term is integrable because the torus has finite mass. Local identities glue to the periodic distributional identity. In dimension zero take the constant composition on the one-point space. This proves the stronger disclosed claim independently of the Lean proof.

The Lean proof at `lean/AnalysisBase/Sobolev/TorusChainRule.lean:511` instead uses Steklov approximations and the proved null-preimage locality theorem. It explicitly uses that locality at the nondifferentiability set, rather than incorrectly claiming its preimage is null. This is the decisive junk-value check: a null subset of the scalar range can have a preimage of positive or full torus measure, but the derivative product there is zero for a mathematical reason.

Witness dependence: the existential v may depend on d,p,u,G and the proof of a finite Lipschitz bound. Its value and derivative classes are uniquely determined by u,G, so different valid bounds K produce the same Sobolev element. No existential constant is promised uniformly in u or G. This is the full closure-and-chain-rule conclusion, not merely a norm bound or a theorem assuming the desired derivative.

Non-vacuity: `Torus.const d p c` supplies every constant input, with output constant G(c). With d=1, u(x)=sin(2πx) and G(s)=abs(s), the theorem gives a nonsmooth composition and the genuine sign-based derivative almost everywhere. With u=0 and the same G, the entire input maps to a nondifferentiability point; the zero gradient makes the formula valid. These cases test both a nontrivial chain rule and the totalized-derivative edge case.

## Definitions, representatives and junk-value checks

The semantic closure was read in `lean/AnalysisBase/Spec/Sobolev/Torus.lean:28` and `lean/AnalysisBase/Spec/Domains/Torus.lean:24`, including the entire `SmoothPeriodic` structure at line 55. `W1p` is the subtype of the product of one native real Lᵖ class and d native derivative classes satisfying every smooth periodic integration-by-parts test. It does not assume a calculus theorem or an energy estimate. The graph's two summands have the correct sign: ∫gᵢψ+∫u∂ᵢψ=0.

Definition body: PASS. Carrier/type: PASS, this is the adopted real periodic Sobolev graph, not a space of already smooth functions. Characterization: PASS, all smooth periodic tests are present; localized tests in charts recover the distributional derivative, and conversely the distributional identities imply the periodic test identity by a partition of unity. Thus no boundary trace is silently imposed. `mem_weakGradientGraph_iff` in `lean/AnalysisBase/Sobolev/Torus.lean:68` identifies it with the integrable weak derivative predicate; `value_injective` at line 100 shows the derivative classes are determined by the value class. The source's Euclidean test convention has therefore been adapted, not replaced by an arbitrary relation. The finite maximum graph norm is equivalent to the usual finite-dimensional gradient norm and does not enter this theorem.

Representative independence: PASS. Native Lᵖ coercions choose representatives, but every output formula is almost everywhere. Changing any input representative on a null set changes the pointwise arithmetic only on that set. The torus section selects the half-open cell (0,1]ᵈ; integer periodicity makes both test values and their derivatives independent of the selected lift. `partialDeriv` is `fderiv` applied to a coordinate vector, but `SmoothPeriodic.smooth` guarantees differentiability everywhere. Differentiating the periodicity identity gives periodic derivatives, including at cell seams. No discontinuous section is itself differentiated.

Arbitrary-choice dependence: PASS. Choices of Lᵖ representatives or cell lifts do not affect a conclusion class. `value` and `gradient` are projections, not unrelated chosen functions. The measure is the product of normalized circle Haar measures, of total mass one, not the push-forward of infinite Euclidean volume. For d=0 it is the probability measure on one point; derivative quantifiers are empty but the value conclusion remains substantive.

The graph pairing is a genuine integral: Lᵖ embeds in L¹ on this probability space for every p≥1, and smooth tests and their derivatives are bounded. The Hölder conjugate in the implementation supplies the pairing, with q=∞ at p=1 and q=1 at p=∞; it is not an assumption that the full dual of L∞ is L¹. `testPairing_apply` at `lean/AnalysisBase/Sobolev/Torus.lean:50` confirms the integral interpretation. There is no division by a possibly zero quantity in the target.

## Mechanical checks and limits

`mfg.py coherence` emitted no warning about a parameter-free Prop or another semantic warning naming this statement. Its first run reported stale generated book and status editions; a later `coherence --upstream` run also reported a stale ledger. The latter reported 368 upstream declarations without notes, with no displayed example naming this target. These are repository-wide generated-record/backlog diagnostics, not hidden premises; none was repaired. Inspection of the relevant definitions found no assumed parameter-free proposition. The target and challenge signatures were compared as text and agree after whitespace normalization. This is a source/statement audit, not a new compilation or kernel replay.

Known traps: the tests are globally smooth periodic functions, not functions incorrectly called compactly supported in an open set because a restricted measure is used. The scalar range is ℝ, so there is no missing vector target hypothesis. No L¹ weak subsequence compactness is assumed: the limiting arguments use strong approximation and integrable domination. The L∞ endpoint is included. All paths here are repository-relative. The comparison is checked with `mfg.py audit-form`; no audit record or git write is made.

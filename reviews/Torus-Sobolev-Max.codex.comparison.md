# Fidelity comparison: Torus-Sobolev-Max

Auditor: codex. Source premises below were written before opening the Lean or challenge; only citation-locating lines of the notes had been consulted. No other auditor's comparison was read.

## Source premises reconstructed first

Checked `literature/books/foundations/EvansGariepy2015.pdf`, printed pp. 143–144 and 153, Theorem 4.4(iii)–(iv). U is any open Euclidean domain, 1 ≤ p < ∞, and f is any real W¹ᵖ(U) function. Its positive part, negative part and absolute value belong to W¹ᵖ(U); the positive-part gradient equals Df on {f>0} and zero on {f≤0}. Also Df=0 almost everywhere on {f=0}. The source uses weak derivatives tested against compactly supported C¹ functions and keeps actual representatives. Two-function max is a consequence through v+(u−v)⁺, not the literal statement of (iii). Its expected gradient is Du on {u>v} and Dv on {u≤v}; on equality sets Du=Dv almost everywhere by (iv). No boundedness assumption is needed, and the output depends on u,v. The periodic setting and p=∞ are not printed in the cited theorem.

Verdict: PASS
The note accurately labels the maximum formula as a corollary of the source's positive-part rule. Lean gives that complete periodic formula, including the first input's derivative at ties and both endpoint exponents, without a boundedness hypothesis.

## Binder and bundle inventory

The table includes output binders and expands the Sobolev subtype and the smooth-test bundle used in its defining predicate. Native Mathlib Lᵖ, continuous-linear-map and submodule implementations add no independent mathematical hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, including d=0 | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| p : ℝ≥0∞ | ruled (docs/SPEC_CHANGES.md, 3 December 2026; plan.md section 14, Endpoints) |
| [Fact (1 ≤ p)], with field Fact.out : 1 ≤ p | source |
| u : Torus.W1p d p | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| v : Torus.W1p d p | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
| ∃ w : Torus.W1p d p (output witness) | ruled (pending_decisions.md, D1–D2; plan.md section 14) |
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

Checked `vault/AnalysisBase/Sobolev/Torus-Sobolev-Max.md`, `lean/AnalysisBase/Sobolev/TorusProducts.lean:493`, and `Challenges/AnalysisBase/Sobolev/TorusProducts.lean:48`. The challenge imports specification material and not its solution.

The note does not misattribute a separately numbered maximum theorem to Theorem 4.4(iii): its Fidelity section states the positive-part source and the explicit corollary. The two formulations are linked by max(u,v)=u+(v−u)⁺. As an additional check, the same book explicitly uses a two-function maximum and this identity in the proof on printed p. 173. The finite-p Euclidean source, periodic adaptation, infinite endpoint and representative convention are all disclosed. The statement, generated signature, implementation and challenge select Du where v≤u and Dv otherwise; the tie branch is not silently reversed.

Independent proof: apply the positive-part rule to v−u and add u. Where v>u its derivative is Dv−Du, yielding Dv; elsewhere the positive-part derivative is zero, yielding Du. On {u=v}, D(v−u)=0 almost everywhere by level-set locality, so the tie choice is independent of which equal function is selected. On the probability torus apply this at p=1 to all inputs; abs(max(u,v))≤abs(u)+abs(v), and each selected derivative is bounded in absolute value by abs(Dᵢu)+abs(Dᵢv). Thus the value and derivatives belong to the original Lᵖ, including L∞. Local tests or periodic approximation supply the same torus weak identity. For d=0 the ordinary real maximum is the whole assertion.

Witness dependence: w depends on d,p,u,v only as a Sobolev class. The existence quantifier precedes the universal coordinate index, so a single w works for every derivative. No uniform constant or essential-bound witness is asserted. The formula is full closure under maximum, not a smooth approximation lemma. Non-vacuity: constant inputs of either ordering test both branches; u=v tests the full-measure tie set. With u(x)=sin(2πx), v=0 on the unit circle, the output is the positive part, a nonconstant nonsmooth Sobolev function. Changing input representatives on null sets cannot change the maximum or tie branch on a set of positive measure.

## Definitions, representatives and junk-value checks

The semantic closure was read in `lean/AnalysisBase/Spec/Sobolev/Torus.lean:28` and `lean/AnalysisBase/Spec/Domains/Torus.lean:24`, including the entire `SmoothPeriodic` structure at line 55. `W1p` is the subtype of the product of one native real Lᵖ class and d native derivative classes satisfying every smooth periodic integration-by-parts test. It does not assume a calculus theorem or an energy estimate. The graph's two summands have the correct sign: ∫gᵢψ+∫u∂ᵢψ=0.

Definition body: PASS. Carrier/type: PASS, this is the adopted real periodic Sobolev graph, not a space of already smooth functions. Characterization: PASS, all smooth periodic tests are present; localized tests in charts recover the distributional derivative, and conversely the distributional identities imply the periodic test identity by a partition of unity. Thus no boundary trace is silently imposed. `mem_weakGradientGraph_iff` in `lean/AnalysisBase/Sobolev/Torus.lean:68` identifies it with the integrable weak derivative predicate; `value_injective` at line 100 shows the derivative classes are determined by the value class. The source's Euclidean test convention has therefore been adapted, not replaced by an arbitrary relation. The finite maximum graph norm is equivalent to the usual finite-dimensional gradient norm and does not enter this theorem.

Representative independence: PASS. Native Lᵖ coercions choose representatives, but every output formula is almost everywhere. Changing any input representative on a null set changes the pointwise arithmetic only on that set. The torus section selects the half-open cell (0,1]ᵈ; integer periodicity makes both test values and their derivatives independent of the selected lift. `partialDeriv` is `fderiv` applied to a coordinate vector, but `SmoothPeriodic.smooth` guarantees differentiability everywhere. Differentiating the periodicity identity gives periodic derivatives, including at cell seams. No discontinuous section is itself differentiated.

Arbitrary-choice dependence: PASS. Choices of Lᵖ representatives or cell lifts do not affect a conclusion class. `value` and `gradient` are projections, not unrelated chosen functions. The measure is the product of normalized circle Haar measures, of total mass one, not the push-forward of infinite Euclidean volume. For d=0 it is the probability measure on one point; derivative quantifiers are empty but the value conclusion remains substantive.

The graph pairing is a genuine integral: Lᵖ embeds in L¹ on this probability space for every p≥1, and smooth tests and their derivatives are bounded. The Hölder conjugate in the implementation supplies the pairing, with q=∞ at p=1 and q=1 at p=∞; it is not an assumption that the full dual of L∞ is L¹. `testPairing_apply` at `lean/AnalysisBase/Sobolev/Torus.lean:50` confirms the integral interpretation. There is no division by a possibly zero quantity in the target.

## Mechanical checks and limits

`mfg.py coherence` emitted no warning about a parameter-free Prop or another semantic warning naming this statement. Its first run reported stale generated book and status editions; a later `coherence --upstream` run also reported a stale ledger. The latter reported 368 upstream declarations without notes, with no displayed example naming this target. These are repository-wide generated-record/backlog diagnostics, not hidden premises; none was repaired. Inspection of the relevant definitions found no assumed parameter-free proposition. The target and challenge signatures were compared as text and agree after whitespace normalization. This is a source/statement audit, not a new compilation or kernel replay.

Known traps: the tests are globally smooth periodic functions, not functions incorrectly called compactly supported in an open set because a restricted measure is used. The scalar range is ℝ, so there is no missing vector target hypothesis. No L¹ weak subsequence compactness is assumed: the limiting arguments use strong approximation and integrable domination. The L∞ endpoint is included. All paths here are repository-relative. The comparison is checked with `mfg.py audit-form`; no audit record or git write is made.

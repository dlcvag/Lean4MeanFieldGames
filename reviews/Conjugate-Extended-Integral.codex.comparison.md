# Fidelity comparison (codex), 2026-11-23

## Source premises reconstructed before the note and Lean

The source was inspected visually in `literature/books/foundations/EkelandTemam1999.pdf`; PDF pages 286–288 are printed pp. 271–273, and PDF pages 92–93 are printed pp. 77–78. Only citation metadata was used before this reconstruction; this section was written before opening the note's statement, production declaration or challenge. No other comparison was consulted.

Ekeland–Temam IX §2.1, Proposition IX.2.1, has Ω a bounded open subset of ℝⁿ, f a nonnegative normal integrand on Ω×ℝᵐ, and 1≤α≤∞. The spaces L^α(Ω)^m and L^{α′}(Ω)^m are paired by integration, 1/α+1/α′=1; at α=∞ this is the designated L¹ pairing, not an identification of the full Banach dual. F(u)=∫f(x,u(x))dx is allowed to be +∞. Assume there exists u₀∈L∞ with F(u₀)<∞. For every u*∈L^{α′}, F*(u*)=∫f*(x,u*(x))dx, where f*(x,η)=sup_ξ[η·ξ−f(x,ξ)]. Remark IX.2.1 allows finitely many component exponents and, for finite exponents, an integrable lower bound minus controlled powers. The proof uses measurable bounded selectors and monotone convergence of truncated pointwise suprema; it does not assume this interchange as a hypothesis. The identity itself quantifies over all dual functions and contains no free optimizer witness or constant.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe levels for X and E | typing | No mathematical restriction. |
| X : Type* | ruled | plan.md section 14: general measure spaces; proof sketch below. |
| E : Type* | ruled | plan.md section 14: reusable functional analysis on normed spaces; proof sketch below. |
| MeasurableSpace X | typing | Specifies the measurable subsets underlying μ. |
| μ : Measure X | ruled | plan.md section 14: general measures, including restricted Lebesgue measure and periodic cells. |
| SigmaFinite μ | ruled | plan.md section 14: extends the source finite Lebesgue measure; exhaustion proof below. |
| NormedAddCommGroup E | ruled | plan.md section 14: abstract normed target, justified below. |
| InnerProductSpace ℝ E | ruled | plan.md section 14: supplies the same continuous real bilinear pairing as the source dot product; proof below. |
| SeparableSpace E | ruled | plan.md section 14: finite-dimensional separability becomes an explicit assumption for countable selection in the broader target. |
| p : ENNReal | source | Common primal exponent α, including both endpoints, in IX.2.1. |
| q : ENNReal | source | Common paired exponent α′. |
| Fact (1≤p) | source | Source exponent range. |
| Fact (1≤q) | source | Paired exponent range; redundant given conjugacy but imposes no new restriction. |
| HolderConjugate p q | source | Source relation 1/p+1/q=1 including (1,∞) and (∞,1). |
| g : X → E → ℝ | ruled | plan.md section 7, Restricted statements and project lemmas (owner decision, 22 November 2026): the Statement names real Carathéodory integrands and Fidelity explicitly says this restricts normal integrands. |
| hmeas | source | Measurability of x↦g(x,ξ), in the a.e. convention appropriate to Lp. |
| hmeas.ξ : E | source | Every fixed fiber parameter. |
| hmeas bound x : X | typing | Integration-variable binder in the measurable-section expression. |
| hcont | ruled | plan.md section 7, Restricted statements and project lemmas (owner decision, 22 November 2026): the Statement names real Carathéodory integrands and Fidelity explicitly says this restricts normal integrands. |
| hcont a.e. x : X | source | The exceptional set is μ-null, uniformly for the whole continuous fiber. |
| v : Lp E q μ | source | Every paired dual function, not every element of the full Lp Banach dual at p=∞. |
| functional bound u : Lp E p μ | source | Conjugacy takes the supremum over every primal Lp element. |
| integral bound x : X | source | Integration over the given measure space. |
| pointwise conjugate bound ξ : E | source | Supremum over every value in the target fiber. |
| conjugate generic f in Spec | typing | The definition argument is instantiated by the displayed integral functional; no extra hypothesis. |
| conjugate generic functional ℓ in Spec | typing | Instantiated by the displayed continuous integral pairing; no extra hypothesis. |
| hneg | ruled | plan.md section 14: generalized integrable lower-side condition; independent proof below. |
| hneg.u : Lp E p μ | source | Every primal input; ensures the extended integral is defined throughout its stated domain. |
| hu₀ | ruled | plan.md section 14: integrable-cost Lp point replaces bounded source point; proof below. |
| hu₀.u₀ : Lp E p μ | source | Existential finite-cost witness, after problem data and before arbitrary v. |

## Source against note; note against Lean

Verdict: PASS

The Statement explicitly names real-valued Carathéodory integrands, and Fidelity says the source allows extended-valued normal integrands and that this note proves the narrower integrand case. This satisfies the restricted-case rule in plan.md section 7 (22 November). It also explicitly records the generalizations of measure, target, basepoint and negative-part hypothesis. The note therefore does not count as the whole normal-integrand theorem. The common-exponent primary Proposition IX.2.1 is the compared target; Remark IX.2.1's additional mixed-exponent product extension is not formalized here.

All note hypotheses and quantifiers occur in Lean: hneg ranges over every u, hu₀ is existential, and v is arbitrary. Both sides are extended integrals, not zero-returning Bochner integrals of possibly nonintegrable functions. hneg is an integrability condition on the negative part, not an assumed conjugacy or existence of maximizers. With real-valued g it is sufficient to distinguish a finite value from +∞ for every primal input. The consequence is the full conjugate identity in the announced case, not only Fenchel's easier one-sided inequality.

Nonvacuity: on a finite measure space, g(x,ξ)=0 has u₀=0, hneg automatically, and yields conjugate zero at v=0 and +∞ at any nonzero pairing. On (0,1), E=ℝ, p=2, g(x,ξ)=ξ⁴ also satisfies hneg and hu₀ but is genuinely +∞ for some L² functions (for example u(x)=x^(−1/3)); the theorem does not silently reduce to an everywhere finite integral.

## Independent proof of the allowed generalizations

This is an actual interchange theorem, not an assumed interchange axiom. Fix v and an integrable basepoint u₀. Hölder gives integrability of ⟨v,u₀⟩, including p=1 and p=∞. Put m₀=⟨v,u₀⟩−g(·,u₀), an integrable function. The pointwise conjugate φ is at least m₀, so its negative part is integrable. Choose a countable dense sequence c_j in E. Outside a null set, continuity gives φ(x)=sup_j[⟨v(x),c_j⟩−g(x,c_j)]. Countable suprema give measurable versions; exceptional sets may be removed because only countably many sections are used.

Use increasing finite-measure sets exhausting X. At stage n, admit candidate c_j with j≤n only where its cost and the relevant representatives are bounded by n, within the nth exhaustion set. These admissibility sets increase with n for each fixed candidate. Choose a measurable maximizer among u₀ and the finitely many admissible candidates at each point, and retain u₀ where no candidate is admissible. The modifications belong to Lp, also at p=∞, and their costs are integrable because the modified sets have finite measure and the finitely many costs there are bounded. Their scores dominate m₀ and increase pointwise to φ as the exhaustion and bounds grow. Monotone convergence after subtracting m₀ yields the lower inequality for the supremum of integrals. The upper inequality is pointwise Fenchel inequality, integrated; candidates with G(u)=+∞ have score −∞ and cause no problem. This proves the identity in the stated general measure and separable target setting without completeness of E or a measurable selection theorem. It also justifies replacing bounded u₀ by any integrable-cost u₀∈Lp and the original nonnegativity/growth condition by finite negative part along each Lp function.

Plan.md section 14 permits these measure-theoretic and functional-analytic generalizations; the use is computing integral variational duals on the project's restricted measures, cells and vector targets. The hypotheses remain standard mathematical conditions. Convexity of g is not required: the source normal-integrand theorem does not require it either, and conjugation takes a supremum regardless.

## Definitions, representatives, and traps

Inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`: `conjugate f ℓ = ⨆ u, (ℓ u : EReal) − f u`. **Body PASS:** exact Fenchel supremum, with finite real pairings. **Carrier PASS:** extended-real values and continuous real dual functionals, not a real supremum with an unbounded-set fallback. **Representatives PASS:** Lp is an a.e. quotient, and changing u or v on a null set changes compositions and pointwise conjugates only on that set; all displayed integrals are a.e.-invariant. **Characterization PASS:** this is the complete defining supremum, not a necessary condition or an arbitrary lower bound. **Choice PASS:** noncomputability of supremum or representatives does not select a value for the functional; equal representatives give the same value. There are no project-defined hypothesis bundles or zero-argument propositions in the closure.

Mathlib's `ContinuousLinearMap.lpPairing` in `MeasureTheory/Function/Holder.lean` is the integral of the continuous bilinear inner product, with Hölder ensuring integrability. It does not identify the full dual of L∞ with L¹. `EReal.toENNReal` gives positive part; applying it to −φ gives negative part, without collapsing positive infinity to a real zero. φ is never −∞ because ξ=0 already gives the finite lower bound −g(x,0). The stronger integrable lower bound m₀ controls its negative-part integral. Thus the final subtraction is finite-or-+∞ minus a finite number. No derivative, support or weak L¹ compactness assertion enters. The vector target has exactly the separability and inner-product assumptions used above, and no unmentioned finite-dimensional or Radon–Nikodym assertion.

There is no numerical constant or optimizer in the conclusion. The identity holds for each universally quantified v after all problem data are fixed. Auxiliary maximizing sequences may depend on g, μ, p, q, v, u₀, and a dense sequence; that dependence does not appear in the value. Both endpoint exponent pairs are included.

## Verification scope and mechanical warnings

The production signature in `lean/AnalysisBase/Convex/IntegralConjugate.lean` agrees with the independent challenge `Challenges/AnalysisBase/Convex/IntegralConjugate.lean`. The `Ekeland` bibliography entry identifies the inspected 1999 SIAM volume. A later supplementary source check of VIII.1.1, printed p. 232, confirms that normal means fiberwise l.s.c. a.e. plus an a.e.-equal jointly Borel version; the real Carathéodory restriction is genuinely narrower. No other comparison was consulted. `docs/SPEC_CHANGES.md` supplies no additional restriction ruling for these targets. The read-only `mfg.py coherence` run has no declaration-specific warning and no zero-argument-Prop warning for this target. Its exit 1 is from the stale built book, with unrelated task-status and upstream-note warnings. No new kernel build or audit-record command was run.

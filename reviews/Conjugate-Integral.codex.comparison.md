# Fidelity comparison (codex), 2026-11-23

## Source premises reconstructed before the note and Lean

The source was inspected visually in `literature/books/foundations/EkelandTemam1999.pdf`; PDF pages 286–288 are printed pp. 271–273, and PDF pages 92–93 are printed pp. 77–78. Only citation metadata was used before this reconstruction; this section was written before opening the note's statement, production declaration or challenge. No other comparison was consulted.

Ekeland–Temam IV §1.2, printed pp. 77–78, assumes a Carathéodory integrand g:Ω×ℝˡ→ℝ: each x-section measurable and almost every ξ-section continuous. The associated superposition map takes the relevant product of finite-exponent L^{αᵢ} spaces into L¹, so G(u)=∫g(x,u(x))dx is real-valued and continuous. Proposition IV.1.2 says for every v in the paired product L^{αᵢ′}, G*(v)=∫g*(x,v(x))dx, where g*(x,y)=sup_η[y·η−g(x,η)]. This real-valued starting functional does not imply its conjugate is finite everywhere. The result is explicitly referred to IX.2.1; that theorem covers 1≤α≤∞, nonnegative normal integrands on bounded open Ω, and a bounded finite-energy point. In either formulation the conjugate identity comes from supremum/integral interchange, not an interchange hypothesis. Pairings at ∞ use L¹ and make no claim (L∞)*=L¹. Constants or pointwise maximizers are not part of the final assertion.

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
| g : X → E → ℝ | source | Real-valued Carathéodory integrand in IV.1.2. |
| hmeas | source | Measurability of x↦g(x,ξ), in the a.e. convention appropriate to Lp. |
| hmeas.ξ : E | source | Every fixed fiber parameter. |
| hmeas bound x : X | typing | Integration-variable binder in the measurable-section expression. |
| hcont | source | Continuity of g(x,·) for almost every x, IV.1.2. |
| hcont a.e. x : X | source | The exceptional set is μ-null, uniformly for the whole continuous fiber. |
| v : Lp E q μ | source | Every paired dual function, not every element of the full Lp Banach dual at p=∞. |
| functional bound u : Lp E p μ | source | Conjugacy takes the supremum over every primal Lp element. |
| integral bound x : X | source | Integration over the given measure space. |
| pointwise conjugate bound ξ : E | source | Supremum over every value in the target fiber. |
| conjugate generic f in Spec | typing | The definition argument is instantiated by the displayed integral functional; no extra hypothesis. |
| conjugate generic functional ℓ in Spec | typing | Instantiated by the displayed continuous integral pairing; no extra hypothesis. |
| hint | source | The superposition map sends every primal Lp function to L¹, exactly the IV.1.2 finite-integral hypothesis. |
| hint.u : Lp E p μ | source | Universal primal input, not merely a distinguished integrable point. |

## Source against note; note against Lean

Verdict: PASS

The finite-integral Carathéodory case of IV.1.2 is expressed faithfully, with the common-exponent formulation also anchored in IX.2.1. The note names its common exponent p; the printed mixed-component product extension in IV.1.2 and Remark IX.2.1 is not supplied by this target. Fidelity describes the general measure, separable inner-product target and endpoint extensions. Those extensions are justified by the proof below. The source already requires each composition to be integrable, so `hint` is not an excess hypothesis introduced to rescue a junk integral.

Every Statement assumption and the arbitrary v binder occur in Lean. The primal G is real-valued because hint applies to every u. The dual need not be real-valued; the positive-minus-negative lower-integral expression correctly retains +∞. The full equality is concluded, rather than postulated or replaced by Fenchel's one-sided bound. For this corollary use u₀=0: hint supplies its integrable cost and all negative-part bounds. The note's wording 'generalizes ... 1<α<∞' is an account of the interior finite-exponent case; IX.2.1 itself already prints the endpoints, which Lean retains.

Nonvacuity: on (0,1), E=ℝ, p=q=2, take g(x,ξ)=ξ²; hint holds for all L² inputs and the conjugate is ∫v²/4. Taking g=0 satisfies hint even at both endpoint pairs and gives +∞ whenever the pairing is nonzero. That case shows why the right side cannot be replaced by a Bochner integral returning zero on nonintegrable extended values.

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

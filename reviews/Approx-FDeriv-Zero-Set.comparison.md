# Fidelity comparison: Approx-FDeriv-Zero-Set

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises recorded before opening the note body, Lean, or challenge

EvansGariepy2015, §6.1.3, Definition 6.1 and Theorem 6.3, pp. 262–263: f:ℝⁿ→ℝᵐ, approximate derivative defined by a density approximate limit of the normalized first-order error, unique where it exists, and zero almost everywhere on {f=0}. For a Lebesgue-measurable f the zero set is Lebesgue measurable. At every density-one point x of the zero set, L=0 gives approximate differentiability. Hence no pre-existing differentiability assumption is needed; the exceptional set may depend on f. An a.e.-zero function is the special case whose zero set is conull.

The cited local editions were checked against bibliography/mfgv10_nn.bib. No other panel comparison or seeded fixture was read.

## Binder and hypothesis accounting

Classification applies to mathematical content, not merely its encoding. Bound variables in conclusions and expanded project predicates are included below.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | source | Euclidean domain dimension; includes the harmless zero-dimensional case. |
| m : ℕ | source | Euclidean target dimension. |
| f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) | source | Pointwise Euclidean map, with no differentiability assumed. |
| hf : AEMeasurable f volume | ruled | Explicitly disclosed measurable restriction under plan.md §7, owner decision of 22 November 2026. The misprint record is evidence, not itself an authorization. |
| x, almost everywhere under volume restricted to {f=0} | source | Locality on the zero set, with one null exceptional set. |
| Zero continuous linear map L | source | The asserted approximate derivative itself, not a derivative default. |
| ε : ℝ inside HasApproxFDerivAt | source | Every error threshold. |
| 0 < ε | source | Positive error thresholds only. |
| r : ℝ tending to 0 from above | source | Positive small radii in the density definition. |
| y inside the bad-set definition | source | Every nearby point satisfying the normalized-error inequality. |
| Euclidean Borel and volume instances | typing | Standard Lebesgue structure; null measurability permits its completion. |
| x, almost everywhere under unrestricted volume in the second theorem | source | Equivalent ambient a.e. statement. |
| f x = 0 in the second theorem | source | Condition in the a.e. implication, not the global assumption f=0 a.e. |

## Source reading, restriction, and exact comparison

The initial source reconstruction distinguishes the unconditional printed sentence from the density-theorem justification. Theorem 6.3's second sentence itself has no measurability hypothesis; the printed proof demonstrates uniqueness only. I separately checked Theorem 1.35 (printed p. 55), which expressly assumes a Lebesgue-measurable set. Thus measurability cannot honestly be called a standing assumption of §6.1.3. The binder is classified as a **ruled restriction**, not as source or standing. The title/Statement name the measurable setting and Fidelity expressly says what was added and why, satisfying plan.md §7's restricted-case policy. `paper_registry/misprints/EvansGariepy2015.md`, row 1, and finding `EG-6-3-MEASURABILITY` disclose the source ambiguity. I did not read the other auditor's comparison.

The counterexample to an unconditional **existence** reading is independent: choose a Vitali transversal V⊂[0,1] and let f=0 on V and 1 elsewhere. V has positive outer measure and contains no positive-measure measurable subset. Consequently Vᶜ has full outer measure in each bounded interval. At x∈V, for any fixed ε>0 and sufficiently small r, every y∈B(x,r)\V has ε|y−x|<1=|f(y)−f(x)|. The bad-set density is 1, so zero is not an approximate derivative at any such x. This justifies the restriction; it is not a counterexample to the current statement.

The definition is now in `lean/AnalysisBase/Spec/Lp/Approximate.lean`, moved by the 23 November entry of `docs/SPEC_CHANGES.md`. Fidelity's claim that it is outside Spec/Interface is stale metadata, not a mathematical obstruction. As requested, no challenge is claimed or manufactured. The actual production signature matches the note's detailed Statement. In the two-theorem note, `_of_eq_zero` is an a.e. implication `f x=0 → …`, not a hypothesis that f is globally zero; the numbered English clauses get that distinction right.

## Independent proof and definition checks

Choose a measurable Z₀⊆Z={f=0} agreeing with Z modulo null sets. At almost every x∈Z₀, density of Z₀ᶜ tends to zero by Theorem 1.35. For every ε>0, the derivative bad set at such x is contained in Z₀ᶜ, since f(y)=f(x)=0 on Z₀. Squeezing its relative measure proves HasApproxFDerivAt f 0 x simultaneously for all ε. For the measurable-map form, the inverse image of the closed singleton {0} is null measurable, and the restricted-measure and a.e.-implication formulations are equivalent. No control on f outside Z is used.

Definition-body verdict: PASS. `HasApproxFDerivAt` is exactly convergence to zero of the bad-set density for every positive ε. Strict versus non-strict error thresholds give the same notion by replacing ε with ε/2. Carrier verdict: PASS, finite-dimensional Euclidean spaces with Lebesgue measure and continuous real-linear maps; every linear map between these spaces is continuous. Representative-independence verdict: PASS in the appropriate a.e. sense: changing f on a null set preserves the conclusions a.e.; the pointwise predicate necessarily uses f(x), as the source does, and is not claimed invariant at an exceptional modified basepoint. Characterization verdict: PASS, the error inequality is equivalent to the normalized-error approximate limit. Arbitrary-choice verdict: PASS, no `Classical.choose` or total approximate-derivative selector appears in the predicate.

For every r>0 the Euclidean ball has finite, strictly positive volume, so the ENNReal ratio is not 0/0 or ∞/∞. At y=x the strict inequality is false, avoiding division by |y−x|. In dimension zero the space is a singleton of volume 1 and its only linear derivative is zero, so that endpoint is also correct. Closed versus open balls has no effect in positive dimension because spheres have measure zero. Nonmeasurable bad sets are bounded above by the measurable complement using outer measure, which is legitimate even when f is arbitrary off Z.

## Witness dependence, vacuity, and strength

The derivative witness is exactly zero; the exceptional null set depends on f (or Z), but not on ε. The zero function gives a nonvacuous full-measure example; a nonzero constant gives the legitimately empty zero-set case. There is no integrability or derivative-totalization trick. This asserts actual approximate differentiability a.e. on Z, and is not merely uniqueness conditional on an already existing derivative. No compact-support, scalar-dual, or weak-L¹ compactness trap applies. The Euclidean geometry is explicit as required by plan.md section 14.

## Mechanical check and scope

`python3 tools/mfg.py coherence` printed no warning for this note or its declarations and no nullary-Prop warning. It exited 1 for the stale generated book and ledger; its three task warnings concern GPSM15/GPSM16, not this result. This is a source/signature/definition audit, not a new build or kernel replay. No audit record, source, note, challenge, or expected-verdict fixture was changed or read as instructions.

Verdict: PASS
the current measurable restriction is explicit, the density proof establishes existence, and the note and Lean agree. This pass does not certify the unconditional existence reading of the printed source.

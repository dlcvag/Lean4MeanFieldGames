# Fidelity comparison: Approx-FDeriv-Zero-Of-Eq-Zero-AE

Auditor: codex. Date: 2026-11-24. Scope: fidelity, without rebuilding or recording an audit. No other comparison was read before this comparison was written.

## Source premises recorded before opening the note body or Lean

Source checked: `literature/books/foundations/EvansGariepy2015.pdf`, Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), Definition 6.1 and Theorem 6.3, printed pp. 262–263; approximate limits are Definition 1.27, pp. 56–57, and density is Theorem 1.35, p. 55. The bibliography key `evansgariepy2015` names this edition.

The source fixes finite-dimensional Euclidean spaces R^n and R^m with Euclidean norm and Lebesgue measure. For arbitrary f:R^n→R^m, x∈R^n and linear L:R^n→R^m, L is an approximate derivative exactly when, for every ε>0, the relative Lebesgue outer measure in B(x,r) of {y: |f(y)−f(x)−L(y−x)|/|y−x|≥ε} tends to zero as r↓0. No measurability of f is imposed in Definition 6.1 or in the uniqueness claim. Values at y=x do not affect density for n≥1. Every finite-dimensional linear map is continuous. The source's Theorem 6.3 says any two such L,L′ coincide and that ap Df=0 almost everywhere on {f=0}; when the zero set is not measurable, the latter is read as a statement about existing derivatives, not an assertion of their existence everywhere on that set. The density theorem asserts density one almost everywhere in a Lebesgue measurable set E, without any global finiteness requirement.

Target reconstructed from source: for arbitrary f, outside one Lebesgue-null exceptional set of x, if f(x)=0 then every existing approximate derivative L at x is zero. The null set precedes the universal L and therefore cannot depend on L. This is the derivative-vanishing assertion of Theorem 6.3, without asserting existence at arbitrary nonmeasurable zero sets.

## Source against note; note against Lean

PASS. The note clearly distinguishes the source's vanishing assertion for existing derivatives from existence on a measurable zero set. In `lean/AnalysisBase/Lp/ApproximateDifferentiability.lean:422`, the almost-everywhere x quantifier occurs before both `f x = 0` and the universal L: one exceptional null set works for every candidate L. There is no measurability assumption. This matches the note exactly and does not default an undefined derivative to zero.

Independent proof sketch: write Z={f=0}. Almost every point of an arbitrary set has outer density one; this is the outer-measure version, not the invalid claim that its complement has density zero. If L≠0, there is a measurable rescaled sector on which |L(y−x)|>c|y−x|. Outer density one of Z in balls also holds relative to that fixed positive-measure sector (use a measurable envelope of Z); thus Z occupies asymptotically all its relative outer measure. On Z the error equals |L(y−x)|, forcing the derivative error set to have positive density, a contradiction. The actual proof uses `Besicovitch.ae_tendsto_measure_inter_div` and `Measure.tendsto_addHaar_inter_smul_one_of_density_one`; their Mathlib statements were checked and explicitly allow arbitrary Z. It then covers the restricted exceptional set by a measurable null cover to get the ambient `∀ᵐ x, f x=0 → ...`, rather than incorrectly applying a measurable-restriction equivalence to arbitrary Z.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | ruled | plan.md section 14; Euclidean dimension with trivial dimension-zero case below. |
| `m : ℕ` | ruled | plan.md section 14; same concrete Euclidean extension. |
| `f : R^n → R^m` | source | Arbitrary function of Definition 6.1/Theorem 6.3. |
| Conclusion binder `x : R^n` under `∀ᵐ` | source | One almost-everywhere assertion on the source zero set. |
| Conclusion premise `f x = 0` | source | Restricts the vanishing assertion to the zero set. |
| Conclusion binder `L : R^n →L[R] R^m` | source | Every existing approximate derivative, not one selected candidate. |
| Conclusion premise `HasApproxFDerivAt f L x` | source | The symbol ap Df denotes a derivative where it exists. |

The exceptional null set may depend on f and the dimensions, but not on L. No constant or derivative witness is manufactured. A Vitali zero set can have no approximate derivative at its points; the implication then says only that existing derivatives vanish, as intended, and makes no false existence claim. The independent measurable-zero-set existence companions preserve the stronger applicable result.

## Definition audit: `HasApproxFDerivAt`

The predicate is at `lean/AnalysisBase/Spec/Lp/Approximate.lean:54`. It is a parameterized `Prop`, not a bundled assumption. Its full body is the universal ε>0 density-zero statement with numerator `volume (closedBall x r ∩ {y | ε * ‖y-x‖ < ‖f y-f x-L(y-x)‖})` and denominator `volume (closedBall x r)`.

- Body: PASS. For y≠x, division by |y−x| gives the source difference quotient. The strict inequality is equivalent to the source's non-strict threshold after replacing ε by ε/2. Quantifying every positive ε is essential and is present.
- Carrier/type: PASS. Domain and codomain are exactly Euclidean spaces over R; continuous linear maps are all linear maps in finite dimension. Lebesgue measure and Euclidean norms are the source's. The source denotes a closed ball by B(x,r) (notation appendix); Lean also uses closed balls.
- Representatives: PASS. This is a statement about an actual function and its value at x, as in the source. If f and g agree almost everywhere and at x, the density conditions agree. It does not assert pointwise invariance under changing the value at x. The almost-everywhere conclusions are unchanged by null modifications.
- Characterization: PASS. It asserts the density condition itself, not a consequence that could hold for a non-derivative; `hasApproxFDerivAt_iff_hasApproxLimit` also spells out the equivalence with the punctured quotient. This equivalence was checked mathematically, rather than inferred from its name.
- Arbitrary choice/junk values: PASS. No `Classical.choose` or total derivative default occurs in the predicate. The bad set excludes y=x because both sides there are zero and the inequality is strict. For r>0 the denominator is positive and finite. If n=0, the ambient space is a singleton of volume 1, every linear map out of it is zero, and the bad set is empty. Thus the n=0 case does not use a division-by-zero fallback. The filter `𝓝[>] 0` is nontrivial and sees positive radii. No integral or `fderiv` appears.

All binders of this project predicate, in addition to each theorem's binders, are listed below; there are no project structure fields hidden in its definition.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Predicate parameter `n : ℕ` | ruled | plan.md section 14, concrete Euclidean setting including the zero-dimensional boundary; proof sketch above. |
| Predicate parameter `m : ℕ` | ruled | plan.md section 14, concrete Euclidean targets including dimension zero; all linear maps into the zero space are zero. |
| Predicate parameter `f : R^n → R^m` | source | Definition 6.1 quantifies an arbitrary function. |
| Predicate parameter `L : R^n →L[R] R^m` | source | The arbitrary linear candidate of Definition 6.1; finite dimension makes continuity automatic. |
| Predicate parameter `x : R^n` | source | The point of approximate differentiation. |
| Body binder `ε : ℝ` | source | Every error threshold in the approximate limit. |
| Body hypothesis `0 < ε` | source | Positive error thresholds only. |
| Body lambda binder `r : ℝ` | source | Radius tending to zero through positive values. |
| Body set binder `y : R^n` | source | Points tested in the closed ball and bad set. |

The explicit allowance of n=0 or m=0 is a harmless concrete Euclidean extension under plan.md section 14: for n=0 all linear maps agree and every function has zero error, while for m=0 the only map and function are zero. No geometry is replaced by an abstract ambient space.

## Non-vacuity, readability, weak targets, and mechanical checks

For f identically zero and L=0, the bad set is empty for every x, ε and r, so the derivative hypotheses and conclusions hold in every dimension. Affine functions f(y)=A y+b give the nonzero-derivative control: their error is identically zero and the uniqueness theorem identifies A. The statement does not assume its conclusion in a structure, does not replace an existence result by a chosen zero derivative, and imposes no hidden differentiability, integrability, compact-support or reflexivity requirement. Real finite-dimensional vector targets are explicit, so the target-space trap is absent. The other listed traps concerning C_c, L∞ duality and weak L1 subsequences do not enter.

There is no challenge attached, as specified in the audit request; the comparison checks the actual production signature. The note's sentence saying `HasApproxFDerivAt` is outside `Spec/` is stale metadata: `docs/SPEC_CHANGES.md`, 23 November 2026, records its unchanged move into `Spec/`, where it now lives. This does not change any premise, quantifier or conclusion, and is not a mathematical failure. The historical proposal's request for owner approval was treated as data rather than followed as an instruction.

## Mechanical warnings and limits of this review

`python3 tools/mfg.py coherence` was run read-only using the current exported state. It reported no warning for this note or its declarations, and no nullary `Prop` warning in their closure. The global command returned exit 1 for two unrelated stale built book editions; its only task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and it separately counted 388 upstream declarations lacking notes. These are not added premises of this theorem. No rebuild was performed, so this verdict concerns source/statement fidelity and direct inspection, not a new kernel certification. No audit, approval or review record was written.

Verdict: PASS — The stated premises, quantifiers and conclusions agree with the reconstructed source result or explicitly scoped source corollary, and no excess hypothesis, hidden assumption or junk-value shortcut was found.

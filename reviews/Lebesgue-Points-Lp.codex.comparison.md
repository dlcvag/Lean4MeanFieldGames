# Fidelity comparison: Lebesgue-Points-Lp

Auditor: codex. Date: 2026-11-23. Independent statement audit.

## Source premises recorded before opening the formal targets

Source: bibliography key `evansgariepy2015`, Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), section 1.7.1, Theorem 1.33, printed p. 54 (PDF p. 70), together with Definitions 1.9 and 1.13-1.14 and the Lp notation on pp. 25-26. For every Radon measure mu on R^n, every finite real exponent 1<=p<infinity, and every scalar mu-measurable f with |f|^p integrable on each compact set, for mu-almost every x the normalized integral of |f(y)-f(x)|^p over the closed ball B(x,r) tends to zero as r decreases to zero through positive values. The source allows extended-real functions, but local summability makes f finite almost everywhere, and does not quotient functions by null equality. Radon means Borel-regular outer measure finite on compact sets; the average is defined when its denominator is positive and finite. The exceptional set may depend on mu, f and p. There is no global Lp or finite-total-mass assumption, no restriction to Lebesgue measure, no subsequence, and no uniformity in x. The source's Definition 1.24 names these Lebesgue points, without changing the quantified theorem.

## Source against note and note against Lean

The source citation is accurate: Theorem 1.33 on printed p. 54 gives the centered closed-ball p-power oscillation limit; I visually checked the complete page and its preceding definition of average. The note uses the same general Radon-measure setting, encoded by a locally finite Borel measure on Euclidean space. In R^n these are the same measure data, with the associated outer measure/completion handling source-measurable functions. The source's extended-real convention causes no loss: local Lp membership on a countable compact exhaustion makes f finite almost everywhere, so replacing the exceptional infinities by real zeros reduces it to the real-valued statement. The note expressly limits f to real values and explains the convention change.

The production declaration `lean/AnalysisBase/Lp/LebesgueBesicovitch.lean:80` and the independent challenge coincide. The note's compactwise Lp hypothesis is exactly `forall K, IsCompact K -> MemLp f (ENNReal.ofReal p) (mu.restrict K)`. `p : R` is finite and `1 <= p` includes p=1. Since p>0, `ENNReal.ofReal p` is neither zero nor infinity and `toReal (ofReal p)=p`; there is no exponent fallback. `norm` on R is absolute value, `^ p` is the nonnegative-base real power, and the filter is positive radii tending to zero. The center x is a.e. quantified before the limit. The Statement explicitly discloses the zero/infinite denominator convention. No pointwise continuity, Lebesgue absolute continuity of mu, or global Lp norm is silently added.

## Binder and hypothesis table

There is no project-defined structure or bundle in this target. Upstream local-finiteness and Lp content is exposed below.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : Nat | source | Euclidean dimension; for n=0 the finite-mass singleton calculation proves the degenerate case. |
| mu : Measure (EuclideanSpace R (Fin n)) | source | The source's Radon measure in Borel-measure representation. |
| IsLocallyFiniteMeasure mu | standing | Definition 1.9(iii); local finite mass is equivalent to finiteness on compact subsets here. |
| z in IsLocallyFiniteMeasure.finiteAtNhds | standing | Finite measure near every point. |
| finiteAtNhds : forall z, mu.FiniteAtFilter (nhds z) | standing | The upstream class's actual local finiteness field. |
| f : EuclideanSpace R (Fin n) -> R | standing | Real-valued representative of the source's scalar locally summable function. |
| p : R | source | Finite real exponent of Theorem 1.33. |
| hp : 1 <= p | source | Exact exponent range, including p=1. |
| hf : forall K, IsCompact K -> MemLp f (ENNReal.ofReal p) (mu.restrict K) | source | Compactwise Lp membership, the source's Lp_loc definition. |
| K : Set (EuclideanSpace R (Fin n)) in hf | source | Every compact test set. |
| IsCompact K in hf | source | Only compact sets are required. |
| MemLp f (ENNReal.ofReal p) (mu.restrict K) in hf | source | Finite p-power integral and a.e. measurability on K. |
| x in the a.e. conclusion | source | Almost every center. |
| r : R in the limiting function | source | All positive radii approaching zero. |
| y in the set integral | source | Integration variable in the closed ball. |
| Fixed Euclidean, Borel and real normed-space instances | typing | Encode the specified ambient geometry and scalar arithmetic. |

## Definitions, nonvacuity and junk values

In the pinned Mathlib, `MemLp f q mu` is defined as `eLpNorm f q mu < infinity`; the eLpNorm is infinity for a function that is not a.e. strongly measurable. Thus this hypothesis really includes measurability; it is not merely a potentially-junk integral inequality. At finite positive q=ofReal p it gives finiteness of the integral of |f|^p. On a compact K, mu(K) is finite, so constants belong to Lp; consequently |f-c|^p is integrable on K for every real c. The elementary bound |f-c|^p <= 2^(p-1)(|f|^p+|c|^p) also proves this directly. Taking c=f(x) proves integrability of the actual averaged integrand for every x and every closed ball, including those centered outside the a.e. good set. The proof's private `integrableOn_norm_sub_rpow` establishes precisely this fact. No conclusion depends on a nonintegrable integral being defined as zero.

The normalized average is the actual source average on positive-finite-mass sets. Every closed ball has finite mass; mu-almost every point belongs to the measure support, where every positive-radius ball has positive mass. The complement of the support is null by second countability. Zero-denominator cases are therefore harmless, are disclosed in the Statement, and are not the reason the limit holds. There is no fderiv, arbitrary `Classical.choose`, quotient representative or conditional fallback hidden in a project definition. The upstream average and MemLp bodies and carriers are appropriate; they respect a.e. equality, characterize the analytic notions used, and introduce no arbitrary choice affecting the theorem.

Nonvacuity: for Lebesgue measure and f(x)=x_1 in positive dimension, f is locally Lp for every finite p>=1 and |f(y)-f(x)|^p <= r^p on the ball, so its average tends to zero. Constant functions also work for every locally finite measure, including singular Dirac masses. In dimension zero the oscillation is identically zero. The zero measure case is allowed and trivially true, alongside these nonzero examples.

## Endpoints, witnesses, strength and traps

The finite-exponent limit is the full printed Theorem 1.33; it is not a uniform-in-x statement or a selected-radius subsequence. Its null set may depend on mu, f and p but is independent of r. There are no external numerical constants or existential functions in the statement. In the usual proof, all rational comparison constants are handled on a single full-measure set; a rational close to f(x) may then depend on x and epsilon. This is allowed by the conclusion and agrees with the source proof.

The p=infinity analogue with local essential-supremum oscillation is false: take Lebesgue measure on R and f the indicator of a positive-measure nowhere-dense compact set (a fat Cantor set). For every x in that set and every r>0, the ball contains a nonempty open interval in the complement. Thus the essential supremum of |f(y)-f(x)| on the ball is 1, and it fails to tend to zero on a positive-measure set. This supplies the endpoint reason required by plan.md section 14. It would improve the note to state that reason explicitly; its finite p is already built into the meaning of the printed p-power formula, and the actual source range is retained. This is different from an Lp estimate that remains valid at infinity with an unchanged norm formulation.

There is no vector-valued target, duality assertion, weak-L1 subsequence claim or compact-support issue. Hypotheses are readable standard measure-theoretic conditions. The scalar choice matches the source, and arbitrary locally finite measures serve the stated applications to singular measures.

## Mechanical warnings and validation scope

`python3 tools/mfg.py coherence` reported no warning for this statement and no nullary-Prop warning. Its exit status 1 was only for a stale generated book; open-task warnings and the general upstream-note count were unrelated. I inspected the actual source, declaration, challenge and relevant upstream definition bodies, without reading another comparison, building Lean, or running an audit-record command.

Verdict: PASS
The note and formal target preserve the source's local Lp assumption, finite real exponent, Radon measure and full a.e. closed-ball oscillation limit. Compactwise integrability and support positivity exclude the junk-integral and zero-denominator traps.

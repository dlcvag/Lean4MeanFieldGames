# Fidelity comparison: Relative-Isoperimetric-Inequality

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Evans–Gariepy, literature/books/foundations/EvansGariepy2015.pdf, §5.6.2, Theorem 5.11(ii), printed pp. 217–218, uses the n≥2 Sobolev exponent 1*=n/(n−1) from Theorem 5.10. For every bounded set E of finite perimeter in R^n and every ball B(x,r), min(|B∩E|, |B−E|)^(1−1/n) ≤ 2 C2 ||∂E||(B°(x,r)). C2 is the dimensional constant of Theorem 4.9: it is fixed before E, x, r. Perimeter is total variation of the distributional derivative of the indicator. The whole-space inequality in part (i) is distinct. The local inequality naturally extends to locally finite perimeter sets and is trivial with infinite extended perimeter; any such extension must preserve the variation and avoid converting infinity to zero.

## Comparison and verdict

Verdict: PASS — The dimensional constant is quantified uniformly, the perimeter is genuine isotropic variation, and the disclosed extension to arbitrary Borel sets is valid.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| d : ℕ | standing | Euclidean dimension. |
| hd : 2 ≤ d | standing | The Sobolev exponent n/(n−1) used in §5.6; the theorem is stated in its d≥2 regime. |
| C₂ : ℝ in ∃ | source | One Poincaré/isoperimetric constant for each dimension. |
| 0<C₂ | source | Positive dimensional inequality constant, which may be enlarged if necessary. |
| x : E d | source | Every ball center, after C₂. |
| r : ℝ | source | Every radius, after C₂. |
| 0<r | source | Nondegenerate ball. |
| S : Set (E d) | ruled | plan.md section 14: the disclosed Euclidean BV extension beyond bounded globally finite-perimeter sets; proof below. |
| MeasurableSet S | ruled | plan.md section 7, restricted statements decision of 22 November 2026: Borel sets are explicitly specified in Statement and Fidelity. Lebesgue-measurable sets have Borel representatives, but that corollary is not the formal quantifier. |
| E.d | standing | EuclideanSpace ℝ (Fin d), Euclidean norm and standard volume. |
| variation.d | typing | The same dimension is inferred. |
| variation.Ω | source | The open ball in the perimeter term. |
| variation.u | source | The characteristic function of S. |
| φ : UnitField d Ω in the supremum | source | All admissible divergence test fields. |
| UnitField.d | typing | Ambient dimension index. |
| UnitField.Ω | source | Domain of compactly supported tests. |
| UnitField.val | source | Vector field R^d→R^d. |
| UnitField.regular | source | C¹ regularity. |
| UnitField.compact | source | Compact support. |
| UnitField.inside | source | tsupport(val)⊆Ω; support is interior, not merely compact relative to a restricted measure. |
| UnitField.bound | source | Pointwise Euclidean norm at most one. |
| x in UnitField.bound | source | Every ambient point. |
| x in the variation integral | source | Integration variable in Ω. |
| div.d | typing | Dimension inference. |
| div.φ | source | The test vector field. |
| div.x | source | Point of evaluation. |
| i : Fin d in div | source | Coordinate sum for divergence. |
| coordDeriv.d | typing | Dimension inference. |
| coordDeriv.f | source | A scalar coordinate of the C¹ field. |
| coordDeriv.i | source | The matching coordinate direction. |
| coordDeriv.x | source | Point of derivative evaluation. |
| indicator argument y | source | Characteristic function equals one on S and zero elsewhere. |

## Source against note; note against Lean

The target signatures in lean/AnalysisBase/BoundedVariation/IsoperimetricInequalities.lean:102 and Challenges/AnalysisBase/BoundedVariation/IsoperimetricInequalities.lean:32 agree. The note correctly distinguishes open and closed balls: the source uses the closed ball on the volume side and its open interior on the perimeter side. Their volume difference is supported on a sphere and has measure zero. The Lean exponent is the real 1−1/d and the power is ENNReal.rpow, not a natural or truncated exponent. d≥2 keeps it strictly positive. The existential C₂ is outside x,r,S, so there is no radius- or set-dependent constant hidden in the conclusion.

## Independent proof of the generalization

If V_B(1_S)=infinity, the right side is infinity because 2C₂>0; this is a legitimate extended-value inequality. Otherwise the Borel indicator is integrable on the finite-volume ball and has finite distributional variation there. Local BV Poincaré gives ||1_S−a||_{d/(d−1),B}≤C₂ V_B(1_S), with a its average. This local version follows from the source by localizing on successively larger concentric inner balls and using BV cutoffs; apply the source's global/local-BV result where the cutoff is identically one, then pass to the full ball by monotone convergence for variation and convergence of the averages. Equivalently, truncate S at almost every inner radius to obtain a bounded finite-perimeter set, apply Theorem 5.11 on that open inner ball, and let those radii increase to r. The artificial boundary lies outside the open-ball perimeter term.

For a≤1/2, |1_S−a|≥1/2 on B∩S; for a>1/2 it is ≥1/2 on B\S. Thus its L^{d/(d−1)} norm is at least one half of the smaller volume to the power 1−1/d. Multiplication by two proves the asserted inequality with a constant depending only on d. This proof verifies the section 14 generalization without assuming the desired theorem. Borel restriction is explicitly visible; a Lebesgue-measurable representative extension would have the same volumes and variation but is not silently claimed as a Lean binder.

## Definitions, bundles and junk-value checks

The entire relevant project closure is E, variation, UnitField, div and coordDeriv in Spec/BoundedVariation/Basic.lean. All five UnitField fields are inventoried above. ScalarTest and HasBVGradient are in the same file but do not occur in this target's definition closure. `variation` takes the supremum of `ENNReal.ofReal (∫_Ω u div φ)`. The admissible class contains zero and is closed under sign reversal, so discarding negative pairings with `ofReal` gives exactly the usual nonnegative variation. It uses the Euclidean field norm, not a coordinatewise max norm.

For this target, u=1_S is bounded measurable. Every admissible φ is globally C¹, with compact topological support contained in the ball; div φ is continuous and vanishes outside that compact support. Its product with u is integrable, so none of these integrals is a junk zero. Every fderiv is classical. No finite-perimeter hypothesis is needed to establish these individual integrals. The supremum may be infinite and is never converted with `toReal`.

Nonvacuity: S empty or all of space gives zero on the left and zero variation; a half-space through the center gives two positive volumes and positive finite perimeter, testing the nontrivial case. Null-set changes of S preserve indicator integrals and variation. The conclusion is the full relative isoperimetric estimate, with the correct constant order and geometry, not a restatement of an assumed inequality. There is no project no-argument Prop, duality trap or weak-compactness assertion.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.

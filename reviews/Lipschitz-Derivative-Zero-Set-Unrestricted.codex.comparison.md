# Fidelity comparison: Lipschitz-Derivative-Zero-Set-Unrestricted

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

Evans–Gariepy Theorem 3.3(i), p.107: f:Rⁿ→Rᵐ locally Lipschitz, Z={x:f(x)=0}; Df(x)=0 for Lebesgue almost every x∈Z. Its proof first chooses a differentiability point which is a density-one point of Z (Rademacher and differentiation theorem), so actual differentiability is included, not just a totalized derivative value. Equivalent ambient quantifiers: for almost every x, f(x)=0 implies HasDerivative(f,0,x). No global Lipschitz constant is required.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| n : ℕ | standing | Finite Euclidean source dimension. |
| m : ℕ | standing | Finite Euclidean target dimension. |
| f : ℝⁿ → ℝᵐ | source | The map in Evans–Gariepy Theorem 3.3(i). |
| hf : LocallyLipschitz f | source | Local, not global Lipschitz continuity. |
| x : ℝⁿ under ∀ᵐ | source | Ambient almost-everywhere point. |
| f x = 0 | source | Antecedent restricting the conclusion to the zero level set. |
| zero continuous linear map in HasFDerivAt | typing | Explicit type of the asserted derivative; not an extra hypothesis. |

## Comparison and checks

Source → note: Evans–Gariepy Theorem 3.3(i), p.107, is stated on Z={f=0}. Its proof invokes genuine differentiability and a density-one point, so the note is right to assert `HasFDerivAt`, not merely a zero value of a totalized derivative. Since locally Lipschitz maps are continuous, Z is closed and measurable; almost everywhere for restricted volume is equivalent to ambient almost everywhere with the implication f(x)=0 → property.

Note → Lean: `AnalysisBase/Lp/LipschitzLevelSets.lean:167` and `Challenges/AnalysisBase/Lp/LipschitzLevelSets.lean:26` match exactly. `LocallyLipschitz` does not conceal a global Lipschitz constant. `HasFDerivAt f 0 x` asserts the derivative exists and is the zero map. The production argument explicitly uses measurability of Z and the restricted version; it does not prove this by simplifying a junk derivative to zero.

Constants/witnesses: there is no asserted numerical constant. Local Lipschitz neighborhoods/constants may depend on the point as allowed by the source. The ambient exceptional null set depends on f and the dimensions, and is fixed before x is considered. No source-independent exceptional set is asserted.

Independent proof sketch: at almost every zero-set point, Rademacher supplies Df and Lebesgue differentiation gives density 1 of Z. If the derivative were nonzero, one scalar component would have nonzero directional differential. On a cone of directions of positive solid angle the first-order approximation would force f≠0 near x, contradicting density 1. All finite target components are covered; the restricted/ambient conversion gives precisely the displayed implication.

Vacuity/junk: f≡0 makes the antecedent true everywhere and the conclusion genuinely holds. Distance to a positive-measure closed set provides a nonconstant map with a substantial zero set. The cusp f(x)=|x| illustrates why the null exceptional set is necessary: at 0 the derivative does not exist, and that point is not falsely certified by a derivative fallback. If n=0 the domain is a singleton and every derivative from its zero vector space is zero; if m=0 the map is the unique zero map. These boundary dimensions are harmless. No improper integral or quotient occurs, no project structure is used, and none of the weak-compactness, scalar-duality or compact-support traps applies.

Verdict: PASS

## Mechanical checks

`python3 tools/mfg.py coherence` printed no warning for this target, including no argument-free `Prop` warning. Its two errors are stale generated book editions; its task warnings are unrelated. No book, note, declaration or record was changed. This audit does not claim a fresh build or kernel replay.

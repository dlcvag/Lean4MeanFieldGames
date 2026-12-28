# Fidelity comparison: Nemytskii-Mixed-Nonneg-Vec-Continuous

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier FAIL (22 November) was only about the Fidelity section: it presented the result as an extension of Ekeland and Témam Proposition IV.1.1 and never said the statement is not printed. The note now says plainly that it is a project theorem not printed in literature/, says what Proposition IV.1.1 (printed p. 77) actually states and that neither statement implies the other, and carries the tag project-lemma. The earlier objection no longer stands.

## Source premises, reconstructed before reading the Lean

The note cites Ekeland and Témam, Convex Analysis and Variational Problems (SIAM 1999), Proposition IV.1.1, printed p. 77 (PDF p. 92, PDF = printed + 15; image read). Setting of Section IV.1.2: Ω an open (for the proposition, Borel) subset of R^n, g : Ω × E → F a Carathéodory mapping (measurable in x for each ξ, continuous in ξ for almost every x, equations (1.7), (1.8)), E and F Banach spaces. Proposition 1.1: if the Nemytskii map u ↦ g(·, u(·)) takes L^p(Ω; E) into L^r(Ω; F) with 1 ≤ p, r < ∞, then it is continuous for the norm topologies; the proof extracts an a.e. convergent subsequence with an L^p majorant and applies dominated convergence.

What the source does not contain: a growth hypothesis, a boundedness conclusion (the mapping property is a hypothesis there), two input arguments with two exponents, or a general measure space. So this note's statement is not printed in the cited source. It is a project lemma, as its Fidelity section and its tag now say, and I judge it by its mathematics and a proof sketch of my own, as the rules for project lemmas require.

## Statement against Lean

The Statement (V-valued two-exponent Nemytskii continuity, kernel on E × [0, ∞)) reads the same as the Lean declaration `AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg_vec` in `Challenges/AnalysisBase/Lp/NemytskiiMixed.lean`: hypotheses, quantifier order, exponents (ofReal of s, a*s, b*s) and conclusion agree binder by binder. The Lean says `MemLp` where the Statement says membership in L^p of the exponent shown; for an exponent below 1 (possible for as and bs in the boundedness statements) the Statement's L^{as} must be read as the set of functions with finite integral of the as-th power of the norm, which is what MemLp means; the Statement does not say this, which is a readability finding and not a failure, because for the continuity statements as and bs are at least 1.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Ω, MeasurableSpace Ω, μ | ruled | General measure space: the project lemma has no source setting; plan.md section 14 (The setting) allows general measures for Lp estimates, and the sketch below proves the statement for any measure. |
| E with NormedAddCommGroup E | ruled | Only the norm of E and measurability of P are used; plan.md section 14 (The setting) asks for the structure the argument uses. Sketch below. |
| V with NormedAddCommGroup V | ruled | Only the norm of V is used; plan.md section 14 (The setting), target spaces. Sketch below. |
| F : Ω → E → ℝ → V | typing | The Nemytskii kernel with two arguments, of types E and ℝ. |
| hmeas : for all p and m with 0 ≤ m, x ↦ F x p m is AEStronglyMeasurable | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). Carathéodory measurability, required only on the physical region m ≥ 0. |
| hcont : for a.e. x, F x is ContinuousOn the set of (p, m) with 0 ≤ m | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). Joint continuity on E × [0, ∞) only, which is all that is used because M is nonnegative a.e. |
| a b s : ℝ, ha : 0 < a, hb : 0 < b, hs : 1 ≤ s | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). Growth exponents and output exponent s in [1, ∞); s = ∞ is false for continuity (counterexample below). |
| has : 1 ≤ a * s, hbs : 1 ≤ b * s | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). Input exponents at least 1 so that the convergence hypotheses are norm convergence in genuine Lp spaces (the proof uses the dominated subsequence theorem, valid for exponents at least 1). |
| g : Ω → ℝ, hg : MemLp g (ofReal s) μ | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). The integrable part of the growth bound; g may take negative values, harmless (see sketch). |
| C : ℝ, hgrowth : growth bound norm of F x p m ≤ C * (norm p ^ a + m ^ b + g x), for a.e. x and all p and all m ≥ 0 | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). For C < 0 the bound cannot hold on a set of positive measure (take p = 0 and m large, or m = 0 and p large), so the statement is vacuous but true; assume C ≥ 0 below. Real powers are of nonnegative bases only. |
| P : ℕ → Ω → E, P₀ : Ω → E, hP, hP₀ (MemLp at ofReal (a*s)) | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). The input sequence and its limit in L^{as}. |
| hlimP : eLpNorm (P n - P₀) (ofReal (a*s)) μ → 0 | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). Norm convergence in L^{as}, a limit of finite quantities. |
| M : ℕ → Ω → ℝ, M₀ : Ω → ℝ, hM, hM₀ (MemLp at ofReal (b*s)) | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). The density sequence and its limit in L^{bs}. |
| hM_nn : for all n, M n ≥ 0 a.e.; hM₀_nn : M₀ ≥ 0 a.e. | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). Nonnegativity, needed because F is only controlled for m ≥ 0. |
| hlimM : eLpNorm (M n - M₀) (ofReal (b*s)) μ → 0 | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). Norm convergence in L^{bs}. |
| Conclusion: eLpNorm of F(·,P n,M n) - F(·,P₀,M₀) at ofReal s tends to 0 | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). The continuity claim of the project lemma; the differences are in L^s (see sketch), so eLpNorm is finite and no value is junk. |

## Constants and witnesses

The conclusion has no constants: it is a convergence statement or a membership statement. C and g are hypotheses and are fixed before the sequences, as the Statement says.

## Proof sketch (the statement is a project lemma with no printed source)

Assume C ≥ 0 (otherwise the growth hypothesis is unsatisfiable on a set of positive measure, so the statement holds vacuously).

1. Measurability of x ↦ F(x, P(x), M(x)). Replace P and M by strongly measurable representatives; this changes the composition only on a null set. Take simple functions s_k → P and t_k → M pointwise with t_k ≥ 0 (possible because M ≥ 0 a.e., after changing M on a null set). Then x ↦ F(x, s_k(x), t_k(x)) is a finite sum of terms indicator times F(·, p_i, m_j), each a.e. strongly measurable by hmeas. By hcont, for a.e. x it converges to F(x, P(x), M(x)) (continuity within the closed half-space m ≥ 0 suffices because t_k(x) ≥ 0 and M(x) ≥ 0). An a.e. limit of a.e. strongly measurable functions into the metrizable space V is a.e. strongly measurable. No separability of E or V is needed since the approximants have finite range.
2. Membership in L^s. From the growth bound, the norm of F(x, P(x), M(x)) is at most C (norm P(x) ^ a + M(x) ^ b + abs g(x)) a.e. The function norm P ^ a lies in L^s exactly when P lies in L^{as}, and abs M ^ b in L^s exactly when M lies in L^{bs} (Minkowski for the sum, valid for every s ≥ 1; the exponents as and bs may be below 1, where the claim is the identity of integrals of the s-th powers). So the composition is in L^s.
3. Continuity. Let P_n → P₀ in L^{as} and M_n → M₀ in L^{bs}, with as and bs at least 1, so these are complete normed spaces. Given a subsequence, the dominated subsequence theorem (Brezis Theorem 4.9, proved in this project for general measures) gives a further subsequence with P_n → P₀ and M_n → M₀ a.e., norm P_n at most h₁ in L^{as} and abs M_n at most h₂ in L^{bs}. By hcont, F(x, P_n, M_n) → F(x, P₀, M₀) a.e. Also norm of the difference to the power s is at most (2C (h₁^a + h₂^b + abs g + norm P₀ ^ a + abs M₀ ^ b)) ^ s, which is integrable because s < ∞ and h₁^a, h₂^b, g, P₀^a, M₀^b are in L^s. Dominated convergence gives convergence to 0 in L^s along the sub-subsequence; since every subsequence has such a further subsequence, the whole sequence converges.

Endpoint s = ∞ (why the Lean excludes it): the statement fails. Take Ω = ℝ with Lebesgue measure, E = ℝ, F(x, p, m) = min(1, abs (x p)), a = b = 1, g = 1, C = 1, P_n = 1/n and P₀ = 0, M_n = M₀ = 0. All hypotheses hold in L^∞, but the essential supremum of F(·, P_n, 0) - F(·, 0, 0) = min(1, abs x / n) is 1 for every n. So the omitted endpoint s = ∞ is not a case where the result holds. The same example shows that the Lean's s is rightly a real number.

## Traps

- Junk values: Real.rpow is applied only to nonnegative bases (norm p, abs m, and m with 0 ≤ m). eLpNorm is infinite for a function that is not a.e. strongly measurable, but measurability of the composition is proved in step 1, so no value is junk. No integral, derivative, supremum or dimension appears.
- Vacuity: the hypotheses are satisfiable (for example F(x, p, m) = norm p ^ a + m ^ b, g = 0, C = 1, constant sequences), and the conclusion is not trivial.
- Restriction: none relative to any printed statement, since none is printed. The statement is a restricted version of nothing; it is the project's own two-exponent growth version of the Krasnoselskii theorems.
- The front matter field `sources: ["Ekeland"]` lists a source that does not print this statement. The Fidelity section disclaims it, so I do not treat it as citing a source for a statement the source does not make; I report it as a finding: either empty the field or keep it only as a related reference.
- Mathlib restatement: no. The result is not a restatement of a Mathlib theorem, and the note has no restates_mathlib field.
- Standalone Statement: yes, all symbols are standard or defined; mathematics is in LaTeX.

Verdict: PASS

Reasons: the Fidelity section now says plainly that there is no printed source and the tag project-lemma is present; the Lean agrees with the Statement; every binder is a project-lemma hypothesis (ruled by the decision of 22 November 2026); the statement is true by the sketch above. The endpoint s = infinity is excluded, and the result is false there (counterexample above), so no reason is required of the note.

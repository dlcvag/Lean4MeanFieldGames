# Fidelity comparison: Convolution-Support-Subset

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

Nothing in the note's Statement or Fidelity section has changed that answers the earlier objection: it still says "This is Brezis, Proposition 4.18", still states conjuncts about the pointwise support of a representative, still has no `project-lemma` tag and no `restates_mathlib` field, and its Fidelity section still only admits that `tsupport` is not the essential support Brezis uses. The earlier objection stands.

## Source premises, reconstructed before reading the Lean

Source read today: Brezis (2011), Proposition 4.17 (the definition of the support of a class), Remark 9, Proposition 4.18 and Remark 10, printed pp. 105-106 (PDF 120-121, text layer; PDF = printed + 15). Brezis says (p. 105) that the usual support (closure of the set where f is nonzero) is not adequate for equivalence classes and defines the intrinsic support supp f as the complement of the union of all open sets on which f = 0 a.e. Proposition 4.18: f in L^1(R^N), g in L^p(R^N), 1 ≤ p ≤ infinity; then supp(f ⋆ g) is contained in supp f + supp g. (The printed statement has no closure.) Remark 10: if both f and g have compact support then f ⋆ g has compact support; it need not if only one has. Remark 9(b): for continuous f the new support is the usual one. The convolution of an L^1 and an L^p function is defined almost everywhere (Theorem 4.15). Nothing in Brezis concerns the pointwise set where f is nonzero, nor the case where only f has compact support.

## Statement and Lean

The Statement has four parts about `support` (pointwise), `tsupport` (its closure) and compact support of f ⋆ g for d, p ≥ 1, f in L^1(R^d), g in L^p(R^d). The Lean `convolution_support_subset` (Challenges/AnalysisBase/Lp/Mollification.lean) states, for functions f, g : EuclideanSpace ℝ (Fin d) → ℝ with the unused hypotheses `_hp`, `_hf`, `_hg`, the pointwise-support inclusion, the topological-support inclusion with a closure, the inclusion without a closure when f has compact support, and compact support of f ⋆ g when f and g do (all in terms of `Function.support` and `tsupport` of the Mathlib convolution).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | ruled | plan.md section 14 (The setting): explicit Euclidean setting. |
| p with 1 ≤ p (infinity allowed) | source | 1 ≤ p ≤ infinity. |
| f g : EuclideanSpace ℝ (Fin d) → ℝ | typing | Representatives of classes. |
| _hf : Integrable f volume | source | f in L^1. |
| _hg : MemLp g p volume | source | g in L^p. |
| Conjunct 1: pointwise support of f ⋆ g inside the sum of pointwise supports | excess | A statement about the sets where the representatives are nonzero, which Brezis explicitly rejects for classes and does not print; it is Mathlib's `support_convolution_subset`. |
| Conjunct 2: tsupport of f ⋆ g inside the closure of the sum of tsupports | excess | The topological support of a representative, not the intrinsic support of Proposition 4.18; not comparable with it in either direction. |
| Hypothesis of conjunct 3: f has compact support (pointwise) | excess | Not in Proposition 4.18 or Remark 10, and pointwise rather than intrinsic. |
| Conclusion of conjunct 3: tsupport of f ⋆ g inside the sum of tsupports | excess | Not printed anywhere in the source. |
| Hypotheses of conjunct 4: f and g have compact support (pointwise) | excess | Remark 10 assumes compact intrinsic support; pointwise compact support is a smaller class of representatives, so this restricts the source's class. |
| Conclusion of conjunct 4: f ⋆ g has compact support | excess | The pointwise form of Remark 10's conclusion. |

## Constants and witnesses

None; set inclusions and a compactness claim.

## The mismatches

1. Different definition. The note uses pointwise `support` and `tsupport`, the notion Brezis warns about; Proposition 4.18 and Remark 10 are about the intrinsic essential support. The Fidelity section admits the difference but still opens with "This is Brezis, Proposition 4.18". It does not say the statement is a different, pointwise lemma, and the note is not tagged `project-lemma`, so the stepping-stone and project-lemma conditions of the ruling are not met: the note presents the pointwise statement as the source's proposition.
2. Truth only by a Lean convention. Read as mathematics, f ⋆ g for f in L^1 and g in L^p is an almost-everywhere defined function, so its pointwise support is not defined unless a value is fixed where the integral does not converge. The Statement does not give the convention; the Lean uses the Bochner integral, which is 0 there, and conjunct 1 is true because of it (assigning an arbitrary value at a non-integrable point would make the inclusion false). This is the junk-value case the ruling names.
3. Restriction of class (conjunct 4). Counterexample to equivalence with Remark 10: d = 1, f = indicator of [-1, 1] plus the indicator of the integers other than -1, 0, 1; f is in L^1 and equals the first term a.e., so it has compact intrinsic support, but its pointwise tsupport contains all of Z, which is not compact, so the hypothesis HasCompactSupport f of the Lean fails for it.
4. Undefined symbols in the Statement: support, tsupport and the convolution are not defined there (readability finding).
5. Mathlib: the proof is `support_convolution_subset` (conjunct 1), closure monotonicity (conjunct 2), `IsClosed.add_left_of_isCompact` (conjunct 3) and `HasCompactSupport.convolution` (conjunct 4); the result is Mathlib's pointwise lemma, not Brezis's proposition. The note carries no `restates_mathlib` field; it should be reported as a finding, although the four-conjunct statement is not one Mathlib theorem.

Verdict: FAIL

Reasons: the note presents a pointwise-support statement (Mathlib's) as Brezis Proposition 4.18, which is about the intrinsic support, and the Statement is true only because the Bochner integral is 0 where the convolution integral does not converge. Smallest fix: either (a) restate the Statement and Lean with the essential support (the project already has a note for that, Convolution-Essential-Support-Subset), or (b) keep the pointwise lemma but retitle it, tag it `project-lemma`, drop the claim that it is Proposition 4.18, say in the Statement that f ⋆ g is the function defined by the integral where it converges and 0 elsewhere, and add a proof sketch; the pointwise lemma has no printed source.

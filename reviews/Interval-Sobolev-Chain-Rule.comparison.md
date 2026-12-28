# Fidelity comparison: Interval-Sobolev-Chain-Rule

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier FAIL was that the Lean is for a bounded interval (a, b) only, while Corollary 8.11 is for any open interval, with no ruling. The ruling of 22 November allows a bounded interval for a general one if the title or Statement names it, the Statement is true, and the Fidelity section says the source is more general. The title and Statement name the bounded interval (a, b) with a < b, and the Fidelity section says that Brezis states the corollary on a general open interval I with G(0) = 0 and that the Lean is on a bounded interval and omits G(0) = 0. The earlier objection no longer stands.

## Source premises, reconstructed before reading the Lean

Source read today: Brezis (2011), Corollary 8.11 and footnote 9, printed pp. 215-216 (PDF 230-231, text layer; PDF = printed + 15), with the definition of W^{1,p}(I) on p. 202 (read earlier). Standing: I an open interval, possibly unbounded; 1 ≤ p ≤ infinity; W^{1,p}(I) is the set of u in L^p(I) with some g in L^p(I) such that the integral of u φ' equals minus the integral of g φ for all φ in C_c^1(I). Corollary 8.11: G in C^1(R) with G(0) = 0, u in W^{1,p}(I); then G∘u is in W^{1,p}(I) and (G∘u)' = (G'∘u) u'. Footnote 9: G(0) = 0 is unnecessary when I is bounded (or I unbounded and p = infinity), essential for unbounded I and p < infinity. The proof: |G(s)| ≤ C|s| on [-M, M] with M = norm of u in L^infinity (Theorem 8.8), then density of C_c^1(R) functions in W^{1,p}(I) (p < infinity) and a separate argument for p = infinity.

## Statement and Lean

The Statement: a < b, 1 ≤ p ≤ infinity, u, g in L^p(a, b) a weak-derivative pair against C^1(R) functions with compact support in (a, b), G in C^1(R); then G∘u and (G'∘u) g are in L^p(a, b) and the weak-derivative identity holds. The Lean `interval_sobolev_chain_rule` has `hab : a < b`, `hp : 1 ≤ p`, `hu`, `hg` as `MemLp` on the restricted measure `volume.restrict (Ioo a b)`, `hu_weak` (the identity against `ContDiff ℝ 1 φ`, `HasCompactSupport φ`, `tsupport φ ⊆ Ioo a b`, with interval integrals), `hG : ContDiff ℝ 1 G`, and the three conclusions with `deriv G (u x) * g x`. The test class is the book's C_c^1(I) extended by zero. This matches.

Truth as mathematics: on a bounded interval u has an absolutely continuous (hence bounded) representative, so G∘u and G'∘u are bounded, giving the two memberships for every p including infinity (bounded functions lie in L^p of a finite measure; g is in L^p); the weak-derivative identity follows from the chain rule for absolutely continuous functions and integration by parts against C_c^1(a, b), or by Brezis's density argument. G(0) = 0 is not needed (footnote 9). `deriv G` is the true derivative since G is C^1.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| a b : ℝ with a < b (a bounded interval) | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): a bounded interval where the source has any open interval; named in title and Statement, disclosed in the Fidelity section. |
| p with 1 ≤ p, infinity allowed | source | 1 ≤ p ≤ infinity. |
| hu : MemLp u p on Ioo a b | source | u in L^p(I). |
| hg : MemLp g p on Ioo a b | source | g in L^p(I). |
| hu_weak : weak-derivative identity against C^1 compactly supported tests in Ioo a b | source | The definition of W^{1,p}(I) with the C_c^1(I) test class. |
| hG : ContDiff ℝ 1 G | source | G in C^1(R). |
| Absence of G(0) = 0 | standing | Footnote 9: unnecessary for bounded intervals; the Statement is true without it. |
| Conclusion: G∘u and (G'∘u) g lie in L^p | source | G∘u is in W^{1,p} and its derivative is (G'∘u) u'. |
| Conclusion: weak identity for G∘u with derivative (G'∘u) g | source | (G∘u)' = (G'∘u) u'. |

## Constants and witnesses

None.

## Traps

- Junk values: none; `deriv G` is the true derivative, `deriv φ` too; all integrals are of integrable functions (bounded compactly supported test functions against L^p functions on a bounded interval).
- Vacuity: satisfiable (any C^1 function u with its derivative) and not trivial.
- Per the ruling the bounded-interval case does not count as Corollary 8.11 for coverage; the unbounded case with G(0) = 0 is not covered and the inventory row stays open. The Fidelity section opens with "This is Brezis Corollary 8.11"; "this proves the bounded-interval case of" would be better wording, a finding only, since the section goes on to say plainly what differs.
- Mathlib restatement: no.

Verdict: PASS

Reasons: stepping stone: the restriction to a bounded interval is named in the title and the Statement, the Statement is true as written, and the Fidelity section says that the source is stated on a general open interval with G(0) = 0 and that the Lean is on a bounded interval; no other binder differs from the source.

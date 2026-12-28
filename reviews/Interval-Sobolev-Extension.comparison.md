# Fidelity comparison: Interval-Sobolev-Extension

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier FAIL had two grounds: (1) bounded intervals only, with no ruling, and (2) Theorem 8.6 is about a bounded linear operator while the main declaration gives a per-pair existence statement without linearity. Ground (1) is now covered by the ruling of 22 November (title "on a Bounded Interval", the Statement, and the Fidelity section saying Brezis states the theorem for an arbitrary open interval). For ground (2) the Fidelity section now says that Brezis bundles the extension as a bounded linear operator P and that linearity and the explicit reflection formula are stated in `interval_sobolev_extension_reflection` while the uniform length-dependent bounds are in `interval_sobolev_extension`, and the Statement's second paragraph states linearity of the explicit formulas. So the note says what the source states and that it proves less (no single bounded linear operator is stated). I judge the earlier objection met, with a finding.

## Source premises, reconstructed before reading the Lean

Source read today: Brezis (2011), Theorem 8.6 (extension operator) and the start of its proof, printed p. 209 (PDF 224, text layer; PDF = printed + 15); the rest of the proof and Lemma 8.3 on pp. 210-211 (PDF 225-226) also read today. I is an open interval, bounded or not; 1 ≤ p ≤ infinity. There is a bounded linear operator P : W^{1,p}(I) → W^{1,p}(R) with (i) Pu restricted to I equals u; (ii) the L^p(R) norm of Pu is at most C times that of u in L^p(I); (iii) the W^{1,p}(R) norm of Pu is at most C times that of u in W^{1,p}(I), where C depends only on abs I, which may be infinite (footnote 6, read earlier: C = 4 and 4(1 + 1/abs I)). Brezis builds P for I = (0, infinity) by reflection, and for bounded I = (0, 1) by splitting u = ηu + (1 - η)u with the Figure 5 cutoff, extending each part by Lemma 8.3 and reflection.

## Statement and Lean

The Statement: L > 0; there is C > 0 depending only on L such that for every a < b with b - a = L, every p in [1, infinity] and every weak-derivative pair u, g in L^p(a, b), there are U, G in L^p(R) with (1) the weak identity on R against C_c^1(R), (2) U = u and G = g on (a, b), (3) the two norm bounds. "Moreover" for every cutoff η in C_c^1(R) with support in (2a - b, 2b - a) and η = 1 on [a, b] the explicit reflection formulas U and G satisfy (1) and (2) and depend linearly on (u, g) at each point. The Lean: `interval_sobolev_extension` (the first part, with `∃ C, 0 < C ∧ ∀ {a b}, b - a = L → ∀ {p}, 1 ≤ p → …`) and `interval_sobolev_extension_reflection` (the explicit formulas, with the conjunction of the memberships, the weak identity on R, the pointwise equalities on `Ioo a b`, and the pointwise linearity identities in (c₁, c₂, u₁, u₂, g₁, g₂, x)). They match the Statement. The order of quantifiers (C before a, b, p, u, g) matches the source's "C depends only on the length" and is independent of p.

Truth: with η obtained by affine rescaling of a fixed unit bump, ‖η‖_infinity ≤ 1 and ‖η'‖_infinity at most a multiple of 1/L; U is supported in (a - L, b + L) and is the sum of the three reflected pieces times η, so its L^p norm is at most (3 to the 1/p) times that of u, and G = η' times the reflected u plus η times the odd-reflected g has norm at most (a multiple of 1/L) times that of u plus that of g. The weak identity on R reduces, by changing variables, to the weak identity on (a, b) against ψ(y) = (ηφ)(y) - (ηφ)(2a - y) - (ηφ)(2b - y), which is C^1 on [a, b] and vanishes at a and b (η is zero near 2a - b and 2b - a), then to C_c^1(a, b) tests by density or by the integration by parts that uses the absolutely continuous representative. The Lean statement has a checked proof, so it is true.

## Binder and hypothesis table, `interval_sobolev_extension`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| L > 0 and every a b with b - a = L (bounded intervals) | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): bounded intervals where the source has any open interval; named in title and Statement, disclosed in the Fidelity section. |
| C > 0 chosen before a, b, p, u, g | source | C depends only on the length and not on p or the position, as in footnote 6. |
| p with 1 ≤ p, infinity allowed | source | 1 ≤ p ≤ infinity. |
| u, g in L^p(a, b), weak identity | source | u in W^{1,p}(I) with derivative g. |
| Conclusion: U, G in L^p(R) with the weak identity on R against C^1 tests of compact support | source | Pu is in W^{1,p}(R). |
| Conclusion: U = u and G = g on (a, b) pointwise | source | (i), asserted for the given representatives, which the explicit formula satisfies. |
| Conclusion: the two norm bounds with the sum norm | source | (ii) and (iii). |
| Absence of a single bounded linear operator P | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): the per-pair existence with bounds proves less than the bundled operator; the Fidelity section says that the source bundles an operator and that linearity is stated separately. |

## Binder and hypothesis table, `interval_sobolev_extension_reflection`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| a b with a < b | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): bounded interval, as above. |
| p with 1 ≤ p | source | 1 ≤ p ≤ infinity. |
| η C^1 with compact support, support in (2a - b, 2b - a), η = 1 on [a, b] | typing | Construction data for the cutoff; satisfiable (a rescaled bump), so not vacuous. The explicit reflection about both endpoints is the project's construction, not Brezis's (which reflects about 0 and 1 after splitting with the Figure 5 cutoff); the Statement does not call it the printed one. |
| Conjunct 1: for each weak-derivative pair, U and G are in L^p(R), satisfy the weak identity on R, and equal u and g on (a, b) | source | (i) and membership in W^{1,p}(R). |
| Conjunct 2: the formulas are pointwise linear in (u, g) | typing | An algebraic identity by unfolding the if-then-else; it states the linearity of the construction and is the only linearity claim. |

## Constants and witnesses

C depends only on L, as in the source (which allows dependence on the length); not on p, a or b separately. The conclusion's U and G are witnesses depending on (u, g) and on η through the explicit formula.

## Traps

- Junk values: for x below 2a - b the formulas evaluate u at 2a - x, a point outside (a, b) where the representative is junk, but it is multiplied by η(x) = 0 and η'(x) = 0 (support inside the open interval), so nothing leaks; on (a, b) η = 1 and η' = 0, so U = u and G = g there.
- Vacuity: none; satisfiable.
- Finding: Fidelity should say in one sentence that no single bounded linear operator P is stated: the linearity of the explicit formula and the bounds of the existence statement are not combined for the same construction. As written it says this implicitly ("linearity ... stated in extension_reflection, while the uniform length-dependent norm bounds are stated in extension"); I accept that as plain enough.
- Per the ruling this does not count as Theorem 8.6 for coverage; the inventory row stays open (unbounded intervals, the bundled bounded linear operator).
- Mathlib restatement: no (a module of over a thousand lines).

Verdict: PASS

Reasons: stepping stone: the bounded-interval restriction is named in the title and Statement, the Statement is true as written (checked proofs, sketch above), and the Fidelity section says that Brezis states the theorem for an arbitrary open interval and as a bounded linear operator, and where linearity and bounds are stated here. The constant depends only on L, as in the source.

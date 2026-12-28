# Fidelity comparison: Interval-Sobolev-Product-Rule

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier FAIL was that the Lean is for a bounded interval (a, b) only, while Corollary 8.10 is for any open interval, with no ruling. Under the ruling of 22 November a bounded interval is allowed for a general one if the title or Statement names it, the Statement is true, and the Fidelity section says the source is more general. The title and Statement name the bounded interval, and the Fidelity section says that Brezis states the result for an arbitrary open interval, bounded or unbounded, and that the Lean is restricted to a bounded open interval. The earlier objection no longer stands.

## Source premises, reconstructed before reading the Lean

Source read today: Brezis (2011), Corollary 8.10, printed p. 215 (PDF 230, text layer; PDF = printed + 15), with the definition on p. 202 and Theorems 8.2 and 8.8 as used in the proof. Assumptions: I an open interval (any); 1 ≤ p ≤ infinity; u, v in W^{1,p}(I). Conclusion: uv in W^{1,p}(I) with (uv)' = u'v + uv' (10), and the integration by parts formula (11): the integral of u'v from y to x equals u(x)v(x) - u(y)v(y) minus the integral of uv', for all x, y in the closure of I, with the continuous representatives. The proof uses u in L^infinity (Theorem 8.8) for uv in L^p, density for p < infinity, and a localization for p = infinity.

## Statement and Lean

The Statement: a < b, 1 ≤ p ≤ infinity, u, g, v, h in L^p(a, b) with u' = g and v' = h weakly (against C^1 functions of compact support in (a, b)); then (1) uv and gv + uh are in L^p(a, b); (2) the weak identity for uv with derivative gv + uh; (3) for any ũ, ṽ continuous on [a, b] and equal a.e. to u, v on (a, b), for all x, y in [a, b], the integral of g v from y to x equals ũ(x)ṽ(x) - ũ(y)ṽ(y) minus the integral of u h from y to x. The Lean `interval_sobolev_product_rule` agrees: `hab : a < b`, `hp : 1 ≤ p`, `MemLp` for u, g, v, h on `volume.restrict (Ioo a b)`, the two weak identities, and the four conclusions with `∀ u_tilde v_tilde`, `ContinuousOn … (Icc a b)`, a.e. equality on `Ioo a b`, `∀ x ∈ Icc a b, ∀ y ∈ Icc a b` and oriented interval integrals `∫ t in y..x`.

Truth as mathematics: on a bounded interval u and v have absolutely continuous, bounded representatives, so uv, gv + uh are in L^p (g, h in L^p), the product is absolutely continuous with derivative gv + uh a.e., and (2), (3) follow; the integrals in (3) are of products of a bounded function and an L^p function on a bounded interval, hence integrable, so there is no junk. Universal quantification over ũ and ṽ is harmless because continuous representatives exist and are unique.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| a b : ℝ with a < b (a bounded interval) | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): a bounded interval where the source has any open interval; named in title and Statement, disclosed in the Fidelity section. |
| p with 1 ≤ p, infinity allowed | source | 1 ≤ p ≤ infinity. |
| hu, hg, hu_weak | source | u in W^{1,p} with u' = g. |
| hv, hh, hv_weak | source | v in W^{1,p} with v' = h. |
| Conclusion 1: u times v and g v plus u h are in L^p | source | uv in L^p and (uv)' in L^p. |
| Conclusion 2: weak identity for uv | source | Formula (10). |
| Conclusion 3: for all continuous representatives and x, y in [a, b], formula (11) | source | Formula (11) for x, y in the closure of I; oriented integrals with y larger than x allowed as in the book. |

## Constants and witnesses

None.

## Traps

- Junk values: none; all integrals are of integrable functions; `deriv φ` is genuine for C^1 test functions.
- Vacuity: satisfiable (any C^1 pair) and not trivial.
- Per the ruling the bounded-interval case does not count as Corollary 8.10 for coverage; the unbounded case (for example u, v in W^{1,2}(R)) is not covered and the inventory row stays open. The Fidelity section opens with "This is Brezis Corollary 8.10"; "this proves the bounded-interval case of" would be better wording, a finding only.
- Mathlib restatement: no.

Verdict: PASS

Reasons: stepping stone: the restriction to a bounded interval is named in the title and the Statement; the Statement is true as written; the Fidelity section says the source is stated for an arbitrary open interval and that the Lean is restricted to a bounded one; no other binder differs from the source.

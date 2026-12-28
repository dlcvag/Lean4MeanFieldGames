# Fidelity comparison: Interval-Sobolev-Zero-Boundary

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the earlier FAIL was only that Brezis states the theorem for every open interval while the Lean has a bounded interval (a, b); the note's Fidelity section now says exactly that and the title and Statement name the interval (a, b), so the earlier objection no longer stands once the ruling of 22 November 2026 on stepping stones is applied.

## Source premises (reconstructed before reading the Lean)

Brezis, Section 8.3, definition of W_0^{1,p}(I) and footnote 10, printed p. 217 (PDF 232, read); Theorem 8.12, printed p. 217; Theorem 8.2 (continuous representative), printed p. 204. I is any open interval (possibly unbounded), 1 <= p < infinity (the book does not define W_0^{1,infinity}, footnote 10). W_0^{1,p}(I) is the closure of C^1_c(I) in W^{1,p}(I) (norm: p-norm of u plus p-norm of u'). Theorem 8.12: for u in W^{1,p}(I), u is in W_0^{1,p}(I) if and only if u = 0 on the boundary of I (u the continuous representative). For bounded I = (a, b) the boundary is {a, b}.

## How the Lean encodes it

u, g : R -> R in MemLp p on volume.restrict (Ioo a b); weak identity against C^1 tests with compact support inside (a, b); u_tilde continuous on [a, b] and equal to u a.e. on (a, b). The conclusion is an iff between u_tilde a = 0 and u_tilde b = 0, and the existence of a sequence of C^1 compactly supported functions in (a, b) converging to u and to g in the p-norm. In the metric space W^{1,p}(a, b) points of the closure are exactly limits of sequences, so this is the closure definition.

## Binder table (interval_sobolev_zero_boundary)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| a b : R (bounded interval) | ruled | Restricts the source's arbitrary open interval to a bounded one. Named in the title and Statement, the Fidelity section says Brezis states it for an arbitrary open interval, and the Statement is true as written: decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). |
| hab : a < b | standing | The interval is nonempty and open, as in the source. |
| p, hp : 1 <= p, hp_top : p != top | source | 1 <= p < infinity, as in the definition of W_0^{1,p} (footnote 10). |
| u, g, hu, hg, hu_weak | source | u in W^{1,p}(a, b) with weak derivative g (C^1 tests, compact support in (a, b)). |
| u_tilde, hu_cont, hu_ae | standing | The continuous representative of Theorem 8.2; it exists and is unique, so the extra variable only names u(a), u(b) and does not restrict the class. |
| left side: u_tilde a = 0 and u_tilde b = 0 | source | u = 0 on the boundary of I. |
| right side: C^1 functions with tsupport in Ioo a b and the two Tendsto statements for eLpNorm | source | Membership in the closure of C^1_c(I) in W^{1,p}(I). |

## Constants and witnesses

No constants. The sequence is a witness depending on u, g, a, b, p, as in the source.

## Traps

- Junk values: interval integrals are of integrable functions (p >= 1 on a bounded interval; compactly supported C^1 test); `deriv` of a C^1 function is genuine; eLpNorm of differences with p < infinity is a genuine p-norm; u_tilde a, u_tilde b are values of a function continuous on the closed interval. None.
- Vacuity: satisfiable; u = 1 gives both sides false, u = 0 gives both true.
- The Statement is true as mathematics for bounded (a, b) (a special case of Theorem 8.12).
- Mathlib restatement: no.

Verdict: PASS

Reasons: all three stepping-stone conditions hold (restriction named in title and Statement, Statement true, Fidelity says the source covers arbitrary open intervals). Finding, not a blocker: the Fidelity section opens "This is Brezis, Theorem 8.12"; it would be cleaner as "a restricted case of Brezis, Theorem 8.12". The book entry for the full theorem (unbounded intervals, with decay at infinity) stays open per the ruling.

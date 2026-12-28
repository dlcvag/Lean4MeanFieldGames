# Fidelity comparison: Interval-Sobolev-Duality-Characterization

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier FAIL was only that the Lean is for a bounded interval (a, b) while Proposition 8.3 is for any open interval, with no ruling. Under the ruling of 22 November that is allowed if the title or Statement names it, the Statement is true, and the Fidelity section says the source is more general. The title and Statement name the bounded interval, and the Fidelity section says that Brezis states Proposition 8.3 on any open interval and that the Lean restricts to a bounded one and states the equivalence with both sharp norm bounds. The earlier objection no longer stands.

## Source premises, reconstructed before reading the Lean

Source read today: Brezis (2011), Proposition 8.3 and its proof, printed p. 206 (PDF 221, text layer; PDF = printed + 15). Standing: I an open interval, possibly unbounded; W^{1,p}(I) via C_c^1(I) tests. Proposition 8.3: u in L^p(I) with 1 < p ≤ infinity; equivalent are (i) u is in W^{1,p}(I); (ii) there is C with abs of the integral of u φ' at most C times the L^{p'} norm of φ for all φ in C_c^1(I). Furthermore C = norm of u' in L^p works in (ii). Proof of (ii) implies (i): the functional φ ↦ integral of u φ' is defined on a dense subspace of L^{p'} (p' < infinity, also when p = infinity) and bounded for the L^{p'} norm, extends to L^{p'}, and the Riesz representation theorem gives g in L^p representing it; its norm is the norm of the functional, at most C.

## Statement and Lean

The Statement: a < b, p and q Hölder conjugate with 1 < p, u in L^p(a, b); (1) a weak derivative g in L^p exists iff some C ≥ 0 satisfies the duality bound; (2) for any weak derivative g the bound holds with C = norm of g in L^p; (3) for any C ≥ 0 satisfying the bound there is a weak derivative g with norm at most C. The Lean `interval_sobolev_duality_characterization`: `hab`, `hp : 1 < p`, `[HolderConjugate p q]`, `hu : MemLp u p (volume.restrict (Ioo a b))`, a three-part conjunction with `(eLpNorm φ q (volume.restrict (Ioo a b))).toReal`, `eLpNorm g p … ≤ ofReal C`, and the weak identities against `ContDiff ℝ 1 φ`, `HasCompactSupport φ`, `tsupport φ ⊆ Ioo a b`.

Truth: the forward direction is Hölder on the bounded interval. The converse is the printed proof: Hahn-Banach (or extension by continuity) and Riesz in L^q with q < infinity, which holds for every p > 1 including p = infinity (q = 1), giving g in L^p of norm at most C, hence (3), and so (1). `toReal` is applied to finite quantities (φ is bounded with compact support; g is in L^p), so no junk.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| a b : ℝ with a < b (a bounded interval) | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): a bounded interval where the source has any open interval; named in title and Statement, disclosed in the Fidelity section. |
| p q, 1 < p, HolderConjugate p q | source | 1 < p ≤ infinity and q = p'; the endpoint p = infinity (q = 1) is included, as printed. |
| hu : MemLp u p on Ioo a b | source | u in L^p(I). |
| Conjunct 1: a weak derivative in L^p exists iff some C ≥ 0 satisfies the duality bound | source | (i) iff (ii); C ≥ 0 is harmless because a bound with negative C forces the functional to vanish. |
| Conjunct 2: the bound holds with C = norm of g | source | "We can take C = norm of u' in L^p" in (ii). |
| Conjunct 3: any admissible C gives a weak derivative g of norm at most C | source | The norm of the Riesz representative equals the norm of the functional, at most C; stated in the proof of (ii) implies (i). |

## Constants and witnesses

C in conjuncts 1 and 3 is existential or universal exactly as in the source; no other constants.

## Traps

- Junk values: none (eLpNorm of a bounded compactly supported φ is finite; integrals are of integrable functions).
- Vacuity: none; satisfiable and not trivial.
- Per the ruling the bounded-interval case does not count as Proposition 8.3 for coverage. The Fidelity section opens with "Source: ... Proposition 8.3" and then says "Differences" plainly, which I accept; "this proves the bounded-interval case of" would be better wording, a finding only.
- Mathlib restatement: no.
- Readability: the Statement defines the weak derivative by the displayed identity and the bound; fine.

Verdict: PASS

Reasons: stepping stone: the bounded-interval restriction is named in the title and Statement; the Statement is true as written (printed proof plus Hölder), with p = infinity included; the Fidelity section says Brezis states the proposition on any open interval; every other conjunct is printed.

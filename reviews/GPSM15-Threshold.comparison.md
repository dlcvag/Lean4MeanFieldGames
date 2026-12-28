# Fidelity audit: GPSM15-Threshold

Auditor: codex (OpenAI), 28 November 2026. No other comparison read.

## Source premises recorded before opening the note or Lean

Source: literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex, Lemma techlemma (2.1), lines 515–539; bibliography key gomesTimeDependentMeanFieldGames2015 checked against the local bibliography and paper registry.

For spatial integer dimension d>2 and subquadratic momentum exponent 1<gamma<2 (the later PDE application restricts gamma further), the source prints the rational number

[-4(gamma-4)^2(gamma-1)gamma^2 + 2d(-4+(gamma-2)gamma)(-4+(gamma-4)(gamma-2)gamma)] / [(d-2)(gamma-4)(gamma-1)gamma(-2(gamma-4)gamma+d(-4+(gamma-2)gamma))].

It asserts an existential exponent alpha_{gamma,d} STRICTLY GREATER than that rational number, for which an auxiliary finite constraint system is feasible whenever alpha<alpha_{gamma,d}. It separately states that the displayed rational number exceeds 2/(d-2). A10 requires 0<alpha<alpha_{gamma,d}. The rational expression must not silently be identified with that existential exponent. This audit concerns a definition of the rational threshold, not the unverified Mathematica feasibility claim. No PDE data H,m,u enter this scalar expression.

## Version and mechanical checks

Current exported fingerprint: `7cc3208aa75577ad0d685b33ba82f2c57f951f0c366d12449015adcf0f5d0b30`. The dispatching tool owns the pre-audit fingerprint; this is an additional read-only snapshot, not a recorded audit. Read the production `Spec/Definitions.lean` and the current exported signatures, including the listed constructors and projections. No challenge is assigned to this definition.

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` ran against an already-current export, without rebuilding or writing the ledger. It emitted no warning for this note and no argument-free Prop warning in these fourteen closures. Its two failures concern stale generated book editions; its five task warnings concern other notes (including GPSM15-Lemma-Parameters and GPSM15-Remark-Threshold), and it reports 388 unnoted upstream declarations globally. These are not mathematical evidence against this definition. No other comparison or seeded-test fixture was read.

## Binder and hypothesis inventory

Each constructor repeats the parameters of its structure and takes exactly the fields listed below. Repeated binders are listed once with their scope. Upstream Mathlib structures are not project-defined bundles.

| Binder or hypothesis | Classification | Source or interpretation |
|---|---|---|
| d : R | ruled | plan.md section 14: concrete real-parameter algebra; the generalization to real d>2 is checked below. |
| gamma : R | source | Subquadratic exponent; source range 1<gamma<2; formal scalar expression is totalized outside it. |

## Comparison and counterexample

The numerator, denominator, signs, powers and parentheses of the Lean body agree term by term with Lemma 2.1. The note correctly distinguishes this rational lower bound from the existential alpha_{gamma,d} strictly above it. The names T(gamma,d) in prose and threshold(d,gamma) in Lean reverse the displayed argument order, but the named variables in the displayed expression identify them unambiguously. No feasibility result has been proved by merely defining this expression.

The real-dimension extension on d>2 is harmless and useful for algebra: put s=4+2gamma-gamma^2. For 1<gamma<2, s>0 and

d s - 2gamma(4-gamma) > 2s - 2gamma(4-gamma) = 4(2-gamma) > 0.

Consequently every denominator factor is nonzero. Direct expansion gives the difference from 2/(d-2) displayed in the Behaviour section, with positive factors. This proof sketch does not use integrality of d, and does not endorse the separate Mathematica existence claim.

However, the **Statement** quantifies over every real d and gamma and displays an ordinary quotient without stating a zero-denominator convention. At d=2 and gamma=3/2 its numerator is 49/4 and its denominator is zero. Lean returns 0, while the printed real quotient is undefined. This is a concrete definedness counterexample to the Statement, not a transcription error in the source range. The Behaviour section discloses the fallback, but plan.md section 7 explicitly requires a convention on which the Statement depends to be stated in the Statement itself; the book omits Behaviour and Fidelity.

## Definition checks

- Body: PASS on the source range; exact rational transcription.
- Carrier/type: FAIL as printed for all real d,gamma without a denominator restriction or totalized-division convention in the Statement. A real scalar carrier itself is appropriate.
- Representative independence: PASS; scalar inputs, no quotient representatives.
- Characterization: PASS for the source's displayed rational lower bound; FAIL for the unrestricted printed expression. It does not characterize alpha_{gamma,d} itself, and the note correctly says so.
- Arbitrary choice/junk values: FAIL in the standalone Statement; division by zero gives the concrete fallback above. No Classical.choose, integral, derivative, or witness selection occurs.

Non-vacuity: d=3, gamma=3/2 is in the nonzero-denominator range. Readability of the polynomial is adequate for an exact source transcription. None of the compact-support, duality, vector-space or L1 weak-compactness traps is involved. This is a definition, not a weak replacement for Lemma 2.1; there are no conclusion constants or witnesses to audit.

Verdict: FAIL — the unrestricted Statement needs its totalized division convention or a nonzero-denominator domain; the formula is otherwise copied faithfully.

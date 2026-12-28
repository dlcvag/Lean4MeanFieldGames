# Fidelity comparison: Interval-Sobolev-Cutoff-Product

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier FAIL was that the Fidelity section described Brezis Lemma 8.3 wrongly and did not say that what is formalized is something else. The Fidelity section now says it is "a project lemma, not printed in this form", the case v = η of Corollary 8.10 on a bounded interval, and describes Lemma 8.3 correctly (I = (0, 1), one specific cutoff, conclusion about the zero extension in W^{1,p}(0, infinity)); the tag `project-lemma` was added. The earlier Fidelity objection no longer stands. Residual findings are below.

## Source premises, reconstructed before reading the Lean

Source read today: Brezis (2011), Lemma 8.3, printed p. 210 (PDF 225, text layer; PDF = printed + 15), and Corollary 8.10, printed p. 215 (PDF 230). Lemma 8.3: I = (0, 1); η in C^1(R) the specific cutoff of Figure 5 (0 ≤ η ≤ 1, η = 1 for x < 1/4, η = 0 for x > 3/4); ũ the zero extension; for u in W^{1,p}(I), ηũ lies in W^{1,p}(0, infinity) and its derivative is η'ũ + ηu'. Corollary 8.10: u, v in W^{1,p}(I), 1 ≤ p ≤ infinity, I any open interval, then uv is in W^{1,p}(I) with (uv)' = u'v + uv'. The statement "for u in W^{1,p}(a, b) and any η in C^1(R), ηu is in W^{1,p}(a, b) with derivative η'u + ηu'" is not printed as Lemma 8.3; it is the case v = η restricted to (a, b) of Corollary 8.10 (η is C^1 on the closed bounded interval, so in W^{1,p}(a, b)), and the computation in the proof of Lemma 8.3 is its first step.

## Statement and Lean

The Statement: (a, b) bounded with a < b, p in [1, infinity], u, g in L^p(a, b) a weak-derivative pair against C_c^1 tests supported in (a, b), η in C^1(R); then ηu and η'u + ηg are in L^p(a, b) and the weak identity holds for ηu with derivative η'u + ηg. The Lean `interval_sobolev_cutoff_product` agrees (`hab`, `hp : 1 ≤ p`, `hu`, `hg`, `hweak`, `hη : ContDiff ℝ 1 η`, three conclusions with `deriv η x`). It is a different statement from Lemma 8.3 and its docstring in the challenge (which says "Lemma 8.3 (Brezis, p. 210) on a bounded interval") still names Lemma 8.3.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| a b : ℝ with a < b | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): project lemma on a bounded interval; no printed statement to restrict. |
| p with 1 ≤ p, infinity allowed | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): true for every p in [1, infinity] by the sketch. |
| hu, hg : MemLp on Ioo a b | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): the pair u, g in L^p. |
| hweak : weak identity against C^1 compactly supported tests in Ioo a b | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): the definition of the weak derivative, with the book's test class. |
| η, hη : ContDiff ℝ 1 η | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): only η in C^1 is needed. |
| Conclusion: ηu and η'u + ηg in L^p | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). |
| Conclusion: weak identity for ηu with derivative η'u + ηg | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). |

## Constants and witnesses

None.

## Proof sketch (the statement has no printed source as formulated)

η and η' are continuous on the compact [a, b], hence bounded, so ηu, η'u and ηg lie in L^p(a, b) for every p in [1, infinity] (a bounded function times an L^p function). Let φ in C_c^1 with support in (a, b). Then ψ = ηφ is C^1 with compact support in (a, b), and ψ' = η'φ + ηφ'. The hypothesis applied to ψ gives the integral of u(η'φ + ηφ') equal to minus the integral of gηφ, so the integral of ηu φ' equals minus the integral of (η'u + ηg) φ. This holds for all bounded (a, b) and all η in C^1(R).

## Traps

- Junk values: none; η and η' are bounded on [a, b], `deriv η` is the true derivative for η in C^1, the integrals are of integrable functions.
- Vacuity: none; any C^1 pair satisfies the hypotheses.
- Findings, not failures: (i) the front matter alias "Brezis Lemma 8.3" repeats the misattribution the Fidelity section corrects and should be removed; (ii) the challenge docstring says "Lemma 8.3 (Brezis, p. 210)" and should say "project lemma, the case v = η of Corollary 8.10" (a docstring change, to be logged as a Spec change if the project requires it); (iii) `sources` lists Brezis for a derived statement; the Fidelity section makes the status plain, so I do not treat it as citing a source for a statement the source does not make.
- Mathlib restatement: no.

Verdict: PASS

Reasons: the Fidelity section now says plainly that the statement is a project lemma, derived from Corollary 8.10 (and from the first step of the proof of Lemma 8.3), describes Lemma 8.3 correctly, the tag `project-lemma` is present, and my proof sketch above shows the statement is true for every p in [1, infinity].

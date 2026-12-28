# Fidelity comparison: Endpoint-Sequence-Spaces-Not-Reflexive

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier FAIL was that the Lean proves non-reflexivity for three of the four spaces of Proposition 11.21, omitting c, with no recorded ruling. The ruling of 22 November now allows a subset of the source's list of cases if the title or Statement names it, the Statement is true, and the Fidelity section says the source states more. The title says "Endpoint Sequence Spaces", the Statement lists exactly l^1, l^infinity and c_0, and the Fidelity section says that Proposition 11.21 also includes the space c and that the Lean covers three. The earlier objection no longer stands.

## Source premises, reconstructed before reading the Lean

Source read today: Brezis (2011), Proposition 11.21, printed p. 360 (PDF 375; PDF = printed + 15; its first lines read in the text layer today, the proof read earlier). Statement: the spaces l^1, l^infinity, c and c_0 are not reflexive; c is the space of convergent real sequences and c_0 those tending to 0, both with the sup norm. Proof: (c_0)' is l^1 (Proposition 11.19) and (l^1)' is l^infinity (11.18), so the canonical injection of c_0 into its bidual is the inclusion of c_0 in l^infinity, not surjective; then Corollary 3.21 gives l^1 and l^infinity; c is not reflexive since otherwise its closed subspace c_0 would be (Proposition 3.20). So the printed claim has four conjuncts.

## Statement and Lean

The Statement: none of l^1(N), l^infinity(N), c_0(N) is reflexive, the canonical embedding into the bidual being not surjective for each. The Lean `endpoint_sequence_spaces_not_reflexive` is the conjunction of `¬ Surjective (NormedSpace.inclusionInDoubleDual ℝ X)` for X = `lp (fun _ : ℕ => ℝ) 1`, `lp (fun _ : ℕ => ℝ) ∞` and `ZeroAtInftyContinuousMap ℕ ℝ`. The last is c_0 (ℕ discrete, cocompact filter equals the cofinite filter, sup norm). The double dual is the strong dual of the strong dual, and surjectivity of the canonical map is the classical definition of reflexivity (the book's J).

## Binder and hypothesis table

The statement has no hypotheses; the rows are the conjuncts.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Conjunct: the canonical map of l^1 into its bidual is not surjective | source | l^1 is not reflexive. |
| Conjunct: the canonical map of l^infinity into its bidual is not surjective | source | l^infinity is not reflexive. |
| Conjunct: the canonical map of c_0 into its bidual is not surjective | source | c_0 is not reflexive. |
| Omission of the fourth printed space c | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): a subset of the source's list of cases, named in the title and Statement and disclosed in the Fidelity section. |

## Constants and witnesses

None; a conjunction of three negative claims.

## Traps

- Truth: the three claims are the printed ones; the Statement is true as written.
- Junk values: none (no integrals, tsum, supremum, finrank or truncated subtraction in the statement).
- Vacuity: none; these are negative claims about concrete Banach spaces. `lp (fun _ => ℝ) ∞` is the bounded sequences with the sup norm, the book's l^infinity.
- Endpoints: there is no exponent endpoint left out; c is not an endpoint but a fourth space. The word "Endpoint" in the title refers to p = 1 and p = infinity.
- Per the ruling this subset does not count as Proposition 11.21 for coverage, and its inventory row stays open until the conjunct for c has a note; the one-line fix is to add `¬ Surjective (inclusionInDoubleDual ℝ c)` for the closed subspace of convergent sequences of l^infinity.
- Mathlib restatement: no.
- Readability: reflexivity is defined in the Statement as non-surjectivity of the canonical embedding; the spaces are standard.

Verdict: PASS

Reasons: stepping stone: the omission of c is named in the Statement and the Fidelity section, which says Proposition 11.21 also includes c; the three stated conjuncts are exactly printed ones and are true.

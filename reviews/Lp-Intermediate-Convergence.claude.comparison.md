# Claude audit of Lp-Intermediate-Convergence

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Audited on `main` at 46e0035d.

Recheck of Claude's objection of 22 November 2026 (`reviews/Lp-Intermediate-Convergence.comparison.md`, named by Claude's record in `reviews/Lp-Intermediate-Convergence.json`). That objection had two reasons: (1) the note was not tagged `project-lemma` and did not say plainly that no source prints it or that it proves less than Brezis's Exercise 4.5.3 (an extra bound on g, one ordering of the exponents); (2) its Fidelity section misdescribed the exercise's exponents as "p < r < q". The Lean and the challenge are unchanged; the note now carries the tag, says "No source prints this statement; it is a project lemma", states the exercise correctly (q on either side of p, r between them, r ≠ q), and says this note proves less in both ways. Both reasons are resolved. One correction to my earlier text: finite `eLpNorm` bounds do not by themselves force a.e. strong measurability in Mathlib; the statement simply has no measurability hypothesis, and is proved (and true, see below) as it stands.

## Premises (source first)

Brezis (2011), Exercise 4.5, part 3, printed p. 119 (read on 22 November 2026, unchanged source): 1 ≤ p < ∞, 1 ≤ q ≤ ∞; f_n ∈ L^p ∩ L^q, f ∈ L^p, f_n → f in L^p, ‖f_n‖_q ≤ C; then f ∈ L^r and f_n → f in L^r for every r between p and q, r ≠ q. Brezis's q is this note's r and his r is this note's q. No source prints the note's form, which assumes a bound on the limit and only the ordering p ≤ q < r.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `α`, `MeasurableSpace α`, `μ` any measure; `E` a normed abelian group | ruled (plan.md section 14: any measure and any normed group in place of σ-finite real-valued functions; own proof sketch below) |
| `p q r C : ENNReal`, `hC : C ≠ ⊤` | typing (exponents and a finite constant) |
| `hp : 1 ≤ p` | source (1 ≤ p in the exercise; with `hpq` and `hqr` it forces p < ∞) |
| `hpq : p ≤ q`, `hqr : q < r` | ruled (plan.md section 7, "Restricted statements and project lemmas", owner's decision of 22 November 2026: a project lemma proving less than the exercise; the omitted ordering is named in the Fidelity section) |
| `hconv : eLpNorm (f n - g) p μ → 0` | source (f_n → f in L^p) |
| `hf : ∀ n, eLpNorm (f n) r μ ≤ C` | source (the bound on f_n) |
| `hg : eLpNorm g r μ ≤ C` | ruled (plan.md section 7, "Restricted statements and project lemmas", owner's decision of 22 November 2026: the assumed bound on the limit, which the exercise derives, is named in the Fidelity section) |
| conclusion: `eLpNorm (f n - g) q μ → 0` | source (f_n → f in L^r, Brezis's letters) |

## Proof sketch (statement and generalization)

Put h_n = f_n - g; ‖h_n‖_r ≤ ‖f_n‖_r + ‖g‖_r ≤ 2C by the triangle inequality for `eLpNorm` (r ≥ 1). For q = p the claim is the hypothesis. For p < q < r < ∞ write 1/q = θ/p + (1 - θ)/r with θ ∈ (0, 1); Hölder gives ‖h_n‖_q ≤ ‖h_n‖_p^θ ‖h_n‖_r^{1-θ} ≤ ‖h_n‖_p^θ (2C)^{1-θ} → 0. For r = ∞, ‖h_n‖_q^q ≤ ‖h_n‖_∞^{q-p} ‖h_n‖_p^p. Only the norm of E and Hölder on an arbitrary measure space enter, so no σ-finiteness and no scalar structure are needed. This is the sibling note Lp-Intermediate-Convergence-Sub applied to h_n.

## Challenge

`Challenges/AnalysisBase/Lp/IntermediateConvergence.lean` states `tendsto_eLpNorm_of_tendsto_eLpNorm_of_le` with exactly the Lean's binders and conclusion.

## Vacuity, junk values, traps

Satisfiable (f_n = g with finite L^r norm). `eLpNorm` is total, with no zero fallback that could make the conclusion trivial: if the L^p convergence holds, the L^q conclusion has content. No zero-argument `Prop` in the closure. Not presented as the exercise: the note says it proves less.

Verdict: PASS

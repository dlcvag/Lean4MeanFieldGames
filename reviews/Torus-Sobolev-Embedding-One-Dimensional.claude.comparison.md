# Claude audit of Torus-Sobolev-Embedding-One-Dimensional

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Audited on `main` at 46e0035d.

Recheck of Claude's objection of 22 November 2026 (`reviews/Torus-Sobolev-Embedding-One-Dimensional.comparison.md`, named by Claude's record in `reviews/Torus-Sobolev-Embedding-One-Dimensional.json`). Its reasons: (1) the constant may depend on p while Brezis's Theorem 8.8 constant does not, and the note did not say so; (2) the torus form is not printed, and the note was neither tagged `project-lemma` nor plain about it. The Lean and the challenge are unchanged (the quantifier order is still "for every p there is C"); the note now carries the tag `project-lemma`, says "No source prints the torus statement; it is a project lemma, derived from Theorem 8.8", and says plainly that its constant may depend on p, unlike Brezis's, and that it proves only the p-dependent form. That is the second fix my objection offered. Both reasons are resolved.

## Premises (source first)

Brezis (2011), Theorem 8.8, printed pp. 212-213 (read on 22 November 2026, unchanged source): there is a constant C, depending only on |I| ≤ ∞, such that ‖u‖_{L^∞(I)} ≤ C ‖u‖_{W^{1,p}(I)} for every u ∈ W^{1,p}(I) and every 1 ≤ p ≤ ∞; C is chosen before p. No torus statement is printed.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `p : ENNReal`, `Fact (1 ≤ p)`, bound before the existential C | ruled (plan.md section 7, "Restricted statements and project lemmas", owner's decision of 22 November 2026: a project lemma proving less than Theorem 8.8, a p-dependent constant; said plainly in the Fidelity section, and the Statement's order "Let 1 ≤ p ≤ ∞. There exists C" shows it) |
| range 1 ≤ p ≤ ∞ | source (the full range, p = ∞ included) |
| `∃ C, 0 < C` | source |
| `∀ u : W1p 1 p` | source (u ∈ W^{1,p}(T^1)) |
| `MemLp (value u) ⊤ (torusMeasure 1)` | source (u ∈ L^∞) |
| `eLpNorm (value u) ⊤ ≤ ofReal C * ofReal ‖u‖` | source (the inequality, with the max graph norm of Torus-Sobolev-Space) |

## Proof sketch

For smooth periodic φ on the probability space T^1 with mean m, |φ(x) - m| ≤ ∫ |φ'|, so ‖φ‖_∞ ≤ ‖φ‖_1 + ‖φ'‖_1 ≤ 2 ‖φ‖_{W^{1,1}} ≤ 2 ‖φ‖_{W^{1,p}} by Hölder on a probability space; extend by density. So the statement is true (even with C = 2 uniformly, which the Lean does not claim).

## Challenge

`Challenges/AnalysisBase/Sobolev/TorusSobolevEmbedding.lean` states `torus_sobolev_embedding_dim_one` with the Lean's binders and conclusion.

## Vacuity, junk values, traps

`MemLp` is asserted, so the essential supremum is genuine. No hypotheses beyond 1 ≤ p. No zero-argument `Prop` in the closure. A wording remark that does not change the verdict: "Why it matters" says "uniform essential boundedness ... across all exponents", which could be misread as a constant uniform in p; the Statement and the Fidelity section are precise, and they govern.

Verdict: PASS

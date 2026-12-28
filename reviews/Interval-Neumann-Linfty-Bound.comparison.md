# Fidelity comparison: Interval-Neumann-Linfty-Bound

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source read: Brezis 2011, Proposition 8.21 and Corollary 8.20, printed p. 230 (PDF p. 245). For I=(0,1), f∈L2 and the H2 solution of −u″+u=f with u′(0)=u′(1)=0, inf f≤u(x)≤sup f for every x∈[0,1]. The proof uses ∫u′v′+∫uv=∫fv for all v∈H1 and tests truncations. Corollary 8.20 prints the sign and L∞ consequences for Dirichlet data, not separately for Neumann data. The requested Neumann consequences are project lemmas: nonnegative/nonpositive f gives the same sign for u, and a bounded f gives ||u||∞≤||f||∞. Any inline weak formulation must quantify over all H1 tests, and its integrals must be legitimate L1 products.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| u | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| u' | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| f | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hu_cont | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hu | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hu' | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hf | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hu_weak | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hu_sol | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| φ in hu_weak | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| ContDiff φ in hu_weak | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| HasCompactSupport φ in hu_weak | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| tsupport φ ⊆ (0,1) in hu_weak | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| v in hu_sol | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| v' in hu_sol | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| ContinuousOn v | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| MemLp v 2 | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| MemLp v' 2 | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| weak-derivative premise for v,v′ | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| φ in that premise | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| ContDiff φ in that premise | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| HasCompactSupport φ in that premise | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| tsupport φ ⊆ (0,1) in that premise | ruled | Plan.md section 7: explicit Neumann project lemma derived from the checked Brezis context.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| M | ruled | Plan.md section 7: project-lemma conclusion and conditional data.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| AE absolute bound on f | ruled | Plan.md section 7: project-lemma conclusion and conditional data.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| MemLp f ∞ in second implication | ruled | Plan.md section 7: project-lemma conclusion and conditional data.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| x | ruled | Plan.md section 7: project-lemma conclusion and conditional data.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| x∈[0,1] | ruled | Plan.md section 7: project-lemma conclusion and conditional data.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |

## Comparison and checks

Verdict: PASS

The production and challenge signatures match the detailed Statement. Fidelity correctly identifies the Neumann consequences as unprinted project lemmas and cites the printed Neumann maximum principle as background. Independent proof: test the weak equation with the negative part for the sign bound, and with (u−M)⁺ and (−u−M)⁺ for the absolute bound. The weak chain rule gives admissible H1 tests; their continuous representatives satisfy hu_sol. The resulting sums of nonnegative square integrals vanish, giving the AE bounds; continuity extends them to every point of [0,1], including both endpoints. No Dirichlet trace restriction is imposed on v, so the variational identity represents homogeneous Neumann data. The inner tests have both compact support and tsupport⊆(0,1), avoiding the support trap. All products in hu_sol are L2×L2 and hence L1. Interval integrals differ from restricted-(0,1) integrals only on null endpoints. No project-defined bundles occur. In the L∞ conclusion, MemLp f ∞ makes eLpNorm finite before toReal is used; the coefficient is exactly 1 with no dependence on f or a chosen representative. For M<0 the absolute-bound premise is impossible on this positive-measure interval, as expected. Constant u=f=c,u′=0 is a nonvacuous example. Coherence printed no warning or failure for this note.

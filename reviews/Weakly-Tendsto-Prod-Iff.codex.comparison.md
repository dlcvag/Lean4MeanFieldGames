# Fidelity comparison: Weakly-Tendsto-Prod-Iff

Auditor: codex. Date: 2026-12-04.

## Premises reconstructed before reading Lean

No printed source is claimed: the citation/Fidelity metadata identifies a project lemma. Independent intended premises, before opening Lean: X and Y are arbitrary real normed spaces, u is any sequence in X times Y, and x any pair. Weak convergence of u to x is equivalent to weak convergence of both coordinate sequences to their respective limits. The product has its usual sup norm; completeness is unnecessary. Compose with the projections in one direction; write a functional as phi(a,b)=phi(a,0)+phi(0,b) in the other.

The source reconstruction above was written before opening the note Statement, production Lean, or challenge. Only citation and Fidelity metadata was consulted to locate the sources. No other comparison was read.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| Universe `u_1` | typing |
| Universe `u_2` | typing |
| `X : Type u_1` | ruled (plan.md section 7, project-lemma ruling) |
| `Y : Type u_2` | ruled (plan.md section 7, project-lemma ruling) |
| `NormedAddCommGroup X` | ruled (plan.md section 7, project-lemma ruling) |
| `NormedSpace ℝ X` | ruled (plan.md section 7, project-lemma ruling) |
| `NormedAddCommGroup Y` | ruled (plan.md section 7, project-lemma ruling) |
| `NormedSpace ℝ Y` | ruled (plan.md section 7, project-lemma ruling) |
| `u : ℕ → X × Y` | ruled (plan.md section 7, project-lemma ruling) |
| `z : X × Y` | ruled (plan.md section 7, project-lemma ruling) |
| `f : StrongDual ℝ (X × Y)` on the left | ruled (plan.md section 7, project-lemma ruling) |
| `fx : StrongDual ℝ X` in the first right conjunct | ruled (plan.md section 7, project-lemma ruling) |
| `fy : StrongDual ℝ Y` in the second right conjunct | ruled (plan.md section 7, project-lemma ruling) |
| `n : ℕ` in all three sequences | typing |

## Source, note, and Lean comparison

Verdict: PASS

This is accurately labeled a project lemma with no printed source. The Statement and `weakly_tendsto_prod_iff` in `lean/AnalysisBase/FunctionalAnalysis/WeakProduct.lean` agree in both directions, use the same given sequence and limit, and quantify over ALL continuous real linear functionals. The right side is a conjunction, not a disjunction or a claim about a selected pair of test functionals. The independent challenge in `Challenges/AnalysisBase/FunctionalAnalysis/WeakProduct.lean` agrees, including at the exported statement level.

Independent proof: for the forward direction, compose a coordinate functional with the bounded projection. Conversely, for any bounded functional f on X×Y set fx(a)=f(a,0) and fy(b)=f(0,b). Both are bounded, and linearity gives f(a,b)=fx(a)+fy(b). Add the two scalar convergence statements. This proof applies without completeness or separability and justifies the normed-space generality under plan.md section 14. The standard sup product norm makes both projections and injections bounded.

The upstream `StrongDual` is exactly the continuous dual, not a selected subdual. Product `.1` and `.2` denote the intended coordinates, and `Tendsto ... atTop (nhds ...)` is ordinary sequential scalar convergence. There is no project-defined bundle or predicate in the statement closure. None of the hypotheses hides reflexivity, a pre-existing weak limit, or a theorem-valued zero-argument proposition.

There are no existential conclusions or output constants; the same z works on both sides. Nonvacuity follows from any constant sequence in ℝ×ℝ. A zero factor is also harmless: its dual is zero and its coordinate condition is automatic. This does not make the nonzero factor's condition automatic. The ℕ filter is nontrivial. The equivalence does not assert existence of weakly convergent subsequences from mere boundedness.

No integration, differentiation, division, quotient representatives, or arbitrary-choice fallback occurs. In particular it makes no L∞ duality or L¹ compactness claim, and no compact-support issue arises. The target is the whole announced equivalence. The level of abstraction directly serves paired fields and constraints, and every binder has ordinary normed-space language.

## Mechanical checks and audit scope

Ran the implementation of `mfg.py coherence` with writes disabled and a guard refusing any stale-export rebuild. The export was current. There are no coherence warnings or failures for this statement, including no argument-free project `Prop` in its definition closure. Coherence's sole global failure was an out-of-date built book edition; this does not concern this statement. Inspected the actual statement and its local definition closure, not just the displayed status. No new build, audit record, approval, review command, or git write was performed. No other system's comparison or seeded-test fixture was read. The comparison is a fidelity judgment, not a new kernel-replay receipt.

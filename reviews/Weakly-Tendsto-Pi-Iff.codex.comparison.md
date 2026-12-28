# Fidelity comparison: Weakly-Tendsto-Pi-Iff

Auditor: codex. Date: 2026-12-04.

## Premises reconstructed before reading Lean

No printed source is claimed: the citation/Fidelity metadata identifies a project lemma. Independent intended premises, before opening Lean: I is a finite index set; each X_i is a real normed space; u is any sequence in their product, and x any point of the product. Weak convergence of u to x is equivalent to weak convergence of u_i to x_i for every i. The product has its finite sup norm. No completeness, nonempty index set, or uniform bound is required. Coordinate projections give one implication; a bounded linear functional on a finite product is the sum of its restrictions to the coordinate injections, giving the converse.

The source reconstruction above was written before opening the note Statement, production Lean, or challenge. Only citation and Fidelity metadata was consulted to locate the sources. No other comparison was read.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| Universe `u_1` | typing |
| Universe `u_2` | typing |
| `ι : Type u_1` | ruled (plan.md section 7, project-lemma ruling) |
| `Fintype ι` | ruled (plan.md section 7, project-lemma ruling) |
| `X : ι → Type u_2` | ruled (plan.md section 7, project-lemma ruling) |
| `∀ i, NormedAddCommGroup (X i)` | ruled (plan.md section 7, project-lemma ruling) |
| `∀ i, NormedSpace ℝ (X i)` | ruled (plan.md section 7, project-lemma ruling) |
| `i : ι` indexing the typeclass families | typing |
| `u : ℕ → ∀ i, X i` | ruled (plan.md section 7, project-lemma ruling) |
| `z : ∀ i, X i` | ruled (plan.md section 7, project-lemma ruling) |
| `f : StrongDual ℝ (∀ i, X i)` on the left | ruled (plan.md section 7, project-lemma ruling) |
| `i : ι` universally quantified on the right | ruled (plan.md section 7, project-lemma ruling) |
| `fi : StrongDual ℝ (X i)` on the right | ruled (plan.md section 7, project-lemma ruling) |
| `n : ℕ` in the tested sequences | typing |

## Source, note, and Lean comparison

Verdict: PASS

The note states its finite-family scope explicitly and identifies itself as a project lemma. `weakly_tendsto_pi_iff` in `lean/AnalysisBase/FunctionalAnalysis/WeakProduct.lean` and its independent challenge in `Challenges/AnalysisBase/FunctionalAnalysis/WeakProduct.lean` express exactly the note's two universally quantified conditions. Their current exported statement values agree. The right side is for every coordinate and every functional on that coordinate; no coordinate or functional is fixed prematurely.

Independent proof: bounded coordinate projections give the forward direction. For the reverse direction, let j_i be the bounded injection into coordinate i. Every v in the finite product is the finite sum of j_i(v_i), so every continuous linear functional F satisfies F(v)=Σ_i(F∘j_i)(v_i). A finite sum of convergent scalar sequences converges to the corresponding sum. This is valid for arbitrary real normed spaces, without completeness, and supports plan.md section 14's functional-analysis setting. It also explains why finiteness is substantive, not an unexplained convenience restriction.

The product carries the finite sup norm. `Fintype` supplies all indices, not a selected finite subset; the conclusion is independent of an enumeration. `StrongDual` means all continuous linear functionals. There is no project-defined structure or bundle in the statement closure and hence no project-specific fields to unpack. The universal typeclass families assert the same normed-space structure for each coordinate as the prose.

No witnesses or constants are returned. The same given z occurs in every limit. For ι=Fin 2 and X_i=ℝ, constant or norm-convergent sequences give nonvacuous examples. For the empty index type the product is a singleton with only the zero functional; both sides are true for the correct reason. Singleton index types reduce to the original space. No nonempty assumption is needed and no false infinite-product claim is made.

There are no integrals, derivatives, quotient representatives, or divisions, and no arbitrary-choice value enters the assertion. `atTop` on ℕ is nontrivial. The theorem is the announced equivalence, with no compactness or subsequence conclusion substituted for it. The compact-support, L∞-duality, and L¹ weak-subsequence traps are inapplicable. The finite-family abstraction has the stated use for tuples of weak derivatives.

## Mechanical checks and audit scope

Ran the implementation of `mfg.py coherence` with writes disabled and a guard refusing any stale-export rebuild. The export was current. There are no coherence warnings or failures for this statement, including no argument-free project `Prop` in its definition closure. Coherence's sole global failure was an out-of-date built book edition; this does not concern this statement. Inspected the actual statement and its local definition closure, not just the displayed status. No new build, audit record, approval, review command, or git write was performed. No other system's comparison or seeded-test fixture was read. The comparison is a fidelity judgment, not a new kernel-replay receipt.

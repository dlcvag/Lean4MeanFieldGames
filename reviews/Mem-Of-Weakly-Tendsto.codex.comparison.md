# Fidelity comparison: Mem-Of-Weakly-Tendsto

Auditor: codex. Date: 2026-12-04.

## Premises reconstructed before reading Lean

No printed source is claimed: the citation/Fidelity metadata explicitly identifies a project lemma. Independent intended premises, before opening Lean: E is an arbitrary real normed space, C a norm-closed convex subset, (u_n) any sequence wholly in C, and x any point of E. Assume every bounded real linear functional sends u_n to a scalar sequence converging to its value at x. Then x belongs to C. No completeness, boundedness of C, or interior assumption is needed. Hahn–Banach separation of a point from a closed convex set proves this. Classification of the project-lemma binders below will refer to the permission in plan.md section 7, Restricted statements and project lemmas.

The source reconstruction above was written before opening the note Statement, production Lean, or challenge. Only citation and Fidelity metadata was consulted to locate the sources. No other comparison was read.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| Universe `u_1` | typing |
| `E : Type u_1` | ruled (plan.md section 7, project-lemma ruling) |
| `NormedAddCommGroup E` | ruled (plan.md section 7, project-lemma ruling) |
| `NormedSpace ℝ E` | ruled (plan.md section 7, project-lemma ruling) |
| `K : Set E` | ruled (plan.md section 7, project-lemma ruling) |
| `hK : Convex ℝ K` | ruled (plan.md section 7, project-lemma ruling) |
| `hK_closed : IsClosed K` in the norm topology | ruled (plan.md section 7, project-lemma ruling) |
| `u : ℕ → E` | ruled (plan.md section 7, project-lemma ruling) |
| `hu : ∀ n, u n ∈ K` | ruled (plan.md section 7, project-lemma ruling) |
| `n : ℕ` in `hu` and the convergent sequences | typing |
| `x : E` | ruled (plan.md section 7, project-lemma ruling) |
| `hweak`: convergence tested by every bounded linear functional | ruled (plan.md section 7, project-lemma ruling) |
| `f : StrongDual ℝ E` universally quantified in `hweak` | ruled (plan.md section 7, project-lemma ruling) |

## Source, note, and Lean comparison

Verdict: PASS

The note expressly identifies a project lemma and makes no unsupported claim to reproduce a printed theorem. Its Statement has exactly the real normed-space, closedness, convexity, sequence-membership, and weak-convergence assumptions of `mem_of_weakly_tendsto` in `lean/AnalysisBase/FunctionalAnalysis/WeakProduct.lean`. The independent challenge in `Challenges/AnalysisBase/FunctionalAnalysis/WeakProduct.lean` has the same binders and conclusion; the current exported statement values are equal. The table's ruled entries are the declared scope of this permitted project lemma, not assumptions attributed to a nonexistent source.

Independent proof: if x were outside K, real Hahn–Banach strict separation of a point from a nonempty norm-closed convex set would provide a continuous linear functional f and a real c with f(y) ≤ c < f(x) for every y in K. Nonemptiness follows from u(0) ∈ K. Then f(u_n) ≤ c for every n contradicts f(u_n) → f(x). This proof requires neither completeness nor weak compactness. Equivalently, norm closure of the convex hull of every tail contains x. This establishes the general normed-space setting allowed by plan.md section 14.

`StrongDual ℝ E` is the upstream continuous linear dual; “Strong” refers to its own topology and does not change which test functionals are quantified. `Convex ℝ K` is real segment convexity; `IsClosed` uses the given norm topology. No project structure or bundle occurs in the statement's closure, and no hidden field assumes the desired conclusion. `atTop` on ℕ is nontrivial, so convergence is not through the bottom filter.

The conclusion has no new witnesses or constants: it concerns the same given x and K. The statement is nonvacuous, for example E=ℝ, K=[0,∞), u_n=1/(n+1), x=0. K=E and constant sequences provide simpler examples. An empty K admits no such sequence, appropriately. Completeness and boundedness of K are not silently inserted. Without convexity the unit sphere in an infinite-dimensional Hilbert space contains an orthonormal weakly-null sequence but not its limit; this confirms the intended role of convexity.

No integral, derivative, quotient representative, inverse, or chosen fallback is involved. All definitions have their standard mathematical meaning; no arbitrary choice affects the proposition. The result is the full stated sequential closure assertion, not a substituted compactness lemma. Compact support, scalar L∞ duality, vector integration, and the L¹ subsequence trap do not enter. Its abstract setting serves the stated closed constraint-set application and remains readable.

## Mechanical checks and audit scope

Ran the implementation of `mfg.py coherence` with writes disabled and a guard refusing any stale-export rebuild. The export was current. There are no coherence warnings or failures for this statement, including no argument-free project `Prop` in its definition closure. Coherence's sole global failure was an out-of-date built book edition; this does not concern this statement. Inspected the actual statement and its local definition closure, not just the displayed status. No new build, audit record, approval, review command, or git write was performed. No other system's comparison or seeded-test fixture was read. The comparison is a fidelity judgment, not a new kernel-replay receipt.

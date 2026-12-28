# Fidelity comparison: Weak-VI-On-TestSet-Of-Regularized-Weak-VI

Auditor: codex. Date: 2026-11-29.

## Source premises and quantifiers — recorded before reading Lean

Citation metadata has sources: []; there is no printed source to reconstruct. Before opening Lean, the mathematical benchmark is the elementary stability of variational inequalities under weak convergence and a vanishing scalar regularization. Fix a real normed space, continuous linear dual functionals A(v),B(v), a weakly convergent sequence u_n⇀u0 and ε_n→0. For each fixed test v, weak convergence controls evaluation at u_n; its scalar evaluations are bounded, so ε_n B(v)(v−u_n)→0. A strong VI can be converted to this fixed-test form if the operators are monotone and ε_n≥0. Membership of u0 in a constraint set requires a weakly closed set containing all u_n; norm-closed convex sets suffice. No compactness theorem or extraction of a subsequence is part of this benchmark. The plan.md §7 project-lemma ruling requires a transparent no-source declaration and an independent proof sketch; binders will be assessed against that rule, not attributed to an invented source.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| X : Type* | typing | Carrier of the normed space; universe is bookkeeping. |
| [NormedAddCommGroup X] | ruled | plan.md §7 project-lemma decision of 22 November 2026 and section 14: real normed-space setting, verified below. |
| [NormedSpace ℝ X] | ruled | Same plan.md §7 decision and section 14: real linear structure for the dual and weak convergence. |
| K : Set X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Constraint set. |
| D : Set X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Independent test set; no inclusion assumed. |
| hK : Convex ℝ K | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Needed for weak closedness. |
| hK_closed : IsClosed K | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Norm closedness, used with convexity. |
| A : X→StrongDual ℝ X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Fixed dual-valued map. |
| B : X→StrongDual ℝ X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Fixed dual-valued perturbation. |
| ε : ℕ→ℝ | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Real sequence with unrestricted signs. |
| hε | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. ε_n→0. |
| u : ℕ→X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Approximate solutions. |
| hu | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Each u_n∈K. |
| n in hu | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every natural index. |
| u₀ : X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Given weak limit. |
| hweak | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Weak convergence against every dual functional. |
| f in hweak | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Arbitrary continuous linear functional. |
| n in limit expressions | typing | Natural index. |
| hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Regularized weak VI against D. |
| n in hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every natural index. |
| v in hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every test vector. |
| v∈D in hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Test membership only. |
| v in the conclusion | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every test vector. |
| v∈D in the conclusion | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Same independent set D. |

## Independent proof and statement comparison

A norm-closed convex subset of a real normed space is weakly closed: if u₀ were outside K, continuous linear separation would give a functional whose value at u₀ is strictly separated from its values on K, contradicting convergence of that functional on u_n∈K. No completeness is required for this separation fact. Thus u₀∈K. Alternatively, Mazur convex combinations of tails converge in norm and lie in K, matching the implementation’s route. For each v∈D, weak convergence of the A(v) and B(v) pairings and ε_n→0 give the limiting inequality exactly as in the scalar proof for the separate weak-VI lemma. Neither part needs D⊆K.

The note, challenge and implementation have the same conjunction: membership in K and all weak tests in D. Convexity and closedness are genuine, readable conditions, not an embedded assertion of the desired limit. They occur as standard Mathlib predicates, with no project-defined bundle.

Nonvacuity: X=ℝ,K={0},D={1},A(v)(w)=vw,B=0,u_n=u₀=0,ε_n=1/(n+1). The test set is not contained in K, and the inequality is 1≥0. This verifies the advertised independent-test-set use rather than only an empty-set instance.
## Provenance, definitions, readability and traps

This is explicitly tagged `project-lemma`, has sources: [], and says no source prints it. The plan.md §7 decision therefore applies; no printed theorem is being silently weakened. The three declarations in `lean/AnalysisBase/Monotone/VanishingRegularization.lean` agree with their signatures in `Challenges/AnalysisBase/Monotone/VanishingRegularization.lean`, accounting for the implementation’s section variables X and its two instances. `StrongDual ℝ X` means continuous real linear functionals, not an identification with any L¹ space. The normed-space structure is adequate; neither reflexivity nor completeness is needed for these stated limits. Operators are evaluated at precisely the points stated in the note. No integrals, derivatives, inverse scalars, nullary Prop assumptions or arbitrary witnesses occur. Limits are along the nontrivial filter atTop on ℕ. No bounded L¹ sequence is being asserted to have a weakly convergent subsequence: weak convergence of the given sequence is an explicit premise. No compact-support or vector-target regularity trap occurs.

The conclusions contain no existential constants, subsequences or new limit choices: u₀ is given in the hypotheses and must work against every stated test. Empty test sets correctly yield an empty family of inequalities, but the claims are nonvacuous for nonempty test sets; see the witness below.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` printed no warning for this statement or its project definition closure, including no argument-free `Prop` warning. It exited 1 on two unrelated missing notes (`Box-C1-Poincare-Wirtinger-Top`, `Interval-C1-Poincare-Top`), with five unrelated paper/task status warnings and an aggregate notice of 388 upstream declarations lacking notes. No other comparison or seeded-test fixture was read. This audit did not rebuild Lean or record an audit.

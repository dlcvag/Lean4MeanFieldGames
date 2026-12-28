# Fidelity comparison: Weak-VI-Of-Regularized-Strong-VI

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
| K : Set X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Constraint and test set, not assumed closed or convex. |
| A : X→StrongDual ℝ X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. First operator. |
| B : X→StrongDual ℝ X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Regularizing operator. |
| hA : IsMonotoneOperator K A | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Monotonicity on K. |
| hB : IsMonotoneOperator K B | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Monotonicity on K. |
| ε : ℕ→ℝ | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Scalar sequence. |
| hε_nonneg | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every coefficient is nonnegative, including zero. |
| n in hε_nonneg | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every natural index. |
| hε | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. ε_n→0. |
| u : ℕ→X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Given approximate solutions. |
| hu | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. All approximate solutions lie in K. |
| n in hu | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every natural index. |
| u₀ : X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Given weak limit; membership in K not concluded. |
| hweak | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Scalar weak convergence. |
| f in hweak | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every continuous real linear functional. |
| n in limit expressions | typing | Natural sequence index. |
| hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Strong inequality evaluates A+ε_n B at u_n, not v. |
| n in hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every natural index. |
| v in hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every test vector. |
| v∈K in hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Constraint test membership. |
| v₁ in IsMonotoneOperator for A and B | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. First arbitrary point. |
| v₁∈K in IsMonotoneOperator | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. First membership premise. |
| v₂ in IsMonotoneOperator for A and B | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Second arbitrary point. |
| v₂∈K in IsMonotoneOperator | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Second membership premise. |
| nonnegative pairing in IsMonotoneOperator | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Precisely (A(v₁)−A(v₂))(v₁−v₂)≥0, likewise B; no hidden field. |
| v in the conclusion | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Arbitrary test vector. |
| v∈K in the conclusion | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Only test membership; no assertion u₀∈K. |

## Independent proof and statement comparison

For fixed n, nonnegativity of ε_n makes C_n=A+ε_n B monotone on K. For each v∈K and u_n∈K, monotonicity gives (C_n(v)−C_n(u_n))(v−u_n)≥0. Adding the assumed strong inequality yields C_n(v)(v−u_n)≥0. Now fix v: the A(v) and B(v) evaluations at u_n converge weakly, so the scalar ε_n perturbation tends to zero; passing to the limit yields A(v)(v−u₀)≥0. This is a weak VI only, not a strong VI at u₀, and does not assert u₀∈K. The note explicitly preserves both distinctions.

Read the body of `IsMonotoneOperator` in `lean/AnalysisBase/Spec/Monotone/Basic.lean`: it is exactly the four quantifiers/membership premises and pairing condition in the table, not a structure containing an existence or convergence assumption. All other inputs are unbundled.

Nonvacuity: X=ℝ,K=ℝ,A(v)(w)=vw,B=0,u_n=u₀=0,ε_n=1/(n+1). The strong VI is zero and the resulting weak VI is v²≥0. Closedness or convexity is unnecessary because the target deliberately does not infer membership.
## Provenance, definitions, readability and traps

This is explicitly tagged `project-lemma`, has sources: [], and says no source prints it. The plan.md §7 decision therefore applies; no printed theorem is being silently weakened. The three declarations in `lean/AnalysisBase/Monotone/VanishingRegularization.lean` agree with their signatures in `Challenges/AnalysisBase/Monotone/VanishingRegularization.lean`, accounting for the implementation’s section variables X and its two instances. `StrongDual ℝ X` means continuous real linear functionals, not an identification with any L¹ space. The normed-space structure is adequate; neither reflexivity nor completeness is needed for these stated limits. Operators are evaluated at precisely the points stated in the note. No integrals, derivatives, inverse scalars, nullary Prop assumptions or arbitrary witnesses occur. Limits are along the nontrivial filter atTop on ℕ. No bounded L¹ sequence is being asserted to have a weakly convergent subsequence: weak convergence of the given sequence is an explicit premise. No compact-support or vector-target regularity trap occurs.

The conclusions contain no existential constants, subsequences or new limit choices: u₀ is given in the hypotheses and must work against every stated test. Empty test sets correctly yield an empty family of inequalities, but the claims are nonvacuous for nonempty test sets; see the witness below.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` printed no warning for this statement or its project definition closure, including no argument-free `Prop` warning. It exited 1 on two unrelated missing notes (`Box-C1-Poincare-Wirtinger-Top`, `Interval-C1-Poincare-Top`), with five unrelated paper/task status warnings and an aggregate notice of 388 upstream declarations lacking notes. No other comparison or seeded-test fixture was read. This audit did not rebuild Lean or record an audit.

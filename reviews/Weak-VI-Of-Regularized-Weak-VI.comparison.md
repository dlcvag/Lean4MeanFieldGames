# Fidelity comparison: Weak-VI-Of-Regularized-Weak-VI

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
| D : Set X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Arbitrary test set. |
| A : X→StrongDual ℝ X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Fixed dual-valued map. |
| B : X→StrongDual ℝ X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Fixed dual-valued perturbation. |
| ε : ℕ→ℝ | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Real scalar sequence, signs unrestricted. |
| hε : ε→0 | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Vanishing regularization. |
| u : ℕ→X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Given sequence. |
| u₀ : X | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Given candidate weak limit, not u at index zero. |
| hweak | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Convergence of evaluations by every continuous linear functional. |
| f : StrongDual ℝ X in hweak | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. All continuous dual tests. |
| n in hweak and hε | typing | Sequence index, universally governed by the limit atTop. |
| hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Regularized inequality at each fixed test vector. |
| n in hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every natural index, including zero. |
| v in hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every test vector. |
| v∈D in hvi | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Restricts tests only; does not imply u_n∈D. |
| v in the conclusion | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Every test vector. |
| v∈D in the conclusion | ruled | plan.md §7 project-lemma decision of 22 November 2026; independent proof below. Same test set in the limiting inequality. |

## Independent proof and statement comparison

Fix v∈D. Write a_n=A(v)(v)−A(v)(u_n) and b_n=B(v)(v)−B(v)(u_n). Weak convergence applied to A(v) and B(v) gives a_n→A(v)(v−u₀) and b_n→B(v)(v−u₀). Thus ε_n b_n→0 and a_n+ε_n b_n→A(v)(v−u₀). Each sum is nonnegative, so its limit is nonnegative. This proof works for all real ε_n→0 and requires no continuity or monotonicity of the maps A,B themselves and no membership of u_n or u₀ in D. The note says exactly this, and the implementation and challenge agree.

Nonvacuity: X=ℝ, D=ℝ, A=B=0, u_n=u₀=0 and ε_n=1/(n+1) satisfy the premises for every test. Taking A(v)(w)=vw, B=0 and the same sequence gives the nontrivial inequality v²≥0.
## Provenance, definitions, readability and traps

This is explicitly tagged `project-lemma`, has sources: [], and says no source prints it. The plan.md §7 decision therefore applies; no printed theorem is being silently weakened. The three declarations in `lean/AnalysisBase/Monotone/VanishingRegularization.lean` agree with their signatures in `Challenges/AnalysisBase/Monotone/VanishingRegularization.lean`, accounting for the implementation’s section variables X and its two instances. `StrongDual ℝ X` means continuous real linear functionals, not an identification with any L¹ space. The normed-space structure is adequate; neither reflexivity nor completeness is needed for these stated limits. Operators are evaluated at precisely the points stated in the note. No integrals, derivatives, inverse scalars, nullary Prop assumptions or arbitrary witnesses occur. Limits are along the nontrivial filter atTop on ℕ. No bounded L¹ sequence is being asserted to have a weakly convergent subsequence: weak convergence of the given sequence is an explicit premise. No compact-support or vector-target regularity trap occurs.

The conclusions contain no existential constants, subsequences or new limit choices: u₀ is given in the hypotheses and must work against every stated test. Empty test sets correctly yield an empty family of inequalities, but the claims are nonvacuous for nonempty test sets; see the witness below.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` printed no warning for this statement or its project definition closure, including no argument-free `Prop` warning. It exited 1 on two unrelated missing notes (`Box-C1-Poincare-Wirtinger-Top`, `Interval-C1-Poincare-Top`), with five unrelated paper/task status warnings and an aggregate notice of 388 upstream declarations lacking notes. No other comparison or seeded-test fixture was read. This audit did not rebuild Lean or record an audit.

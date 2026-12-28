# Fidelity comparison: Discrete-Time-Verification-Equality

Auditor: codex (OpenAI), 2026-12-05.

## Source premises and quantifiers

Gomes–Mohr–Souza (2010), published pp. 309–310: d>1 and N>=1 are natural numbers, pi^0 is a probability vector and V^N is arbitrary real terminal data. Each transition matrix has nonnegative rows summing to one. For every k<N, pi_j^(k+1)=sum_i pi_i^k P_ij^k. The backward equation uses a Nash-minimizing matrix and the expected running cost sum_j c_ij(pi,P) P_ij plus the next value. The source's optimization and equilibrium quantifiers are stronger than a fixed-policy algebraic identity. An arbitrary row-cost in the project can represent an already evaluated expected running cost; its theorem need not claim to establish policy optimality. The simplex definition and stochastic matrix convention are printed on p. 309. The source is present in the main checkout, despite several notes' older statement that it is unavailable.

Sources inspected under `literature/`; this worktree has no literature directory. No other auditor comparison was read. Process disclosure: the initial extraction of Fidelity sections also displayed their generated signatures. These source premises were written before opening any Lean source or challenge, but the accidental signature exposure means the strict requested source-before-any-signature sequence was not fully achieved.

These are explicitly tagged project lemmas with empty sources lists, evaluated under plan.md section 7, “Restricted statements and project lemmas”. Contextual source assumptions are not silently imported into the project claim.

## Binder and hypothesis classification

All semantic project-lemma binders below are `ruled` by section 7, not attributed to a printed theorem. The independent proof below justifies that ruling. Universes and coordinate-index plumbing are typing. All displayed project-predicate fields are included; no bundled hypotheses are omitted.

| Binder or hypothesis | Classification |
|---|---|
| universe u; arbitrary state type ι : Type u | typing |
| [Fintype ι]: finitely many real coordinates | ruled (plan.md section 7, Restricted statements and project lemmas) |
| N : ℕ, horizon including zero | ruled (plan.md section 7, Restricted statements and project lemmas) |
| c : ℕ → ι → (ι → ℝ) → ℝ, arbitrary real row-cost | ruled (plan.md section 7, Restricted statements and project lemmas) |
| u : ℕ → ι → ℝ, given value sequence | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m : ℕ → ι → ℝ, given weight sequence | ruled (plan.md section 7, Restricted statements and project lemmas) |
| P : ℕ → ι → ι → ℝ, given matrix sequence | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm_step: m(k+1,j)=sum_i m(k,i) policy(k,i,j) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm_step bound k : ℕ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm_step hypothesis k < N | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm_step bound j : ι | typing |
| hu_eq: u(k,i) = c(k,i,policy row)+sum_j policy(k,i,j)u(k+1,j) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hu_eq bound k : ℕ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hu_eq hypothesis k < N | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hu_eq bound i : ι | typing |

## Source against note; note against Lean; independent proof

The Statement explicitly quantifies arbitrary real matrices and signed weights. The Fidelity section correctly calls this a fixed-policy telescoping lemma, not an optimization theorem, and no source-specific Nash-minimizer assumptions are silently borrowed. I compared the actual theorem and `Challenges/MFG/FiniteState/Verification.lean`: the complete signatures and conclusions coincide (only the proof differs). The challenge imports Mathlib only. Summation over Finset.range N means k=0,...,N-1, exactly as in the note.

Independent proof: let E_k=sum_i m(k,i)u(k,i) and C_k=sum_i m(k,i)c(k,i,P(k,i)). Multiply the backward equality by m(k,i), sum in i, exchange i,j, and substitute the forward equality to obtain E_k=C_k+E_(k+1). Summing these equalities for k<N telescopes to E_0=sum_(k<N) C_k+E_N. Since this is equality, signed weights and arbitrary P are legitimate. N=0 gives E_0=E_0; an empty state type gives 0=0. For any N, P=identity, m constant, c=0 and u constant in time provide witnesses. No integrals, derivatives, divisions or existential constants occur.

The “Why it matters” paragraph is conditional on an optimal feedback and the Bellman lower inequality for every competitor; these two fixed-policy lemmas alone do not establish that condition. For example, with two states and one step, zero terminal cost, initial mass at state 1 and c(row)=row_1, the policy that stays at state 1 has equality at value 1, while moving to state 2 costs 0. Thus equality by itself is not optimality. This is not a counterexample to the stated theorem: its actual Statement and Fidelity expressly have the narrower telescoping scope, permitted by section 7. The source-availability sentence and the challenge's old explanation about definitions outside Spec are stale editorial text.

## Definitions, traps, and mechanical checks

All project predicates used here were unfolded in `lean/MFG/Spec/FiniteState/Basic.lean`; `lean/MFG/FiniteState/Basic.lean` only re-exports them. `ProbSimplex` is exactly coordinatewise nonnegativity AND mass one, `IsMarkovKernel` means every row lies in that simplex, `IsMarkovRateMatrix` means off-diagonal nonnegativity AND zero row sums, `stateDiff φ j i = φ i - φ j`, and `IsKolmogorovSolution` contains exactly an initial condition and a genuine `HasDerivWithinAt` equation. Only the definitions relevant to this statement are expanded in its binder table. There is no hidden equilibrium, uniqueness, positivity of the solution, or desired conclusion in these predicates.

Definition checks for those used: body PASS (the displayed formulas); carrier/type PASS (real vectors on a finite set, real time where applicable); representative independence PASS (ordinary functions, no quotient); characterization PASS (the predicates are precisely the indicated conditions, not one-way sufficient substitutes); arbitrary-choice check PASS (none of these bodies uses a selected witness or a fallback value). Finite-sum indices carry only their ordinary typing binders. No infinite-dimensional duality, vector integration, compact-support, or weak L1 compactness inference occurs. These are concrete finite-state claims, with reusable uses stated in the note.

Ran `python3 tools/mfg.py coherence` without `--write`: 1060 notes, 0 problems. No warning concerns this statement or a nullary Prop in its closure. The five printed warnings concern open tasks for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; they are unrelated. The count of 423 unnoted upstream declarations is an aggregate informational message, not a warning of an additional premise here. This was a source/statement/proof-reading audit, not a fresh build or kernel replay.

Verdict: PASS

The explicit mathematical Statement agrees with the Lean theorem and is true under its stated hypotheses as a disclosed project lemma. The independent argument above establishes the claimed scope without importing unstated source premises. Editorial and process limitations are recorded above.

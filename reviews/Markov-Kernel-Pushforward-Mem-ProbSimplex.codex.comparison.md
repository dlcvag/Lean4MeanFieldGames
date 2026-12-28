# Fidelity comparison: Markov-Kernel-Pushforward-Mem-ProbSimplex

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
| P : ι → ι → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hP: IsMarkovKernel P | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hP: ∀ row i, row belongs to ProbSimplex ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hP bound row i : ι | typing |
| hP row nonnegativity field: ∀ i, 0 ≤ weight i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hP row nonnegativity bound i : ι | typing |
| hP row mass field: sum_i weight i = 1 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m : ι → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm: m ∈ ProbSimplex ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm nonnegativity field: ∀ i, 0 ≤ weight i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm nonnegativity bound i : ι | typing |
| hm mass field: sum_i weight i = 1 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| pushforward bound j : ι | typing |
| conclusion pushforward nonnegativity field: ∀ i, 0 ≤ weight i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| conclusion pushforward nonnegativity bound i : ι | typing |
| conclusion pushforward mass field: sum_i weight i = 1 | ruled (plan.md section 7, Restricted statements and project lemmas) |

## Source against note; note against Lean; independent proof

The note says this is a project lemma and its Statement matches `markovKernel_pushforward_mem_probSimplex` exactly. The orientation is row-stochastic: output j equals sum_i m_i P_ij; no transposition error or uniform-measure normalization occurs. I checked the 2010 source's p. 309 forward equation and simplex convention. The note's assertion that this paper is absent is now stale; the available copy supports the contextual description.

Independent proof: each output coordinate is a finite sum of nonnegative products. Its total is sum_i m_i(sum_j P_ij)=sum_i m_i=1. This proves both fields of the conclusion without an unstated assumption. No witness or constant is chosen. A point mass and the identity kernel give an example; the empty type has no admissible m and is properly excluded by hm. There are no integrals, derivatives, divisions, or arbitrary choices. The theorem establishes the full claimed one-step invariant, not a claim of equilibrium or long-time convergence.

## Definitions, traps, and mechanical checks

All project predicates used here were unfolded in `lean/MFG/Spec/FiniteState/Basic.lean`; `lean/MFG/FiniteState/Basic.lean` only re-exports them. `ProbSimplex` is exactly coordinatewise nonnegativity AND mass one, `IsMarkovKernel` means every row lies in that simplex, `IsMarkovRateMatrix` means off-diagonal nonnegativity AND zero row sums, `stateDiff φ j i = φ i - φ j`, and `IsKolmogorovSolution` contains exactly an initial condition and a genuine `HasDerivWithinAt` equation. Only the definitions relevant to this statement are expanded in its binder table. There is no hidden equilibrium, uniqueness, positivity of the solution, or desired conclusion in these predicates.

Definition checks for those used: body PASS (the displayed formulas); carrier/type PASS (real vectors on a finite set, real time where applicable); representative independence PASS (ordinary functions, no quotient); characterization PASS (the predicates are precisely the indicated conditions, not one-way sufficient substitutes); arbitrary-choice check PASS (none of these bodies uses a selected witness or a fallback value). Finite-sum indices carry only their ordinary typing binders. No infinite-dimensional duality, vector integration, compact-support, or weak L1 compactness inference occurs. These are concrete finite-state claims, with reusable uses stated in the note.

Ran `python3 tools/mfg.py coherence` without `--write`: 1060 notes, 0 problems. No warning concerns this statement or a nullary Prop in its closure. The five printed warnings concern open tasks for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; they are unrelated. The count of 423 unnoted upstream declarations is an aggregate informational message, not a warning of an additional premise here. This was a source/statement/proof-reading audit, not a fresh build or kernel replay.

The note's explanation for omitting a challenge is stale: the relevant definitions now live in `Spec/` (their move is logged in `docs/SPEC_CHANGES.md`). This does not change the mathematical contract or add an assumption. No challenge was requested for this theorem. The PASS below concerns the stated project lemma; it does not certify the old location explanation or count this lemma as a printed source theorem.

Verdict: PASS

The explicit mathematical Statement agrees with the Lean theorem and is true under its stated hypotheses as a disclosed project lemma. The independent argument above establishes the claimed scope without importing unstated source premises. Editorial and process limitations are recorded above.

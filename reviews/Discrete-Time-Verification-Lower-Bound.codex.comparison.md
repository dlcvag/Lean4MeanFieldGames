# Fidelity comparison: Discrete-Time-Verification-Lower-Bound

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
| α : ℕ → ι → ι → ℝ, given matrix sequence | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hα: ∀ k<N, IsMarkovKernel (α k) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hα bound k : ℕ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hα hypothesis k < N | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hα(k): ∀ row i, row belongs to ProbSimplex ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hα(k) bound row i : ι | typing |
| hα(k) row nonnegativity field: ∀ i, 0 ≤ weight i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hα(k) row nonnegativity bound i : ι | typing |
| hα(k) row mass field: sum_i weight i = 1 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm₀_nonneg: ∀ i, 0 ≤ m(0,i) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm₀_nonneg bound i : ι | typing |
| hm_step: m(k+1,j)=sum_i m(k,i) policy(k,i,j) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm_step bound k : ℕ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm_step hypothesis k < N | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm_step bound j : ι | typing |
| hu_le: u(k,i) ≤ c(k,i,policy row)+sum_j policy(k,i,j)u(k+1,j) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hu_le bound k : ℕ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hu_le hypothesis k < N | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hu_le bound i : ι | typing |

## Source against note; note against Lean; independent proof

The note's Statement matches `discrete_time_verification_le_cost`, including only initial nonnegativity, no initial normalization, the upper range k<N, and the terminal term at N. The Fidelity section explicitly limits the conclusion to a given policy with its one-step inequality. The 2010 paper is now available and supplies the contextual stochastic convention, but no claim of reproducing its optimization theorem is warranted.

Independent proof: induction using nonnegative matrix entries propagates m(k,i)≥0 through every k≤N. Multiplying each one-step inequality by m(k,i) preserves its direction. The forward equation and a finite sum interchange give E_k≤C_k+E_(k+1), hence telescoping gives E_0≤sum_(k<N) C_k+E_N. Row normalization is part of the declared Markov setting, though positivity alone suffices for this calculation. No hidden all-time positivity premise or cost sign is needed.

N=0 gives equality and the empty state type yields zero sums. Identity kernels, a constant nonnegative vector and c=u=0 give nontrivial consistent data for every N. Conclusion has no witnesses or constants; all sequences are universally quantified and may depend on N. There are no derivative, integral or division fallbacks. The motivation “no admissible control” is valid only when hu_le holds for each competitor with the same u; one fixed-policy hypothesis does not itself provide a global Bellman subsolution. The explicit Statement/Fidelity makes that limitation clear, so this passes as the announced project lemma, not as a full policy-optimization theorem.

## Definitions, traps, and mechanical checks

All project predicates used here were unfolded in `lean/MFG/Spec/FiniteState/Basic.lean`; `lean/MFG/FiniteState/Basic.lean` only re-exports them. `ProbSimplex` is exactly coordinatewise nonnegativity AND mass one, `IsMarkovKernel` means every row lies in that simplex, `IsMarkovRateMatrix` means off-diagonal nonnegativity AND zero row sums, `stateDiff φ j i = φ i - φ j`, and `IsKolmogorovSolution` contains exactly an initial condition and a genuine `HasDerivWithinAt` equation. Only the definitions relevant to this statement are expanded in its binder table. There is no hidden equilibrium, uniqueness, positivity of the solution, or desired conclusion in these predicates.

Definition checks for those used: body PASS (the displayed formulas); carrier/type PASS (real vectors on a finite set, real time where applicable); representative independence PASS (ordinary functions, no quotient); characterization PASS (the predicates are precisely the indicated conditions, not one-way sufficient substitutes); arbitrary-choice check PASS (none of these bodies uses a selected witness or a fallback value). Finite-sum indices carry only their ordinary typing binders. No infinite-dimensional duality, vector integration, compact-support, or weak L1 compactness inference occurs. These are concrete finite-state claims, with reusable uses stated in the note.

Ran `python3 tools/mfg.py coherence` without `--write`: 1060 notes, 0 problems. No warning concerns this statement or a nullary Prop in its closure. The five printed warnings concern open tasks for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; they are unrelated. The count of 423 unnoted upstream declarations is an aggregate informational message, not a warning of an additional premise here. This was a source/statement/proof-reading audit, not a fresh build or kernel replay.

The note's explanation for omitting a challenge is stale: the relevant definitions now live in `Spec/` (their move is logged in `docs/SPEC_CHANGES.md`). This does not change the mathematical contract or add an assumption. No challenge was requested for this theorem. The PASS below concerns the stated project lemma; it does not certify the old location explanation or count this lemma as a printed source theorem.

Verdict: PASS

The explicit mathematical Statement agrees with the Lean theorem and is true under its stated hypotheses as a disclosed project lemma. The independent argument above establishes the claimed scope without importing unstated source premises. Editorial and process limitations are recorded above.

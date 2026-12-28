# Fidelity comparison: Markov-Rate-Matrix-Weak-Generator-Identity

Auditor: codex (OpenAI), 2026-12-05.

## Source premises and quantifiers

Gomes–Mohr–Souza, arXiv:1203.3173v1, Section 2, printed pp. 3–5: fix finitely many states 1,...,d. A probability vector has nonnegative real coordinates summing to one. Given time-dependent rates beta_ij(t), off-diagonal entries are nonnegative and diagonal entries are minus the sum of the other entries of that row. Given an initial probability theta_0, the forward equation is theta_i prime = sum_j theta_j beta_ji on [0,T], with theta(0)=theta_0. Section 2.3 takes T>0. Section 2.4 defines Delta_i phi_j=phi_j-phi_i and the generator as sum_j beta_ij Delta_i phi_j. All state indices are universally quantified; the trajectory is given, not an existential conclusion here. The source calls its evolution simplex-valued; it does not state the general signed-trajectory auxiliary lemmas under review. Costs and equilibrium assumptions are not premises of the forward linear algebra. GPV2016, Section 4.1, pp. 35–36, treats smooth transport/Fokker–Planck solutions on the torus with initial mass one (Prop. 4.1) and nonnegative initial data (Prop. 4.3). Its Prop. 1.2, p. 11, assumes a probability initial measure and a spatially Lipschitz drift and derives the distributional transport equation. Those are analogies, not sources for a finite matrix theorem.

Sources inspected under `literature/`; this worktree has no literature directory. No other auditor comparison was read. Process disclosure: the initial extraction of Fidelity sections also displayed their generated signatures. These source premises were written before opening any Lean source or challenge, but the accidental signature exposure means the strict requested source-before-any-signature sequence was not fully achieved.

These are explicitly tagged project lemmas with empty sources lists, evaluated under plan.md section 7, “Restricted statements and project lemmas”. Contextual source assumptions are not silently imported into the project claim.

## Binder and hypothesis classification

All semantic project-lemma binders below are `ruled` by section 7, not attributed to a printed theorem. The independent proof below justifies that ruling. Universes and coordinate-index plumbing are typing. All displayed project-predicate fields are included; no bundled hypotheses are omitted.

| Binder or hypothesis | Classification |
|---|---|
| universe u; arbitrary state type ι : Type u | typing |
| [Fintype ι]: finitely many real coordinates | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Q : ι → ι → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hQ: IsMarkovRateMatrix Q | ruled (plan.md section 7, Restricted statements and project lemmas) |
| rate predicate nonnegativity field: for each row j and column i, j ≠ i implies 0 ≤ Q(j,i) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| rate nonnegativity bound row j : ι | typing |
| rate nonnegativity bound column i : ι | typing |
| rate nonnegativity condition j ≠ i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| rate predicate row-sum field: for each j, sum_i Q(j,i) = 0 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| row-sum bound row j : ι | typing |
| m : ι → ℝ, arbitrary signed weights | ruled (plan.md section 7, Restricted statements and project lemmas) |
| φ : ι → ℝ, arbitrary test vector | ruled (plan.md section 7, Restricted statements and project lemmas) |
| stateDiff input vector φ | typing |
| stateDiff base state j : ι | typing |
| stateDiff output state i : ι | typing |

## Source against note; note against Lean; independent proof

The source generator has exactly the sign phi_i-phi_j when the base state is j. Its pairing dual is not separately printed; the note correctly labels that dual identity a project lemma. The Statement and `sum_mul_markovRateMatrix_eq_sum_stateDiff` agree, for arbitrary real m and phi, and use the same source/target indices. Off-diagonal positivity is unused in the algebra but is explicitly part of the declared Markov setting; section 7 permits this clearly identified project lemma. There is no mass-one requirement.

Independent proof: expand Q_ji(phi_i-phi_j) and sum in i. The subtracted term is phi_j sum_i Q_ji=0. Multiplying by m_j and interchanging the finite i,j sums gives the left side. This directly verifies truth for every finite type, serving the intended adjoint-pairing use. Q=0, with arbitrary m and phi, witnesses satisfiability. Empty sums yield 0=0. There are no conclusion constants or witnesses, derivatives, integrals, or division. The identity is exactly the announced algebraic generator duality, not a claim to prove Dynkin's stochastic formula. The contextual equation (10) in the preprint, p. 7, requires a time-C1 test and a continuous Markov control; none is secretly used in this static identity.

## Definitions, traps, and mechanical checks

All project predicates used here were unfolded in `lean/MFG/Spec/FiniteState/Basic.lean`; `lean/MFG/FiniteState/Basic.lean` only re-exports them. `ProbSimplex` is exactly coordinatewise nonnegativity AND mass one, `IsMarkovKernel` means every row lies in that simplex, `IsMarkovRateMatrix` means off-diagonal nonnegativity AND zero row sums, `stateDiff φ j i = φ i - φ j`, and `IsKolmogorovSolution` contains exactly an initial condition and a genuine `HasDerivWithinAt` equation. Only the definitions relevant to this statement are expanded in its binder table. There is no hidden equilibrium, uniqueness, positivity of the solution, or desired conclusion in these predicates.

Definition checks for those used: body PASS (the displayed formulas); carrier/type PASS (real vectors on a finite set, real time where applicable); representative independence PASS (ordinary functions, no quotient); characterization PASS (the predicates are precisely the indicated conditions, not one-way sufficient substitutes); arbitrary-choice check PASS (none of these bodies uses a selected witness or a fallback value). Finite-sum indices carry only their ordinary typing binders. No infinite-dimensional duality, vector integration, compact-support, or weak L1 compactness inference occurs. These are concrete finite-state claims, with reusable uses stated in the note.

Ran `python3 tools/mfg.py coherence` without `--write`: 1060 notes, 0 problems. No warning concerns this statement or a nullary Prop in its closure. The five printed warnings concern open tasks for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; they are unrelated. The count of 423 unnoted upstream declarations is an aggregate informational message, not a warning of an additional premise here. This was a source/statement/proof-reading audit, not a fresh build or kernel replay.

The note's explanation for omitting a challenge is stale: the relevant definitions now live in `Spec/` (their move is logged in `docs/SPEC_CHANGES.md`). This does not change the mathematical contract or add an assumption. No challenge was requested for this theorem. The PASS below concerns the stated project lemma; it does not certify the old location explanation or count this lemma as a printed source theorem.

Verdict: PASS

The explicit mathematical Statement agrees with the Lean theorem and is true under its stated hypotheses as a disclosed project lemma. The independent argument above establishes the claimed scope without importing unstated source premises. Editorial and process limitations are recorded above.

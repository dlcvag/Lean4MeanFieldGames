# Fidelity comparison: Kolmogorov-ProbSimplex-Invariance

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
| Q : ℝ → ι → ι → ℝ, arbitrary time-dependent real matrix | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m₀ : ι → ℝ, given initial vector | ruled (plan.md section 7, Restricted statements and project lemmas) |
| T : ℝ, horizon | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m : ℝ → ι → ℝ, given trajectory | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hT (or _hT): 0 ≤ T | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm₀: m₀ ∈ ProbSimplex ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm₀ nonnegativity field: ∀ i, 0 ≤ weight i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm₀ nonnegativity bound i : ι | typing |
| hm₀ mass field: sum_i weight i = 1 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol: IsKolmogorovSolution Q m₀ T m | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.1: m 0 = m₀ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.2: genuine within-interval coordinate derivative equals sum_j m(t,j) Q(t,j,i) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.2 bound time s : ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.2 time hypothesis s ∈ [0,T] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.2 bound coordinate i : ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hQ: ∀ s ∈ [0,T], IsMarkovRateMatrix (Q s) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hQ bound s : ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hQ membership hypothesis s ∈ [0,T] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| rate predicate nonnegativity field: for each row j and column i, j ≠ i implies 0 ≤ Q(j,i) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| rate nonnegativity bound row j : ι | typing |
| rate nonnegativity bound column i : ι | typing |
| rate nonnegativity condition j ≠ i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| rate predicate row-sum field: for each j, sum_i Q(j,i) = 0 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| row-sum bound row j : ι | typing |
| t : ℝ, universally quantified observation time | ruled (plan.md section 7, Restricted statements and project lemmas) |
| ht : t ∈ [0,T] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| conclusion m(t) nonnegativity field: ∀ i, 0 ≤ weight i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| conclusion m(t) nonnegativity bound i : ι | typing |
| conclusion m(t) mass field: sum_i weight i = 1 | ruled (plan.md section 7, Restricted statements and project lemmas) |

## Source against note; note against Lean; independent proof

The preprint describes simplex-valued forward evolution. The note states precisely the invariant for any supplied pointwise differentiable solution and discloses the project proof and weaker regularity setting. It does not claim existence or uniqueness of trajectories. The note's hypotheses and `kolmogorov_mem_probSimplex` match; especially, only m₀, not m(t), is assumed in the simplex.

Independent proof: differentiate the total mass and use the zero row sums to get constant mass one by the mean-value theorem. For positivity use the negative-mass argument below, valid even for discontinuous rates.

Independent proof without a regularity assumption on Q: set g(s)=sum_i min(m_i(s),0). It is continuous. At any s<T it has a right derivative. Write v_i=m_i prime(s), and J={i:m_i(s)<0} union {i:m_i(s)=0 and v_i<0}. The derivative of min(m_i,0) is v_i on J and zero outside, including the correct min(v_i,0) contribution at a zero coordinate. Thus g right-prime=sum_j m_j sum_{i∈J} Q_ji. For j∈J, m_j≤0 and the partial row sum is minus the sum over the complementary off-diagonal entries, hence ≤0. For j outside J, m_j≥0 and every entry into J is off-diagonal and nonnegative. Each product is nonnegative. If g(t)<0 at t>0, put delta=-g(t)/(2t)>0. The closed set of s∈[0,t] with g(s)+delta*s≥0 is nonempty (contains 0), and its last point s₀ is less than t. At s₀ the strictly positive right derivative of g+delta*s forces a later point in that set, a contradiction. Consequently g=0 and all coordinates are nonnegative. This argument needs no continuity, boundedness or integrability of Q.

The two conclusions are exactly the two fields of ProbSimplex. No witnesses or constants are hidden. A fixed point mass, with Q=0 and a constant trajectory, is a nonvacuous example on any nonempty finite state space. Empty state space cannot meet hm₀ (its mass is 0), correctly excluding nonexistent probability distributions. At T=0 the initial condition alone proves the assertion. No junk derivative, integral or division enters the statement. Both mass and positivity are proved, so this is not a weaker invariant.

## Definitions, traps, and mechanical checks

All project predicates used here were unfolded in `lean/MFG/Spec/FiniteState/Basic.lean`; `lean/MFG/FiniteState/Basic.lean` only re-exports them. `ProbSimplex` is exactly coordinatewise nonnegativity AND mass one, `IsMarkovKernel` means every row lies in that simplex, `IsMarkovRateMatrix` means off-diagonal nonnegativity AND zero row sums, `stateDiff φ j i = φ i - φ j`, and `IsKolmogorovSolution` contains exactly an initial condition and a genuine `HasDerivWithinAt` equation. Only the definitions relevant to this statement are expanded in its binder table. There is no hidden equilibrium, uniqueness, positivity of the solution, or desired conclusion in these predicates.

Definition checks for those used: body PASS (the displayed formulas); carrier/type PASS (real vectors on a finite set, real time where applicable); representative independence PASS (ordinary functions, no quotient); characterization PASS (the predicates are precisely the indicated conditions, not one-way sufficient substitutes); arbitrary-choice check PASS (none of these bodies uses a selected witness or a fallback value). Finite-sum indices carry only their ordinary typing binders. No infinite-dimensional duality, vector integration, compact-support, or weak L1 compactness inference occurs. These are concrete finite-state claims, with reusable uses stated in the note.

Ran `python3 tools/mfg.py coherence` without `--write`: 1060 notes, 0 problems. No warning concerns this statement or a nullary Prop in its closure. The five printed warnings concern open tasks for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; they are unrelated. The count of 423 unnoted upstream declarations is an aggregate informational message, not a warning of an additional premise here. This was a source/statement/proof-reading audit, not a fresh build or kernel replay.

The note's explanation for omitting a challenge is stale: the relevant definitions now live in `Spec/` (their move is logged in `docs/SPEC_CHANGES.md`). This does not change the mathematical contract or add an assumption. No challenge was requested for this theorem. The PASS below concerns the stated project lemma; it does not certify the old location explanation or count this lemma as a printed source theorem.

Verdict: PASS

The explicit mathematical Statement agrees with the Lean theorem and is true under its stated hypotheses as a disclosed project lemma. The independent argument above establishes the claimed scope without importing unstated source premises. Editorial and process limitations are recorded above.

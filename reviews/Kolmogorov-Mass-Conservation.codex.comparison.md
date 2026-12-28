# Fidelity comparison: Kolmogorov-Mass-Conservation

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
| hSol: IsKolmogorovSolution Q m₀ T m | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.1: m 0 = m₀ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.2: genuine within-interval coordinate derivative equals sum_j m(t,j) Q(t,j,i) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.2 bound time s : ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.2 time hypothesis s ∈ [0,T] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.2 bound coordinate i : ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hRow: all Q(s) have zero row sums for s ∈ [0,T] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hRow bound s : ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hRow hypothesis s ∈ [0,T] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hRow bound j : ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| t : ℝ, universally quantified observation time | ruled (plan.md section 7, Restricted statements and project lemmas) |
| ht : t ∈ [0,T] | ruled (plan.md section 7, Restricted statements and project lemmas) |

## Source against note; note against Lean; independent proof

The note explicitly allows signed initial data and requires only zero row sums, not the source's probability initial data and full Markov sign convention. This is an accurately disclosed project lemma under section 7. The Statement agrees with `kolmogorov_sum_eq_initial` in every binder, matrix orientation, interval endpoint and conclusion. There is no normalization of the mass in either. The context citation to the torus proposition is only an analogy.

Independent proof: S(s)=sum_i m(s,i) is continuous on [0,T] and differentiable in its interior by the coordinate derivative assumptions. Interchanging two finite sums gives S prime = sum_j m(s,j) sum_i Q(s,j,i)=0. The mean-value theorem makes S constant; the initial condition identifies S(0). No bound or regularity of Q is used. For T=0 only the initial condition is needed.

All data, including t, are universally quantified; there is no witness or implicit constant. Nonvacuity: choose Q=0 and m(s)=m₀ for any real vector m₀ and any T≥0. Empty state space gives 0=0. HasDerivWithinAt on the singleton interval at T=0 permits arbitrary derivative values, but the conclusion is still the actual initial mass equality. For T>0 the interior derivative is genuine. There is no junk integral or division, and no weak replacement for the stated mass-conservation conclusion.

## Definitions, traps, and mechanical checks

All project predicates used here were unfolded in `lean/MFG/Spec/FiniteState/Basic.lean`; `lean/MFG/FiniteState/Basic.lean` only re-exports them. `ProbSimplex` is exactly coordinatewise nonnegativity AND mass one, `IsMarkovKernel` means every row lies in that simplex, `IsMarkovRateMatrix` means off-diagonal nonnegativity AND zero row sums, `stateDiff φ j i = φ i - φ j`, and `IsKolmogorovSolution` contains exactly an initial condition and a genuine `HasDerivWithinAt` equation. Only the definitions relevant to this statement are expanded in its binder table. There is no hidden equilibrium, uniqueness, positivity of the solution, or desired conclusion in these predicates.

Definition checks for those used: body PASS (the displayed formulas); carrier/type PASS (real vectors on a finite set, real time where applicable); representative independence PASS (ordinary functions, no quotient); characterization PASS (the predicates are precisely the indicated conditions, not one-way sufficient substitutes); arbitrary-choice check PASS (none of these bodies uses a selected witness or a fallback value). Finite-sum indices carry only their ordinary typing binders. No infinite-dimensional duality, vector integration, compact-support, or weak L1 compactness inference occurs. These are concrete finite-state claims, with reusable uses stated in the note.

Ran `python3 tools/mfg.py coherence` without `--write`: 1060 notes, 0 problems. No warning concerns this statement or a nullary Prop in its closure. The five printed warnings concern open tasks for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; they are unrelated. The count of 423 unnoted upstream declarations is an aggregate informational message, not a warning of an additional premise here. This was a source/statement/proof-reading audit, not a fresh build or kernel replay.

The note's explanation for omitting a challenge is stale: the relevant definitions now live in `Spec/` (their move is logged in `docs/SPEC_CHANGES.md`). This does not change the mathematical contract or add an assumption. No challenge was requested for this theorem. The PASS below concerns the stated project lemma; it does not certify the old location explanation or count this lemma as a printed source theorem.

Verdict: PASS

The explicit mathematical Statement agrees with the Lean theorem and is true under its stated hypotheses as a disclosed project lemma. The independent argument above establishes the claimed scope without importing unstated source premises. Editorial and process limitations are recorded above.

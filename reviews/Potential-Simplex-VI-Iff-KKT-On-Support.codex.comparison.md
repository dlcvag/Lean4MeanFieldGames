# Fidelity comparison: Potential-Simplex-VI-Iff-KKT-On-Support

Auditor: codex (OpenAI), 2026-12-05.

## Source premises and quantifiers

Gomes (2011), MFG1.pdf, Sections II–III: two states, T>0, nonnegative costs, Lipschitz dependence on the population, uniformly convex superlinear control cost and continuous bounded switching rates. Section III assumes a strictly increasing convex function g and a critical point u of the time-integrated functional (5); it derives the coupled ODE. It does not assert a static simplex minimizer or a simplex KKT equivalence. Gomes–Mohr–Souza arXiv:1203.3173v1, Section 5, pp. 27–30, assumes h=h_tilde+f with f the gradient of a convex potential and derives Hamiltonian/Lagrangian descriptions, again not either static result here. The 2010 paper pp. 315–316 treats the Hessian of G and concavity (Props. 2–4), not the support KKT equivalence. Thus these references provide context, and no printed premises can be attributed to the project lemma. Independently, the natural finite-dimensional facts to check are: a continuous potential on a nonempty compact simplex attains a minimum, nonnegative right chord derivatives give its necessary VI; a linear VI on a simplex is equivalent to equality with the weighted average on positive coordinates and an inequality on zero coordinates. Convexity of the potential is unnecessary for these necessary conditions or the algebraic equivalence.

Sources inspected under `literature/`; this worktree has no literature directory. No other auditor comparison was read. Process disclosure: the initial extraction of Fidelity sections also displayed their generated signatures. These source premises were written before opening any Lean source or challenge, but the accidental signature exposure means the strict requested source-before-any-signature sequence was not fully achieved.

These are explicitly tagged project lemmas with empty sources lists, evaluated under plan.md section 7, “Restricted statements and project lemmas”. Contextual source assumptions are not silently imported into the project claim.

## Binder and hypothesis classification

All semantic project-lemma binders below are `ruled` by section 7, not attributed to a printed theorem. The independent proof below justifies that ruling. Universes and coordinate-index plumbing are typing. All displayed project-predicate fields are included; no bundled hypotheses are omitted.

| Binder or hypothesis | Classification |
|---|---|
| universe u; arbitrary state type ι : Type u | typing |
| [Fintype ι]: finitely many real coordinates | ruled (plan.md section 7, Restricted statements and project lemmas) |
| F : (ι → ℝ) → ι → ℝ, arbitrary field | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m_star : ι → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm: m_star ∈ ProbSimplex ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm nonnegativity field: ∀ i, 0 ≤ weight i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm nonnegativity bound i : ι | typing |
| hm mass field: sum_i weight i = 1 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| VI bound ν : ι → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| VI membership hypothesis ν ∈ ProbSimplex ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| VI ν nonnegativity field: ∀ i, 0 ≤ weight i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| VI ν nonnegativity bound i : ι | typing |
| VI ν mass field: sum_i weight i = 1 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| support-condition bound i : ι | typing |
| support hypothesis 0 < m_star i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| zero-coordinate-condition bound i : ι | typing |
| zero-coordinate hypothesis m_star i = 0 | ruled (plan.md section 7, Restricted statements and project lemmas) |

## Source against note; note against Lean; independent proof

The contextual sources checked above do not state this static equivalence. The note plainly identifies a project lemma, and its Statement matches `potential_vi_iff_kkt_on_support` in both directions. F need not be a derivative or even continuous: the result is algebraic at the given m_star. The word gradient in the summary is motivational; the explicit Statement makes no unsupported derivative assertion. The multiplier is the explicit weighted sum, with the off-support inequality in the correct direction.

Independent proof: write a_i=F(m_star,i), lambda=sum_i m_star_i a_i. The VI is sum_i ν_i a_i≥lambda. Test at every simplex vertex e_i to get a_i≥lambda. Since sum_i m_star_i(a_i-lambda)=0 and each summand is nonnegative, every positive-weight coordinate has a_i=lambda. At zero-weight coordinates the already established lower bound remains. Conversely the two support clauses and m_star≥0 imply a_i≥lambda for every i, hence sum_i ν_i a_i≥lambda sum_i ν_i=lambda for every simplex ν. This proves the biconditional, not merely necessity.

There is no existential multiplier with illicit dependence: lambda depends exactly on m_star and the vector F(m_star), and not on ν. Satisfiability: any simplex point and F=0 work; nonconstant F also works when m_star is supported on its minimal coordinates. Empty ι cannot satisfy hm and a singleton yields equality automatically. Boundary example m_star=(1,0), a=(0,1) satisfies the VI and off-support strict inequality; equality off support would incorrectly exclude it, but this theorem does not. No division, integrals, derivatives, choices or representative issues arise. The result does not assert that every VI point minimizes a nonlinear nonconvex potential.

## Definitions, traps, and mechanical checks

All project predicates used here were unfolded in `lean/MFG/Spec/FiniteState/Basic.lean`; `lean/MFG/FiniteState/Basic.lean` only re-exports them. `ProbSimplex` is exactly coordinatewise nonnegativity AND mass one, `IsMarkovKernel` means every row lies in that simplex, `IsMarkovRateMatrix` means off-diagonal nonnegativity AND zero row sums, `stateDiff φ j i = φ i - φ j`, and `IsKolmogorovSolution` contains exactly an initial condition and a genuine `HasDerivWithinAt` equation. Only the definitions relevant to this statement are expanded in its binder table. There is no hidden equilibrium, uniqueness, positivity of the solution, or desired conclusion in these predicates.

Definition checks for those used: body PASS (the displayed formulas); carrier/type PASS (real vectors on a finite set, real time where applicable); representative independence PASS (ordinary functions, no quotient); characterization PASS (the predicates are precisely the indicated conditions, not one-way sufficient substitutes); arbitrary-choice check PASS (none of these bodies uses a selected witness or a fallback value). Finite-sum indices carry only their ordinary typing binders. No infinite-dimensional duality, vector integration, compact-support, or weak L1 compactness inference occurs. These are concrete finite-state claims, with reusable uses stated in the note.

Ran `python3 tools/mfg.py coherence` without `--write`: 1060 notes, 0 problems. No warning concerns this statement or a nullary Prop in its closure. The five printed warnings concern open tasks for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; they are unrelated. The count of 423 unnoted upstream declarations is an aggregate informational message, not a warning of an additional premise here. This was a source/statement/proof-reading audit, not a fresh build or kernel replay.

The note's explanation for omitting a challenge is stale: the relevant definitions now live in `Spec/` (their move is logged in `docs/SPEC_CHANGES.md`). This does not change the mathematical contract or add an assumption. No challenge was requested for this theorem. The PASS below concerns the stated project lemma; it does not certify the old location explanation or count this lemma as a printed source theorem.

Verdict: PASS

The explicit mathematical Statement agrees with the Lean theorem and is true under its stated hypotheses as a disclosed project lemma. The independent argument above establishes the claimed scope without importing unstated source premises. Editorial and process limitations are recorded above.

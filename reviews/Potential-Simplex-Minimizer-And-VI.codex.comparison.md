# Fidelity comparison: Potential-Simplex-Minimizer-And-VI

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
| [Nonempty ι]: at least one state | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Φ : (ι → ℝ) → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| F : (ι → ℝ) → ι → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hCont: ContinuousOn Φ (ProbSimplex ι) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hDiff: right chord derivative at zero equals sum_i F(m,i)(ν_i-m_i) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hDiff bound m : ι → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hDiff hypothesis m ∈ ProbSimplex ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hDiff m nonnegativity field: ∀ i, 0 ≤ weight i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hDiff m nonnegativity bound i : ι | typing |
| hDiff m mass field: sum_i weight i = 1 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hDiff bound ν : ι → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hDiff hypothesis ν ∈ ProbSimplex ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hDiff ν nonnegativity field: ∀ i, 0 ≤ weight i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hDiff ν nonnegativity bound i : ι | typing |
| hDiff ν mass field: sum_i weight i = 1 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| chord scalar s : ℝ (function argument) | typing |
| existential conclusion m_star : ι → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| conclusion m_star ∈ ProbSimplex ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| conclusion m_star nonnegativity field: ∀ i, 0 ≤ weight i | ruled (plan.md section 7, Restricted statements and project lemmas) |
| conclusion m_star nonnegativity bound i : ι | typing |
| conclusion m_star mass field: sum_i weight i = 1 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsMinOn comparison vector ν : ι → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsMinOn comparison hypothesis ν ∈ ProbSimplex ι | ruled (plan.md section 7, Restricted statements and project lemmas) |
| VI conclusion comparison vector ν : ι → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| VI conclusion hypothesis ν ∈ ProbSimplex ι | ruled (plan.md section 7, Restricted statements and project lemmas) |

## Source against note; note against Lean; independent proof

The inspected contextual sources do not state this static theorem, as the note correctly acknowledges. There is no need to inherit their potential convexity or dynamical regularity conditions. The note and `exists_potential_minimizer_and_vi` agree on a nonempty finite state type, continuity on the simplex and the right chord derivative for every pair of simplex points. IsMinOn means Φ(m_star)≤Φ(ν) for all ν in the simplex; it is not merely local minimality. The VI has the correct nonnegative sign for minimization.

Independent proof: choose any vertex to establish that the simplex is nonempty. Compactness and continuity yield a global minimizer m_star. For each ν, convexity keeps m_star+s(ν-m_star) in the simplex for 0≤s≤1. At positive s its value minus Φ(m_star), divided by s, is nonnegative. The assumed right derivative, along a set with points approaching 0 from above, is the limit of these nonnegative quotients. This gives the VI including boundary minimizers. Convexity of Φ is unnecessary: only the domain is convex. No assertion of sufficiency or uniqueness is made.

Witness dependence: one m_star is chosen after Φ and F and their hypotheses, before the universal ν; it must work for all ν simultaneously. Existence may depend on the entire supplied data; no uniform constant is claimed. In fact any global minimizer works for every F representing those chord derivatives. Classical.arbitrary in the proof selects a vertex solely to prove nonemptiness and does not define an observable canonical minimizer.

Nonvacuity: Φ=0 and F=0 satisfy all hypotheses and every simplex point is a minimizer; the quadratic Φ(m)=sum_i m_i²/2 with F(m)=m is another example. A singleton state is valid; an empty one is excluded explicitly. HasDerivWithinAt is genuine on [0,1] at 0, not a derivative fallback; m=ν gives the honest derivative zero of a constant chord. The division in the proof uses s>0. No integrability issue or junk constant arises. The theorem proves the full announced minimizer plus VI, not an interior-only Euler equation.

## Definitions, traps, and mechanical checks

All project predicates used here were unfolded in `lean/MFG/Spec/FiniteState/Basic.lean`; `lean/MFG/FiniteState/Basic.lean` only re-exports them. `ProbSimplex` is exactly coordinatewise nonnegativity AND mass one, `IsMarkovKernel` means every row lies in that simplex, `IsMarkovRateMatrix` means off-diagonal nonnegativity AND zero row sums, `stateDiff φ j i = φ i - φ j`, and `IsKolmogorovSolution` contains exactly an initial condition and a genuine `HasDerivWithinAt` equation. Only the definitions relevant to this statement are expanded in its binder table. There is no hidden equilibrium, uniqueness, positivity of the solution, or desired conclusion in these predicates.

Definition checks for those used: body PASS (the displayed formulas); carrier/type PASS (real vectors on a finite set, real time where applicable); representative independence PASS (ordinary functions, no quotient); characterization PASS (the predicates are precisely the indicated conditions, not one-way sufficient substitutes); arbitrary-choice check PASS (none of these bodies uses a selected witness or a fallback value). Finite-sum indices carry only their ordinary typing binders. No infinite-dimensional duality, vector integration, compact-support, or weak L1 compactness inference occurs. These are concrete finite-state claims, with reusable uses stated in the note.

Ran `python3 tools/mfg.py coherence` without `--write`: 1060 notes, 0 problems. No warning concerns this statement or a nullary Prop in its closure. The five printed warnings concern open tasks for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; they are unrelated. The count of 423 unnoted upstream declarations is an aggregate informational message, not a warning of an additional premise here. This was a source/statement/proof-reading audit, not a fresh build or kernel replay.

The note's explanation for omitting a challenge is stale: the relevant definitions now live in `Spec/` (their move is logged in `docs/SPEC_CHANGES.md`). This does not change the mathematical contract or add an assumption. No challenge was requested for this theorem. The PASS below concerns the stated project lemma; it does not certify the old location explanation or count this lemma as a printed source theorem.

Verdict: PASS

The explicit mathematical Statement agrees with the Lean theorem and is true under its stated hypotheses as a disclosed project lemma. The independent argument above establishes the claimed scope without importing unstated source premises. Editorial and process limitations are recorded above.

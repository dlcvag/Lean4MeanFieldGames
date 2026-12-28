# Fidelity comparison: Stationary-Discounted-Finite-State-Unique

Auditor: codex.

Source premises reconstructed before opening the Lean or challenge

Local source: literature/papers/GomesMohrSouza2013/arXiv-1203.3173.pdf, pp. 3–5, 9–12, 15. Fix a finite nonempty state set, a time horizon T>0, and an initial probability vector. Quantification is over pairs of classical solution trajectories with the same initial distribution and terminal cost. The generator has nonnegative off-diagonal entries and zero row sums; distributions have nonnegative coordinates summing to one. The running cost is Lipschitz in the population, differentiable and uniformly convex and superlinear in off-diagonal controls; its control derivative is uniformly Lipschitz in the population. The terminal cost is Lipschitz. The concave Hamiltonian is the minimum of cost plus control dotted with state differences; the optimal diagonal control is minus the sum of the off-diagonal controls. Assumption 1 is monotonicity of the terminal cost. Assumption 2 is uniform concavity on bounded difference vectors, with positive constants allowed to depend on their bound. Assumption 3 is joint population monotonicity with a positive constant. Theorem 2 asserts uniqueness of the initial-terminal solution. Definition 3 defines stationary solutions by zero forward equation and a common scalar Hamiltonian value; Theorem 3(b) additionally assumes contractivity and gives uniqueness modulo an additive constant in the value function. It is not a discounted theorem.

Local contextual source: literature/books/GomesPimentelVoskanyan2016.pdf, printed pp. 12–13, §§1.1.4–1.1.5, Theorem 1.3 and (1.23)–(1.24). For classical solutions of the quadratic-Hamiltonian PDE with common initial/terminal data and probability densities, strict Lasry–Lions monotonicity for every distinct pair of populations yields uniqueness. Cross-testing gives a negative gradient-square term and a negative monotonicity term. These are continuum results, not the finite-state claims. Ferreira–Gomes–Üçer, literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, introduction, explicitly restricts its methods to existence and does not pursue uniqueness. All three bibliography keys were checked against bibliography/mfgv10_nn.bib.


## Binder and hypothesis classification

| Binder or hypothesis | Classification |
|---|---|
| ι : Type* | typing |
| [Fintype ι] | standing |
| β | ruled (plan.md section 7, Restricted statements and project lemmas) |
| H | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Q | ruled (plan.md section 7, Restricted statements and project lemmas) |
| F | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m₀ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| u₁ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m₁ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| u₂ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m₂ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hβ: β>0 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₁: solution predicate | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₁.1: m₁∈ProbSimplex | source |
| hSol₁.1.1: every i, 0≤m₁ᵢ | standing |
| hSol₁.1.2: Σᵢm₁ᵢ=1 | standing |
| hSol₁.2.1: every i, βu₁ᵢ+Hᵢ(Δᵢu₁)=F(m₁)ᵢ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₁.2.2: every i, β(m₁ᵢ−m₀ᵢ)=Σⱼm₁ⱼQⱼᵢ(Δⱼu₁) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₂: solution predicate | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₂.1: m₂∈ProbSimplex | source |
| hSol₂.1.1: every i, 0≤m₂ᵢ | standing |
| hSol₂.1.2: Σᵢm₂ᵢ=1 | standing |
| hSol₂.2.1: every i, βu₂ᵢ+Hᵢ(Δᵢu₂)=F(m₂)ᵢ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₂.2.2: every i, β(m₂ᵢ−m₀ᵢ)=Σⱼm₂ⱼQⱼᵢ(Δⱼu₂) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hMarkov: every p, IsMarkovRateMatrix | standing |
| IsMarkovRateMatrix.1: every i,j with i≠j, Qᵢⱼ≥0 | standing |
| IsMarkovRateMatrix.2: every i, ΣⱼQᵢⱼ=0 | standing |
| hConvex: every j,p₁,p₂, full-row supporting inequality | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hMono: strict Lasry–Lions monotonicity on ProbSimplex | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Strict monotonicity expansion: every a∈ProbSimplex, b∈ProbSimplex, a≠b implies Σᵢ(F(a)ᵢ−F(b)ᵢ)(aᵢ−bᵢ)>0 | source |

Verdict: PASS

This is explicitly tagged and described as a project lemma, not as a discounted theorem printed by either cited source. The actual declaration at `lean/MFG/Uniqueness/FiniteState.lean:205` matches the note. In particular the forward equation is β(m−m₀)=Qᵀm, not the ergodic equation Qᵀm=0. The common m₀ is an arbitrary real vector in this conditional theorem; it is not silently assumed nonnegative. Summing the forward equation does force its total mass to be one whenever a solution exists. Allowing signed m₀ does not affect the uniqueness argument and is explicit in the Statement.

Independent proof: subtract the forward equations, test by w=u₁−u₂, and use row sums to express βΣ(m₁−m₂)w as generator pairings with Δw. Test the backward difference by m₁−m₂. The discount terms cancel and yield C+B₁+B₂=0. Nonnegative weights and supporting inequalities give C≤0; strict monotonicity forces m₁=m₂. At a state maximizing w, Δw≤0 and the support inequality based at Δu₂ gives H(Δu₁)−H(Δu₂)≥0. Thus βw≤0 there, and β>0 implies w≤0 everywhere. Reversing solutions proves equality. Finiteness supplies the maximum; zero population at that state causes no loss because the backward equation is imposed at every state.

Nonvacuity: β=1, Q=H=0, F=id, any probability vector a, m₀=m₁=m₂=a, u₁=u₂=a. No derivative, integral or division is present. Dropping β>0 would lose value uniqueness: β=0, Q=H=F=0 on one state allows every u; thus this condition has a mathematical role. The note's claim that definitions still live outside Spec is stale: they were moved as recorded in docs/SPEC_CHANGES.md. This does not change the predicate or theorem; no challenge was requested or asserted here.

Definitions inspected in `lean/MFG/Spec/FiniteState/Basic.lean`: `stateDiff u i j=u j−u i`; `ProbSimplex` is precisely coordinate nonnegativity and unit sum. The solution predicates are conjunctions, not opaque assumed existence or uniqueness results; every conjunct is itemized above. Monotonicity quantifies over all pairs of probability vectors, not merely the chosen solutions. Definition body: PASS for these concrete equations. Carrier/type: PASS, finite real vectors and scalar time. Representative independence: PASS, there is no quotient or representative selection. Characterization: PASS for the explicitly stated separated finite-state model, not for every control model in the source. Arbitrary choice: PASS, no selected witness or fallback. The full-row support inequality is more specific than saying that a difference-coordinate Hamiltonian is convex; the table treats it as a disclosed model restriction/project hypothesis, never silently as source Assumption 2.

All sums are finite real sums. No compact-support, L-infinity duality, vector-integration, or weak-L1-compactness issue occurs. The conclusions are equalities for any two solutions of the same fixed data, with no existential constant or witness whose dependence could be hidden. Empty state types cannot carry a unit-mass distribution, so inconsistent empty-state cases do not replace the nonempty examples below.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no closure or argument-free Prop warning for this statement. Its exit status was 1 because the built book and status editions are out of date; five warnings concerned unrelated paper tasks, and it reported 422 upstream declarations without notes in aggregate. These are not hypotheses of this theorem. No generated output was rewritten. This is a fidelity review of the source, note, actual Lean declaration and its defining predicates, not a new kernel replay. No other system's comparison or seeded expected-verdict file was read.

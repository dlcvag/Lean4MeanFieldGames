# Fidelity comparison: Stationary-Ergodic-Finite-State-Unique-Distribution-And-Hbar

Auditor: codex.

Source premises reconstructed before opening the Lean or challenge

Local source: literature/papers/GomesMohrSouza2013/arXiv-1203.3173.pdf, pp. 3–5, 9–12, 15. Fix a finite nonempty state set, a time horizon T>0, and an initial probability vector. Quantification is over pairs of classical solution trajectories with the same initial distribution and terminal cost. The generator has nonnegative off-diagonal entries and zero row sums; distributions have nonnegative coordinates summing to one. The running cost is Lipschitz in the population, differentiable and uniformly convex and superlinear in off-diagonal controls; its control derivative is uniformly Lipschitz in the population. The terminal cost is Lipschitz. The concave Hamiltonian is the minimum of cost plus control dotted with state differences; the optimal diagonal control is minus the sum of the off-diagonal controls. Assumption 1 is monotonicity of the terminal cost. Assumption 2 is uniform concavity on bounded difference vectors, with positive constants allowed to depend on their bound. Assumption 3 is joint population monotonicity with a positive constant. Theorem 2 asserts uniqueness of the initial-terminal solution. Definition 3 defines stationary solutions by zero forward equation and a common scalar Hamiltonian value; Theorem 3(b) additionally assumes contractivity and gives uniqueness modulo an additive constant in the value function. It is not a discounted theorem.

Local contextual source: literature/books/GomesPimentelVoskanyan2016.pdf, printed pp. 12–13, §§1.1.4–1.1.5, Theorem 1.3 and (1.23)–(1.24). For classical solutions of the quadratic-Hamiltonian PDE with common initial/terminal data and probability densities, strict Lasry–Lions monotonicity for every distinct pair of populations yields uniqueness. Cross-testing gives a negative gradient-square term and a negative monotonicity term. These are continuum results, not the finite-state claims. Ferreira–Gomes–Üçer, literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, introduction, explicitly restricts its methods to existence and does not pursue uniqueness. All three bibliography keys were checked against bibliography/mfgv10_nn.bib.


## Binder and hypothesis classification

| Binder or hypothesis | Classification |
|---|---|
| ι : Type* | typing |
| [Fintype ι] | standing |
| H | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Q | ruled (plan.md section 7, Restricted statements and project lemmas) |
| F | ruled (plan.md section 7, Restricted statements and project lemmas) |
| u₁ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m₁ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| u₂ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m₂ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Hbar₁ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Hbar₂ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₁: solution predicate | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₁.1: m₁∈ProbSimplex | source |
| hSol₁.1.1: every i, 0≤m₁ᵢ | standing |
| hSol₁.1.2: Σᵢm₁ᵢ=1 | standing |
| hSol₁.2.1: every i, Hᵢ(Δᵢu₁)=F(m₁)ᵢ+Hbar₁ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₁.2.2: every i, Σⱼm₁ⱼQⱼᵢ(Δⱼu₁)=0 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₂: solution predicate | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₂.1: m₂∈ProbSimplex | source |
| hSol₂.1.1: every i, 0≤m₂ᵢ | standing |
| hSol₂.1.2: Σᵢm₂ᵢ=1 | standing |
| hSol₂.2.1: every i, Hᵢ(Δᵢu₂)=F(m₂)ᵢ+Hbar₂ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₂.2.2: every i, Σⱼm₂ⱼQⱼᵢ(Δⱼu₂)=0 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hRow: every j and p, ΣᵢQⱼᵢ(p)=0 | standing |
| hConvex: every j,p₁,p₂, full-row supporting inequality | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hMono: strict Lasry–Lions monotonicity on ProbSimplex | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Strict monotonicity expansion: every a∈ProbSimplex, b∈ProbSimplex, a≠b implies Σᵢ(F(a)ᵢ−F(b)ᵢ)(aᵢ−bᵢ)>0 | source |

Verdict: PASS

The note declares a project lemma and expressly limits the conclusion to distribution and ergodic constant. GMS Theorem 3(b) has stronger concavity/contractivity assumptions and also determines u modulo constants; that stronger theorem is not being claimed. The Statement matches `lean/MFG/Uniqueness/FiniteState.lean:112`. In particular only zero row sums, not off-diagonal positivity or irreducibility, are assumed. The stronger full-row support inequality is written explicitly.

Independent proof: the duality calculation gives C+B₁+B₂=0. Nonnegativity of the probability weights and both supporting remainders yields C≤0, forcing m₁=m₂ by strict monotonicity. The backward equations then give Hⱼ(Δⱼu₁)−Hⱼ(Δⱼu₂)=Hbar₁−Hbar₂ for every j. Weight the forward supporting inequality by m₂ and the reverse one by m₁. Each generator pairing vanishes by stationarity and row sums, and unit mass gives Hbar₁−Hbar₂≥0 and its reverse. Thus the constants coincide. Positivity of rates is unnecessary in this argument.

Nonvacuity: on n≥1 states take Q=H=0, F=id, uniform m, arbitrary u and Hbar=−1/n. This also exhibits why value uniqueness is not a conclusion: for n≥2 two arbitrary value vectors need not differ by a constant. The source's omitted stronger conclusion is therefore not an unnoticed weak target. No derivative, integral, division or arbitrary selection is used. The note's reference to Definition 2 as printed p.14 should be p.13 in the local preprint; its mathematical account of contractivity and Theorem 3 is accurate. The old outside-Spec sentence and old Lean Section 8 citation are stale metadata, not extra assumptions.

Definitions inspected in `lean/MFG/Spec/FiniteState/Basic.lean`: `stateDiff u i j=u j−u i`; `ProbSimplex` is precisely coordinate nonnegativity and unit sum. The solution predicates are conjunctions, not opaque assumed existence or uniqueness results; every conjunct is itemized above. Monotonicity quantifies over all pairs of probability vectors, not merely the chosen solutions. Definition body: PASS for these concrete equations. Carrier/type: PASS, finite real vectors and scalar time. Representative independence: PASS, there is no quotient or representative selection. Characterization: PASS for the explicitly stated separated finite-state model, not for every control model in the source. Arbitrary choice: PASS, no selected witness or fallback. The full-row support inequality is more specific than saying that a difference-coordinate Hamiltonian is convex; the table treats it as a disclosed model restriction/project hypothesis, never silently as source Assumption 2.

All sums are finite real sums. No compact-support, L-infinity duality, vector-integration, or weak-L1-compactness issue occurs. The conclusions are equalities for any two solutions of the same fixed data, with no existential constant or witness whose dependence could be hidden. Empty state types cannot carry a unit-mass distribution, so inconsistent empty-state cases do not replace the nonempty examples below.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no closure or argument-free Prop warning for this statement. Its exit status was 1 because the built book and status editions are out of date; five warnings concerned unrelated paper tasks, and it reported 422 upstream declarations without notes in aggregate. These are not hypotheses of this theorem. No generated output was rewritten. This is a fidelity review of the source, note, actual Lean declaration and its defining predicates, not a new kernel replay. No other system's comparison or seeded expected-verdict file was read.

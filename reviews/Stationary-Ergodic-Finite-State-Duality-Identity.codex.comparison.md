# Fidelity comparison: Stationary-Ergodic-Finite-State-Duality-Identity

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

Verdict: PASS

The note explicitly identifies an algebraic project lemma and accurately separates it from the time-dependent computation printed in GMS Lemma 1 and GPV (1.23)–(1.24). The formula, signs, state differences and weights agree with `lean/MFG/Uniqueness/FiniteState.lean:54`. No convexity, strict monotonicity or off-diagonal sign assumption is hidden in the solution predicate. Calling the remainders Bregman divergences does not assert they are nonnegative without a supporting inequality.

Independent proof: for each solution a and any vector v, interchange finite sums in ΣⱼmₐⱼΣᵢQⱼᵢ(Δⱼuₐ)(vᵢ−vⱼ). The vᵢ contribution is zero by the forward equations and the vⱼ contribution is zero by row sums. Use v=u₂−u₁ and its negative for the two generator terms. The remaining two weighted Hamiltonian differences combine into −Σ(H(Δu₁)−H(Δu₂))(m₁−m₂). Substitute the backward equations; the Hbar difference vanishes because both masses are one, leaving minus the coupling pairing. This proves exactly the displayed identity.

Nonvacuity: Q=H=F=0, Hbar₁=Hbar₂=0, arbitrary probability vectors and value vectors. This example also shows that the identity alone cannot claim uniqueness, which the theorem does not do. There are no derivatives, integrals or division defaults. This auxiliary identity is honestly named, not substituted for a uniqueness theorem. The stale note sentence locating definitions outside Spec and the old Lean docstring citation to a nonexistent Section 8 are bibliographic maintenance issues: the note's Fidelity section supplies the correct source distinction and locations. The audited mathematical statement does not rely on the erroneous old citation.

Definitions inspected in `lean/MFG/Spec/FiniteState/Basic.lean`: `stateDiff u i j=u j−u i`; `ProbSimplex` is precisely coordinate nonnegativity and unit sum. The solution predicates are conjunctions, not opaque assumed existence or uniqueness results; every conjunct is itemized above. Monotonicity quantifies over all pairs of probability vectors, not merely the chosen solutions. Definition body: PASS for these concrete equations. Carrier/type: PASS, finite real vectors and scalar time. Representative independence: PASS, there is no quotient or representative selection. Characterization: PASS for the explicitly stated separated finite-state model, not for every control model in the source. Arbitrary choice: PASS, no selected witness or fallback. The full-row support inequality is more specific than saying that a difference-coordinate Hamiltonian is convex; the table treats it as a disclosed model restriction/project hypothesis, never silently as source Assumption 2.

All sums are finite real sums. No compact-support, L-infinity duality, vector-integration, or weak-L1-compactness issue occurs. The conclusions are equalities for any two solutions of the same fixed data, with no existential constant or witness whose dependence could be hidden. Empty state types cannot carry a unit-mass distribution, so inconsistent empty-state cases do not replace the nonempty examples below.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no closure or argument-free Prop warning for this statement. Its exit status was 1 because the built book and status editions are out of date; five warnings concerned unrelated paper tasks, and it reported 422 upstream declarations without notes in aggregate. These are not hypotheses of this theorem. No generated output was rewritten. This is a fidelity review of the source, note, actual Lean declaration and its defining predicates, not a new kernel replay. No other system's comparison or seeded expected-verdict file was read.

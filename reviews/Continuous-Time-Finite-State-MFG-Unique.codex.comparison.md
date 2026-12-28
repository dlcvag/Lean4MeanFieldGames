# Fidelity comparison: Continuous-Time-Finite-State-MFG-Unique

Auditor: codex.

Source premises reconstructed before opening the Lean or challenge

Local source: literature/papers/GomesMohrSouza2013/arXiv-1203.3173.pdf, pp. 3–5, 9–12, 15. Fix a finite nonempty state set, a time horizon T>0, and an initial probability vector. Quantification is over pairs of classical solution trajectories with the same initial distribution and terminal cost. The generator has nonnegative off-diagonal entries and zero row sums; distributions have nonnegative coordinates summing to one. The running cost is Lipschitz in the population, differentiable and uniformly convex and superlinear in off-diagonal controls; its control derivative is uniformly Lipschitz in the population. The terminal cost is Lipschitz. The concave Hamiltonian is the minimum of cost plus control dotted with state differences; the optimal diagonal control is minus the sum of the off-diagonal controls. Assumption 1 is monotonicity of the terminal cost. Assumption 2 is uniform concavity on bounded difference vectors, with positive constants allowed to depend on their bound. Assumption 3 is joint population monotonicity with a positive constant. Theorem 2 asserts uniqueness of the initial-terminal solution. Definition 3 defines stationary solutions by zero forward equation and a common scalar Hamiltonian value; Theorem 3(b) additionally assumes contractivity and gives uniqueness modulo an additive constant in the value function. It is not a discounted theorem.

Local contextual source: literature/books/GomesPimentelVoskanyan2016.pdf, printed pp. 12–13, §§1.1.4–1.1.5, Theorem 1.3 and (1.23)–(1.24). For classical solutions of the quadratic-Hamiltonian PDE with common initial/terminal data and probability densities, strict Lasry–Lions monotonicity for every distinct pair of populations yields uniqueness. Cross-testing gives a negative gradient-square term and a negative monotonicity term. These are continuum results, not the finite-state claims. Ferreira–Gomes–Üçer, literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, introduction, explicitly restricts its methods to existence and does not pursue uniqueness. All three bibliography keys were checked against bibliography/mfgv10_nn.bib.


## Binder and hypothesis classification

| Binder or hypothesis | Classification |
|---|---|
| ι : Type* | typing |
| [Fintype ι] | standing |
| H₀ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Q | ruled (plan.md section 7, Restricted statements and project lemmas) |
| F | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m₀ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| uT | ruled (plan.md section 7, Restricted statements and project lemmas) |
| T | ruled (plan.md section 7, Restricted statements and project lemmas) |
| u₁ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m₁ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| u₂ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m₂ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hT: 0≤T | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₁: solution predicate | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₁.1: m₁(0)=m₀ | source |
| hSol₁.2.1: u₁(T)=uT(m₁(T)) | source |
| hSol₁.2.2.1: every t∈[0,T], every i, HasDerivWithinAt u₁, derivative H₀(t,i,Δᵢu₁)−F(t,m₁,i) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₁.2.2.2: every t∈[0,T], every i, HasDerivWithinAt m₁, derivative Σⱼm₁ⱼQⱼᵢ(t,Δⱼu₁) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₂: solution predicate | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₂.1: m₂(0)=m₀ | source |
| hSol₂.2.1: u₂(T)=uT(m₂(T)) | source |
| hSol₂.2.2.1: every t∈[0,T], every i, HasDerivWithinAt u₂, derivative H₀(t,i,Δᵢu₂)−F(t,m₂,i) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol₂.2.2.2: every t∈[0,T], every i, HasDerivWithinAt m₂, derivative Σⱼm₂ⱼQⱼᵢ(t,Δⱼu₂) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm₁: every t∈[0,T], m₁(t)∈ProbSimplex | standing |
| hm₁ nonnegativity: every t∈[0,T], every i, 0≤m₁(t)ᵢ | standing |
| hm₁ normalization: every t∈[0,T], Σᵢm₁(t)ᵢ=1 | standing |
| hm₂: every t∈[0,T], m₂(t)∈ProbSimplex | standing |
| hm₂ nonnegativity: every t∈[0,T], every i, 0≤m₂(t)ᵢ | standing |
| hm₂ normalization: every t∈[0,T], Σᵢm₂(t)ᵢ=1 | standing |
| hMarkov: every t∈[0,T] and p, IsMarkovRateMatrix | standing |
| IsMarkovRateMatrix.1: every i,j with i≠j, Qᵢⱼ≥0 | standing |
| IsMarkovRateMatrix.2: every i, ΣⱼQᵢⱼ=0 | standing |
| hConvex: every t∈[0,T], j, p₁,p₂; full-row supporting inequality | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hMonoF: every t∈[0,T], strict coupling monotonicity | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hMonoF expansion: every a,b in the simplex, a≠b implies positive pairing | source |
| hMonoT: terminal monotonicity | source |
| hMonoT expansion: every a,b in the simplex, nonnegative terminal pairing | source |
| Conclusion t and membership t∈[0,T] | source |

Verdict: PASS

The Statement explicitly gives the full-row inequality, separated coupling and population-independent rates; Fidelity distinguishes this variant from GMS Theorem 2. This satisfies the restricted-statement ruling in plan.md section 7. The source uses the opposite Hamiltonian sign (concave minimization h versus convex H₀−F). Both forward equations and the backward sign match after this dictionary. The actual declaration at `lean/MFG/Uniqueness/FiniteState.lean:606` matches the Statement, including equality only on [0,T], not outside it. No challenge is claimed.

Independent proof sketch: put g=Σ(u₁−u₂)(m₁−m₂). Differentiate using the two equations and cancel the diagonal terms using row sums. This gives g′=−(C+B₁+B₂), with all three terms nonnegative. Endpoint data give g(0)=0 and g(T)≥0, so monotonicity makes g identically zero. For T>0 its within derivative is unique even at the endpoints, hence strict coupling monotonicity forces equality of the distributions there. With equal distributions, apply the terminal maximum principle to w=u₁−u₂: at a state maximizing w, Δw≤0, and the supporting inequality with nonnegative off-diagonal rates makes H₀(Δu₁)−H₀(Δu₂)≥0. A small strict time barrier excludes a positive backward maximum; interchange solutions. This needs no continuity of Q or integrability of g′. At T=0 initial and terminal identities alone give both equalities; the singleton-domain derivative is not used to infer them.

Nonvacuity: take a nonempty finite set, Q=H₀=0, F(t,m)=m, terminal cost zero, m(t)=a for any probability vector a, and u(t)=(T−t)a. All equations and monotonicities hold. Derivatives are asserted with HasDerivWithinAt, so no default-zero derivative is used. No integral or division occurs. The supplied note's two-state counterexample correctly explains why an unextended Hamiltonian independent of its own coordinate may violate the full-row assumption. This is a scope illustration, not a counterexample to the audited theorem.

Definitions inspected in `lean/MFG/Spec/FiniteState/Basic.lean`: `stateDiff u i j=u j−u i`; `ProbSimplex` is precisely coordinate nonnegativity and unit sum. The solution predicates are conjunctions, not opaque assumed existence or uniqueness results; every conjunct is itemized above. Monotonicity quantifies over all pairs of probability vectors, not merely the chosen solutions. Definition body: PASS for these concrete equations. Carrier/type: PASS, finite real vectors and scalar time. Representative independence: PASS, there is no quotient or representative selection. Characterization: PASS for the explicitly stated separated finite-state model, not for every control model in the source. Arbitrary choice: PASS, no selected witness or fallback. The full-row support inequality is more specific than saying that a difference-coordinate Hamiltonian is convex; the table treats it as a disclosed model restriction/project hypothesis, never silently as source Assumption 2.

All sums are finite real sums. No compact-support, L-infinity duality, vector-integration, or weak-L1-compactness issue occurs. The conclusions are equalities for any two solutions of the same fixed data, with no existential constant or witness whose dependence could be hidden. Empty state types cannot carry a unit-mass distribution, so inconsistent empty-state cases do not replace the nonempty examples below.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no closure or argument-free Prop warning for this statement. Its exit status was 1 because the built book and status editions are out of date; five warnings concerned unrelated paper tasks, and it reported 422 upstream declarations without notes in aggregate. These are not hypotheses of this theorem. No generated output was rewritten. This is a fidelity review of the source, note, actual Lean declaration and its defining predicates, not a new kernel replay. No other system's comparison or seeded expected-verdict file was read.

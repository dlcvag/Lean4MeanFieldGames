# Fidelity comparison: Discrete-Time-Finite-State-MFG-Unique

Auditor: codex. Date: 2026-11-24.

## Source reconstruction (premises first)

Written before opening the note statement, Lean, or challenge. The cited journal article `gomesDiscreteTimeFinite2010` is absent from `literature/` (including hidden/ignored files), and its bibliography `file` field is empty. The authors' primary preprint [Discrete mean field games](https://arxiv.org/pdf/0903.1620), sections 1, 2, and 6.2, was therefore checked as supplementary evidence; it does not satisfy the local-source requirement or certify the final journal version.

Theorem 6: fix finite state count d>1 and horizon N>=1. For every two MFG solutions with equal initial probability and terminal value vectors, all density and value vectors agree. Assumptions 4,7,8 require unique Nash minimizing stochastic matrices for every density/value pair, row-local costs, and a uniform positive coercivity constant for the cross-density monotonicity inequality. Each solution satisfies the forward stochastic update and backward minimizing-cost equation.

## Binder and hypothesis classification

The source labels below refer to the supplementary primary preprint, not an inspected copy of the absent journal version. A `source` row for a solution bundle does not absorb changes in its fields: the terminal and coupling changes are listed separately as `excess`. Here `excess` means unsupported by the cited source/standing assumptions/recorded rulings, not mathematically false. The conjunction fields of each project predicate are explicitly expanded.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe bookkeeping. |
| `ι : Type u_1` | ruled | plan.md section 14: relabel a concrete finite state space; empty and singleton cases checked below. |
| `[Fintype ι]` | standing | Finite state space. |
| `N : ℕ` | ruled | plan.md section 14: zero-step extension is an identity; proof below. |
| `c₀ : ℕ → ι → (ι → ℝ) → ℝ` | excess | Unrecorded nonautonomous separated-cost version of the cited autonomous theorem; concrete mathematics is sound but exact source match is not established. |
| `F : ℕ → (ι → ℝ) → ι → ℝ` | excess | Time-dependent weakly monotone separated coupling replaces the source coercive operator condition; no recorded ruling for this MFG reformulation was found. |
| `m₀ : ι → ℝ` | source | Common initial distribution. |
| `uN : (ι → ℝ) → ι → ℝ` | excess | Density-dependent terminal coupling replaces a fixed terminal value vector; no recorded ruling found. |
| `u₁ : ℕ → ι → ℝ` | source | First value trajectory. |
| `m₁ : ℕ → ι → ℝ` | source | First distribution trajectory. |
| `u₂ : ℕ → ι → ℝ` | source | Second value trajectory. |
| `m₂ : ℕ → ι → ℝ` | source | Second distribution trajectory. |
| `P₁ : ℕ → ι → ι → ℝ` | source | First transition matrix family. |
| `P₂ : ℕ → ι → ι → ℝ` | source | Second transition matrix family. |
| `hSol₁ : IsDiscreteTimeMFGSolution ...` | source | First solution premise, with every component audited separately below. |
| `hSol₂ : IsDiscreteTimeMFGSolution ...` | source | Second solution premise, with every component audited separately below. |
| `hSol₁` initial field `m₁ 0=m₀` | source | Shared initial condition. |
| `hSol₁` terminal field `u₁ N=uN (m₁ N)` | excess | Density-dependent terminal condition; the source instead prescribes one fixed vector. |
| `hSol₁` kernel field `∀ k<N, IsMarkovKernel (P₁ k)` | source | Stochastic transition matrices. |
| `hSol₁` kernel index `k : ℕ` | source | Every time index. |
| `hSol₁` kernel guard `k<N` | source | All operative steps. |
| `hSol₁` kernel row index `i : ι` | source | Every row is in the simplex. |
| `hSol₁` simplex nonnegativity field `∀ j, 0≤P₁ k i j` | standing | Nonnegative transition probabilities. |
| `hSol₁` simplex coordinate `j : ι` | source | Every destination. |
| `hSol₁` simplex normalization field `sum_j P₁ k i j=1` | standing | Row probabilities sum to one. |
| `hSol₁` Bellman field time `k : ℕ` | source | Every step. |
| `hSol₁` Bellman field guard `k<N` | source | Finite-horizon range. |
| `hSol₁` Bellman field state `i : ι` | source | Every departure state. |
| `hSol₁` Bellman attained equality | source | Value equals selected row cost plus next-value expectation. |
| `hSol₁` Bellman comparison row `p : ι → ℝ` | source | Every alternative transition row. |
| `hSol₁` Bellman premise `p∈ProbSimplex ι` | standing | Admissibility: each p coordinate is nonnegative and its sum is one. |
| `hSol₁` Bellman minimum inequality against p | source | Selected value is no greater than any admissible row cost. |
| `hSol₁` forward field time `k : ℕ` | source | Every step. |
| `hSol₁` forward field guard `k<N` | source | Finite-horizon range. |
| `hSol₁` forward field state `j : ι` | source | Every destination. |
| `hSol₁` forward equality `m₁ (k+1) j=sum_i m₁ k i * P₁ k i j` | source | Forward stochastic update. |
| `hSol₂` initial field `m₂ 0=m₀` | source | Shared initial condition. |
| `hSol₂` terminal field `u₂ N=uN (m₂ N)` | excess | Density-dependent terminal condition; the source instead prescribes one fixed vector. |
| `hSol₂` kernel field `∀ k<N, IsMarkovKernel (P₂ k)` | source | Stochastic transition matrices. |
| `hSol₂` kernel index `k : ℕ` | source | Every time index. |
| `hSol₂` kernel guard `k<N` | source | All operative steps. |
| `hSol₂` kernel row index `i : ι` | source | Every row is in the simplex. |
| `hSol₂` simplex nonnegativity field `∀ j, 0≤P₂ k i j` | standing | Nonnegative transition probabilities. |
| `hSol₂` simplex coordinate `j : ι` | source | Every destination. |
| `hSol₂` simplex normalization field `sum_j P₂ k i j=1` | standing | Row probabilities sum to one. |
| `hSol₂` Bellman field time `k : ℕ` | source | Every step. |
| `hSol₂` Bellman field guard `k<N` | source | Finite-horizon range. |
| `hSol₂` Bellman field state `i : ι` | source | Every departure state. |
| `hSol₂` Bellman attained equality | source | Value equals selected row cost plus next-value expectation. |
| `hSol₂` Bellman comparison row `p : ι → ℝ` | source | Every alternative transition row. |
| `hSol₂` Bellman premise `p∈ProbSimplex ι` | standing | Admissibility: each p coordinate is nonnegative and its sum is one. |
| `hSol₂` Bellman minimum inequality against p | source | Selected value is no greater than any admissible row cost. |
| `hSol₂` forward field time `k : ℕ` | source | Every step. |
| `hSol₂` forward field guard `k<N` | source | Finite-horizon range. |
| `hSol₂` forward field state `j : ι` | source | Every destination. |
| `hSol₂` forward equality `m₂ (k+1) j=sum_i m₂ k i * P₂ k i j` | source | Forward stochastic update. |
| `hm₀ : m₀∈ProbSimplex ι` | source | Initial probability law. |
| `hm₀` nonnegativity field `∀ i, 0≤m₀ i` | standing | Nonnegative masses; i ranges over all states. |
| `hm₀` mass field `sum_i m₀ i=1` | standing | Normalization. |
| `hStrictMin` | source | Uniqueness-of-minimizer content of assumption 4 on rows: any attained minimum is strictly better than every distinct row. Global existence is not assumed here; selected minimizers are supplied by the two solutions. |
| `hStrictMin.k : ℕ` | source | Every step. |
| `hStrictMin` guard `k<N` | source | Finite-horizon range. |
| `hStrictMin.i : ι` | source | Every state. |
| `hStrictMin.p₁ : ι → ℝ` | source | Candidate minimizing row. |
| `hStrictMin` premise `p₁∈ProbSimplex ι` | standing | All p₁ coordinates nonnegative, sum one. |
| `hStrictMin.p₂ : ι → ℝ` | source | Competing row. |
| `hStrictMin` premise `p₂∈ProbSimplex ι` | standing | All p₂ coordinates nonnegative, sum one. |
| `hStrictMin.w : ι → ℝ` | source | Every continuation-value vector. |
| `hStrictMin` premise `p₁≠p₂` | source | Strict comparison only for distinct rows. |
| `hStrictMin` minimum premise | source | p₁ cost is at most every admissible q cost. |
| `hStrictMin.q : ι → ℝ` | source | Every comparison row. |
| `hStrictMin` premise `q∈ProbSimplex ι` | standing | All q coordinates nonnegative, sum one. |
| `hMonoF : ∀ k<N, IsLasryLionsMonotoneOn Δ (F k)` | excess | Weak separated-coupling monotonicity differs from source uniform positive coercivity; unrecorded MFG variant. |
| `hMonoF.k : ℕ` | source | Every operative step. |
| `hMonoF` guard `k<N` | source | Finite-horizon range. |
| `hMonoN : IsLasryLionsMonotoneOn Δ uN` | excess | Additional terminal-coupling variant has no verified printed-source/ruling support. |
| `hMonoF` nested first mass vector `m₁` | source | Every probability vector in the coupling comparison. |
| `hMonoF` nested premise `m₁∈Δ` | standing | Nonnegative coordinates, sum one. |
| `hMonoF` nested second mass vector `m₂` | source | Every second probability vector. |
| `hMonoF` nested premise `m₂∈Δ` | standing | Nonnegative coordinates, sum one. |
| `hMonoF` field `0≤sum_i (F k m₁ i-F k m₂ i)(m₁ i-m₂ i)` | excess | Nonnegative pairing replaces source strict coercivity; no additional hidden condition. |
| `hMonoN` nested first mass vector `m₁` | source | Every first probability vector. |
| `hMonoN` nested premise `m₁∈Δ` | standing | Nonnegative coordinates, sum one. |
| `hMonoN` nested second mass vector `m₂` | source | Every second probability vector. |
| `hMonoN` nested premise `m₂∈Δ` | standing | Nonnegative coordinates, sum one. |
| `hMonoN` nonnegative pairing field | excess | Monotonicity of the added terminal map, not a standing assumption of the checked source theorem. |
| Conclusion time `k : ℕ` in density assertion | source | Every time through N. |
| Conclusion guard `k≤N` in density assertion | source | Includes both endpoints. |
| Conclusion time `k : ℕ` in value assertion | source | Every time through N. |
| Conclusion guard `k≤N` in value assertion | source | Includes both endpoints. |

## Source against note and counterexample to an exact-match claim

The note claims an exact match to Section 2.2, Theorem 2, pp.313–314, but the final journal article is absent locally. In the checked authors' preprint the trajectory theorem is Theorem 6, while Theorem 2 concerns uniqueness of a Nash-minimizing matrix under convexity hypotheses. Publication could have renumbered the results, so I do not infer the final numbering from the preprint. The mathematical assumptions also differ: the checked trajectory result uses uniform positive coercivity and a fixed terminal vector, whereas this note uses weak monotonicity, separated costs, and a density-dependent terminal map. `docs/SPEC_CHANGES.md` contains a definition relocation, not a ruling authorizing this theorem-level source identification. The note has neither the project-lemma tag nor a clear declaration that this is a new variant with an independent argument.

Concrete counterexample to equivalence of the hypotheses: take two states, c₀(k,i,p)=p₁²+p₂², F=0, and uN(m)=m. These satisfy strict uniqueness of every attained single-row minimizer and both weak monotonicity conditions. With initial m₀=(1/2,1/2), N=1, both rows P=(1/2,1/2), constant m=m₀, terminal u(1)=(1/2,1/2), and u(0)=(1,1), an actual solution exists. But the source's coercivity condition cannot hold: with F=0 the operator is independent of the density, so its cross-density expression is zero for two distinct probability vectors, whereas gamma times their squared distance is positive for every gamma>0. The terminal map is also not a fixed vector. Thus this example is covered by the note and not by the checked source theorem. It is not a counterexample to the Lean uniqueness theorem, which is valid.

## Note against Lean and independent mathematical check

The literal Statement agrees with `lean/MFG/Uniqueness/FiniteState.lean:329`, including all comparisons of rows, weak (not strict) coupling monotonicity, and the conclusion for every k<=N. The source proof text was inspected. No independent challenge was specified. The note's claim that the definitions are outside Spec is stale: the 23 November entry of `docs/SPEC_CHANGES.md` moved them to `lean/MFG/Spec/FiniteState/Basic.lean`.

Independently, stochastic updates preserve nonnegative mass one. Define D_k=<m₁(k)-m₂(k),u₁(k)-u₂(k)>. Subtract the backward equations and use the forward equations to obtain D_k-D_(k+1) equal to the coupling pairing plus two mass-weighted Bellman gaps. Every term is nonnegative. D_0=0 and terminal monotonicity gives D_N>=0, so all gaps with positive mass vanish. Induct forward from the common m₀: at populated states, equality of a competing-row cost with the selected minimum and strict minimizer uniqueness give equal rows; unpopulated rows contribute zero. Hence the next distributions agree. Once all distributions agree, their terminal values agree, and backward comparison against each selected minimizing row gives equality of values. This proves the concrete statement, including the new monotone-terminal variant, without relying on the citation. It does not supply a missing recorded ruling or change the note's provenance by itself.

## Definitions, vacuity, junk values, and dependencies

`ProbSimplex` is exactly nonnegative coordinates with sum one. `IsMarkovKernel` is precisely row membership in that simplex. `IsDiscreteTimeMFGSolution` includes initial and terminal data, stochasticity, attained Bellman equality, comparison with *every* admissible row, and the forward equation; it does not hide uniqueness or the final conclusion. It does not separately require m>=0, but hm₀ and stochasticity prove it. `IsLasryLionsMonotoneOn` is precisely the nonnegative difference pairing on the supplied set. All carriers are ordinary real function spaces and all bodies use finite sums; representative independence and arbitrary-choice issues do not arise.

The two-state example above demonstrates satisfiability. Empty ι has no probability vector because an empty sum is zero, so hm₀ correctly excludes an empty population model. Singleton ι is meaningful; N=0 gives equal distributions and values directly from the two boundary conditions. These cases justify the finite-algebra extensions in the table. No division, totalized derivative, improper integral, nonmeasurable representative, or zero fallback is used. No constant or existential witness is concluded. Equality concerns the input trajectories only through time N, and is not quotient equality modulo constants because terminal data fix the value level. The omission of a transition-matrix equality from the conclusion is deliberate and does not weaken the advertised density/value uniqueness. The four listed compact-support, duality, vector, and L1 weak-compactness traps are absent.

## Mechanical warnings and verification scope

`python3 tools/mfg.py coherence` printed no target warning, including no nullary-Prop warning. It reported stale built book/status editions (two global errors), three unrelated open GPSM15/GPSM16 tasks, and 388 missing upstream notes. This is a cached-export observation, not a rebuild. No audit or approval command was run.

Verdict: FAIL

The uniqueness statement is mathematically sound and matches Lean, but it is an unacknowledged MFG variant of the source checked here, has unsupported binder changes, and its cited final source is absent from `literature/`. The explicit example separates its assumptions from the source's coercive theorem; no refutation of the Lean proposition is asserted.

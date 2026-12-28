# Fidelity comparison: Continuous-Time-Finite-State-MFG-Unique

Auditor: codex. Date: 2026-11-28.

## Source premises recorded before note body and Lean

Source check before opening note body or Lean: the bibliography entry gomesContinuousTimeFinite2013 exists, but its paper is absent from literature/. Supplementary primary source inspected: https://arxiv.org/pdf/1203.3173, sections 2.6, 2.8, 2.10. This online check does not satisfy the repository requirement to keep a checkable cited copy in literature/. The local GPV source is literature/books/GomesPimentelVoskanyan2016.pdf, section 1.1.5, Theorem 1.3, printed p. 13; it treats continuous-space PDEs, not finite-state ODEs.

Theorem 2 assumes monotone terminal cost (Assumption 1), locally uniform concavity in value differences (Assumption 2), and the quantitative distribution monotonicity of Assumption 3. With fixed horizon and identical initial/terminal data, any two solutions coincide on the entire closed time interval. The local GPV theorem similarly derives uniqueness from a nonpositive derivative of the value-density pairing, strict coupling monotonicity, and uniqueness of the remaining Hamilton–Jacobi equation.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| ι : Type* | typing | State indexing type. |
| [Fintype ι] | source | Finite states. |
| H₀ : ℝ → ι → (ι → ℝ) → ℝ | ruled | plan.md section 7, Review rules, decision of 22 November 2026: explicitly described separated, whole-space-extension restriction. |
| Q : ℝ → ι → (ι → ℝ) → ι → ℝ | ruled | plan.md section 7, decision of 22 November 2026: the note explicitly restricts to rates independent of density. |
| F : ℝ → (ι → ℝ) → ι → ℝ | source | Running coupling. |
| m₀ : ι → ℝ | source | Common initial distribution; simplex membership follows from hm₁ at zero. |
| uT : (ι → ℝ) → ι → ℝ | source | Common terminal cost. |
| T : ℝ | source | Finite horizon. |
| u₁ : ℝ → ι → ℝ | source | First value trajectory. |
| m₁ : ℝ → ι → ℝ | source | First distribution trajectory. |
| u₂ : ℝ → ι → ℝ | source | Second value trajectory. |
| m₂ : ℝ → ι → ℝ | source | Second distribution trajectory. |
| hT : 0 ≤ T | source | Includes the direct endpoint case T=0. |
| hSol₁ | source | First trajectory satisfies both equations and boundary data. |
| hSol₂ | source | Second trajectory satisfies the same equations and data. |
| hSol₁ initial equality | source | m₁(0)=m₀. |
| hSol₁ terminal equality | source | u₁(T)=uT(m₁(T)). |
| hSol₁ HJ derivative clause | source | u₁ prime = H₀(stateDiff u₁)-F(m₁). |
| hSol₁ forward derivative clause | source | m₁ prime is the incoming-rate sum. |
| hSol₂ initial equality | source | m₂(0)=m₀. |
| hSol₂ terminal equality | source | u₂(T)=uT(m₂(T)). |
| hSol₂ HJ derivative clause | source | u₂ prime = H₀(stateDiff u₂)-F(m₂). |
| hSol₂ forward derivative clause | source | m₂ prime is the incoming-rate sum. |
| t in each of the four derivative clauses | source | Every time. |
| t ∈ Icc 0 T in each derivative clause | source | Closed-horizon restriction. |
| i in each derivative clause | source | Every state. |
| s in each differentiated scalar trajectory | typing | Dummy differentiation variable. |
| j in each incoming-rate sum | typing | Finite summation index. |
| hm₁ | source | First trajectory belongs to ProbSimplex at each horizon time. |
| hm₂ | source | Second trajectory belongs to ProbSimplex at each horizon time. |
| ProbSimplex nonnegativity for m₁ | source | For every i, m₁_i>=0. |
| ProbSimplex mass for m₁ | source | sum_i m₁_i=1. |
| ProbSimplex nonnegativity for m₂ | source | For every i, m₂_i>=0. |
| ProbSimplex mass for m₂ | source | sum_i m₂_i=1. |
| hMarkov | source | Generator condition at every time and momentum. |
| p in hMarkov | source | Every momentum vector. |
| IsMarkovRateMatrix off-diagonal clause | source | For every j,i with j≠i, Q_ji>=0. |
| IsMarkovRateMatrix row-sum clause | source | For every j, sum_i Q_ji=0. |
| hConvex | ruled | plan.md section 7, Review rules, decision of 22 November 2026: stronger full-row supporting-slope hypothesis is explicitly disclosed in Statement and Fidelity. |
| j in hConvex | source | Every base state. |
| p₁ in hConvex | source | Every first momentum vector. |
| p₂ in hConvex | source | Every comparison momentum vector. |
| i in hConvex sum | typing | Finite coordinate summation. |
| hMonoF | source | Strict monotonicity pairing for running cost, as in local GPV section 1.1.5. |
| hMonoT | source | Non-strict terminal monotonicity. |
| K = ProbSimplex ι in monotonicity predicates | standing | Population domain. |
| a in each monotonicity predicate | source | Every first probability vector. |
| a ∈ K | source | First population constraint. |
| b in each monotonicity predicate | source | Every second probability vector. |
| b ∈ K | source | Second population constraint. |
| a ≠ b in strict running monotonicity | source | Strict positivity only for distinct vectors. |
| running cost pairing > 0 | source | Strict Lasry–Lions pairing. |
| terminal cost pairing ≥ 0 | source | Non-strict Lasry–Lions pairing. |
| t and t ∈ Icc 0 T in hm₁, hm₂, hMarkov, hConvex, hMonoF | source | Each hypothesis is universal throughout the closed horizon. |
| stateDiff base state and coordinate | source | stateDiff(v,j)_i=v_i-v_j; no extra field. |
| t and t ∈ Icc 0 T in each conclusion | source | Equality everywhere on the closed horizon, not merely a.e. or modulo constants. |

## Comparison and checks

Source → note: `literature/` contains the GPV book, whose Theorem 1.3 is a continuous-space PDE uniqueness result. It does not contain the cited Gomes–Mohr–Souza 2013 journal paper. The supplemental primary preprint is linked above, but its numbering differs from the journal locator in the note; it is not a substitute for checking the exact cited edition. The note itself admits that its match with the 2013 theorem has not been checked. Under plan.md section 7's requirement for checkable local source evidence, a fidelity PASS cannot certify that correspondence. This is an evidence/source-correspondence failure, not a refutation of the Lean theorem.

The note now clearly discloses its stronger whole-space supporting-row assumption both in the Statement and in Fidelity. I apply the 22 November restricted-statement ruling: hConvex is ruled, not excess. Separation of the running coupling and density-independent rates are explicit. The result must not count as unrestricted coverage of the cited source theorem. A local copy and an exact source-to-restricted-statement mapping would resolve the remaining citation issue; this comparison does not require restoring strict convexity or time continuity merely because a source uses them.

Note → Lean: the full signature at `lean/MFG/Uniqueness/FiniteState.lean:620–636` agrees clause by clause. The project predicates are expanded in the table: neither a probability assumption nor the Markov off-diagonal condition is silently omitted. The weaker standalone solution predicate is safely supplemented here by the simplex and generator assumptions. No zero-argument Prop is assumed.

Independent proof sketch of the actual statement: for T>0 define g=sum_i (u₁_i-u₂_i)(m₁_i-m₂_i). The two ODEs and row sums give g'=-(C_F+B₁+B₂), where C_F is the running monotonicity pairing and B₁,B₂ are the two hConvex remainders weighted by nonnegative masses. All are nonnegative. Since g(0)=0 and g(T)>=0, the derivative sign makes g identically zero; unique differentiation within a nondegenerate closed interval gives C_F=0 and strict monotonicity gives m₁=m₂, including endpoints. For the values, use a strict barrier for the backward equation. At a maximum of a difference of value components, each state-difference difference is nonpositive. The full supporting-row inequality and nonnegative off-diagonal rates give the comparison sign. A vanishing barrier gives u₁<=u₂ from the equal terminal data, and swapping solutions gives equality. This uses no integrability or time-uniform rate bound. For T=0 both equalities follow immediately from the shared endpoint data. The checked proof text uses this argument, rather than hiding uniqueness as a premise.

Concrete counterexample to an unqualified full-source-coverage reading, not to the theorem: with two states, fix base state 0, let H₀(p)=max(-p_1,0)^2/2, Q_01(p)=max(-p_1,0), Q_00=-Q_01. This is a usual convex control Hamiltonian on differences with Markov rates. At p₁=(0,-1), p₂=(1,-1), its H₀ difference is zero and the Q pairing is -1, so the full hConvex inequality says 0<=-1. Thus that ordinary representation is excluded. The note now acknowledges this very restriction; replacing H₀(p) by its translation-invariant extension H₀(p-p_0*1) repairs this example. The counterexample demonstrates why source coverage cannot be inferred merely from the headline. There is no asserted counterexample to the explicitly restricted conclusion.

Witness/constant dependencies: the conclusion is exact equality of the two supplied trajectories on [0,T], with no existential constants, no additive gauge freedom and no dependence on epsilon-dependent choices. The proof does not infer a weakly convergent subsequence from L1 boundedness. With a nonempty finite type, choose Q=0, H₀=0, F(m)=m, uT=0, a constant probability m, and u(t)=(T-t)m; all assumptions hold. If the state type is empty, the simplex hypotheses are unsatisfiable, which is a transparent degenerate case, not the proof mechanism. There are no totalized integrals or fderiv calls; HasDerivWithinAt prevents junk derivatives for T>0. All hypotheses are mathematically readable. The exact source correspondence, not mathematical plausibility, remains the reason for FAIL.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: no warning for this note or its named declarations, including no no-argument `Prop` warning. The command reported two unrelated stale built book editions, five unrelated open-task warnings and an aggregate upstream-note backlog. This is a source/statement audit, not a fresh build or proof receipt. No challenge was assigned. No other auditor's comparison or audit fixture was read.

Verdict: FAIL — source correspondence to the cited 2013 journal theorem cannot be certified from literature/; the explicitly restricted mathematical theorem itself passes the checks below.

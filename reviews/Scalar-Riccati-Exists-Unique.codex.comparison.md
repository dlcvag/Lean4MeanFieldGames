# Fidelity comparison: Scalar-Riccati-Exists-Unique

Auditor: codex.

## Premises recorded before reading Lean

The note has `sources: []`, the `project-lemma` tag, and an explicit declaration that no printed source states this result. There is therefore no source passage or bibliography citation to reconstruct or verify in `literature/`. The applicable authority is the project-lemma ruling in plan.md section 7, “Restricted statements and project lemmas”. The following intended mathematical contract was recorded from the note before opening its Lean or challenge; it is not attributed to a printed source.

For every real theta and T > 0, impose sqrt(|theta|) T < pi/2 if theta < 0. Seek a real function P, smooth on [0,T], solving P' = P^2 - theta with P(T)=0, with derivatives taken within the interval. Every competing solution Q agrees with P only on [0,T]. For every t in that interval give the tanh, negative-tan, or zero formula, its weak sign, its strict sign before T, and the upper bound sqrt(theta) in the positive regime.

Verdict: PASS — the four targets state the intended terminal problem, interval uniqueness, formulas and signs, with no extra premise or fallback-value loophole.

## Source against note; note against Lean

The note discloses its project-lemma status and cites no printed source. The contracts at `lean/MFG/LinearQuadratic/ScalarRiccatiVariance.lean:539`, `:552`, `:567`, and `:582` match `Challenges/MFG/LinearQuadratic/ScalarRiccati.lean:27`, `:37`, `:45`, and `:53`. The witness is smooth on [0,T]; competitors need only solve the within-derivative equation and terminal condition. Uniqueness is `EqOn`, not equality of arbitrary extensions to the real line. The zero case substitutes theta=0 rather than adding an equality binder. Strict signs exclude T; weak signs and the positive-case upper bound include T.

## Binder classification

There is no printed source. Substantive parameters and hypotheses below are authorized by the project-lemma ruling, with the independent proof sketch below as its required justification. Dummy variables alone are classified as typing. No target uses a project-defined structure or bundle; there are no hidden fields.

### scalar_riccati_exists_unique

| Binder or hypothesis | Classification |
|---|---|
| `θ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hT : 0 < T` | ruled (plan.md section 7, project-lemma ruling) |
| `hκ : θ < 0 → sqrt(abs θ) * T < π/2` | ruled (plan.md section 7, project-lemma ruling) |
| `θ < 0` inside hκ | ruled (plan.md section 7, project-lemma ruling) |
| `∃ P : ℝ → ℝ` — witness | ruled (plan.md section 7, project-lemma ruling) |
| `ContDiffOn ℝ ∞ P (Icc 0 T)` — witness property | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the witness equation | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` in the witness equation | ruled (plan.md section 7, project-lemma ruling) |
| The witness within-derivative equation | ruled (plan.md section 7, project-lemma ruling) |
| `P T = 0` | ruled (plan.md section 7, project-lemma ruling) |
| `∀ Q : ℝ → ℝ` — competitor | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the competitor equation | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` in the competitor equation | ruled (plan.md section 7, project-lemma ruling) |
| The competitor within-derivative hypothesis | ruled (plan.md section 7, project-lemma ruling) |
| `Q T = 0` — competitor hypothesis | ruled (plan.md section 7, project-lemma ruling) |
| The point quantified by `EqOn Q P (Icc 0 T)` | ruled (plan.md section 7, project-lemma ruling) |
| The interval membership premise in that EqOn | ruled (plan.md section 7, project-lemma ruling) |


### scalar_riccati_of_pos

| Binder or hypothesis | Classification |
|---|---|
| `θ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hT : 0 < T` | ruled (plan.md section 7, project-lemma ruling) |
| `Q : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hQ` — within-derivative Riccati equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hQ | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hQ | ruled (plan.md section 7, project-lemma ruling) |
| `hQT : Q T = 0` | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| `hθ : 0 < θ` | ruled (plan.md section 7, project-lemma ruling) |
| `t < T` — strict-sign premise | ruled (plan.md section 7, project-lemma ruling) |


### scalar_riccati_of_neg

| Binder or hypothesis | Classification |
|---|---|
| `θ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hT : 0 < T` | ruled (plan.md section 7, project-lemma ruling) |
| `Q : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hQ` — within-derivative Riccati equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hQ | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hQ | ruled (plan.md section 7, project-lemma ruling) |
| `hQT : Q T = 0` | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| `hθ : θ < 0` | ruled (plan.md section 7, project-lemma ruling) |
| `t < T` — strict-sign premise | ruled (plan.md section 7, project-lemma ruling) |
| `hκ : sqrt(-θ) * T < π/2` | ruled (plan.md section 7, project-lemma ruling) |


### scalar_riccati_of_zero

| Binder or hypothesis | Classification |
|---|---|
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hT : 0 < T` | ruled (plan.md section 7, project-lemma ruling) |
| `Q : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hQ` — within-derivative Riccati equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hQ | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hQ | ruled (plan.md section 7, project-lemma ruling) |
| `hQT : Q T = 0` | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |

## Independent proof and witness dependence

Set k=sqrt(abs(theta)). For theta>0 choose P(t)=k tanh(k(T-t)); differentiation gives P'=k²(tanh²-1)=P²-theta. For theta<0 choose P(t)=-k tan(k(T-t)); differentiation gives P'=k²(1+tan²)=P²-theta. For theta=0 choose zero. Each has P(T)=0. The negative-case bound places all arguments in [0,pi/2), with a neighborhood free of poles, proving smoothness on [0,T]. The other formulas are smooth without a horizon restriction.

For uniqueness put D=Q-P and a=Q+P. Within differentiability gives continuity on [0,T]. In the interior D'=aD, so F(t)=D(t) exp(integral_t^T a) has derivative zero. The mean value theorem and endpoint continuity make F constant on [0,T]. Since F(T)=0 and the exponential is positive, Q=P there. The tanh and tan signs give the range assertions; tanh(u)<1 gives the positive-case upper bound. This argument uses no behavior outside the interval.

The witness P depends only on theta,T and is chosen before the universal Q. No arbitrary constant, competitor-dependent choice, or unique global extension is claimed.

## Definitions, vacuity, junk values and strength

Body: PASS. The target writes the ODE and formulas explicitly. The proof helper `scalarRiccati` at `lean/MFG/LinearQuadratic/ScalarRiccati.lean:160` has exactly the three intended branches; `riccatiRate` at line 87 is sqrt(abs(theta)), and `RiccatiAdmissible` at line 114 is T>0 with the conditional horizon bound. Carrier/type: PASS, real functions with interval-local properties. Representative independence: PASS, no quotient. Characterization: PASS on the admissible interval, without claiming a classical solution at poles elsewhere. Arbitrary choice: PASS, an explicit witness, no selected default solution.

Nonvacuous examples are theta=0,T=1,P=0; theta=1,T=1,P(t)=tanh(1-t); and theta=-1,T=1,P(t)=-tan(1-t), since 1<pi/2. Square roots have nonnegative radicands. Cosh is positive, and the relevant cosine is positive. `HasDerivWithinAt` asserts differentiability, not just an equality involving totalized `deriv`. The uniqueness integrals are of continuous functions on compact intervals.

At the excluded negative horizon equality kT=pi/2 the classical solution has a pole at time zero, so allowing Lean's tangent fallback there would be wrong. Theta=0 is separately included. T>0 specifies a nondegenerate terminal problem; T=0 would only constrain the value on a singleton. These are readable equations and full claims about arbitrary solutions, not just evaluations of a preferred formula. No matrix Riccati or stochastic verification theorem is claimed.

## Mechanical evidence and audit scope

The existing export was checked current against this checkout's inputs. The exported production and challenge signatures agree for every target of this note. The existing challenge-check record lists every one as passed and none unproved. This is existing compiled evidence, not a fresh build or kernel replay by this audit.

The statement-warning routine used by `mfg.py coherence`, `coherence.disguised_theorems`, was run directly against these notes and the current export. It returned no warnings. Each target's local statement closure contains only the target theorem: no project-defined argument-free `Prop`, concealed premise, or bundle. This targeted check does not claim that the entire project's coherence gate passes.

Known traps concerning compact support on restricted measures, L-infinity duality, unsupported vector targets, and weak compactness from L1 boundedness do not enter this statement. The differential endpoints and algebraic degeneracies relevant here are discussed above. Euclidean targets have their actual finite-dimensional real inner-product structure.

No other system's comparison or seeded-test fixture was read. No audit or approval was recorded. Only the requested comparison files were edited.

The full `mfg.py coherence` check was then run against the confirmed-current export, without rebuilding or writing. It returned exit 0: 1620 notes, 0 problems. It emitted this workflow warning for the note: `Scalar-Riccati-Exists-Unique is proved, but task LQ-SCALAR-RICCATI is claimed`. This records an unclosed task, not a mathematical hypothesis, hidden proposition, or statement mismatch; it does not change this fidelity verdict. The task was left unchanged as required.

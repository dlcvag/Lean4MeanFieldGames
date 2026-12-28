# Fidelity comparison: Quadratic-HJB-Ansatz-Coefficient-ODEs

Auditor: codex.

## Premises recorded before reading Lean

The note has `sources: []`, the `project-lemma` tag, and an explicit declaration that no printed source states this result. There is therefore no source passage or bibliography citation to reconstruct or verify in `literature/`. The applicable authority is the project-lemma ruling in plan.md section 7, “Restricted statements and project lemmas”. The following intended mathematical contract was recorded from the note before opening its Lean or challenge; it is not attributed to a printed source.

For every natural d >= 1, real t0,T,nu, real coefficient functions P,gamma,c0,c2, and Euclidean vector functions beta,v,c1, assume P,beta,gamma differentiable at every t in [t0,T], two-sided even at endpoints. The polynomial V=(P/2)||x||^2+<beta,x>+gamma satisfies the displayed HJB equation for every t in [t0,T] and every x iff all three coefficient ODEs hold there. Spatial Laplacian means trace of the derivative of the gradient. Separately, for every terminal T, V(T,x)=0 for all x iff P(T)=0, beta(T)=0, gamma(T)=0. No time ordering, positive diffusion, or stochastic verification theorem is asserted.

Verdict: PASS — the equivalences faithfully express HJB coefficient matching and the zero terminal polynomial; differentiability and positive dimension prevent the relevant fallback and degeneracy failures.

## Source against note; note against Lean

The project-lemma status is explicit, and the note excludes stochastic verification. `lean/MFG/LinearQuadratic/QuadraticHJBAnsatz.lean:313` and `:332` match `Challenges/MFG/LinearQuadratic/QuadraticHJBAnsatz.lean:24` and `:43`. The residual is written out with actual spatial gradient, trace of its derivative, and time derivative at fixed x. The drift sign, diffusion term nu*d*P, half factor and all three ODEs agree with the note. The terminal theorem requires no differentiability, appropriately for a polynomial identity at one time.

## Binder classification

There is no printed source. Substantive parameters and hypotheses are classified under the project-lemma ruling, justified by the independent proof below. Dummy variables alone are typing. No target uses a project-defined structure or bundle, so there are no hidden fields.

### quadratic_hjb_iff

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `hd : 0 < d` | ruled (plan.md section 7, project-lemma ruling) |
| `t₀ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `ν : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `v : ℝ → EuclideanSpace ℝ (Fin d)` | ruled (plan.md section 7, project-lemma ruling) |
| `c₁ : ℝ → EuclideanSpace ℝ (Fin d)` | ruled (plan.md section 7, project-lemma ruling) |
| `c₀ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `c₂ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `P : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `γ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `β : ℝ → EuclideanSpace ℝ (Fin d)` | ruled (plan.md section 7, project-lemma ruling) |
| `hP` — P differentiable at every interval point | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc t₀ T` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `hβ` — beta differentiable at every interval point | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hβ | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc t₀ T` inside hβ | ruled (plan.md section 7, project-lemma ruling) |
| `hγ` — gamma differentiable at every interval point | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hγ | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc t₀ T` inside hγ | ruled (plan.md section 7, project-lemma ruling) |
| `let V := fun t x => (1/2)*P t*‖x‖² + inner (β t) x + γ t` | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the HJB side | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc t₀ T` in the HJB side | ruled (plan.md section 7, project-lemma ruling) |
| `x : EuclideanSpace ℝ (Fin d)` in the HJB side | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the ODE side | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc t₀ T` in the ODE side | ruled (plan.md section 7, project-lemma ruling) |

| Binder or hypothesis | Classification |
|---|---|
| `t` in V — dummy time variable | typing |
| `x` in V — dummy spatial variable | typing |
| `s : ℝ` in `fun s => V s x` | typing |


### quadratic_value_terminal_iff

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `hd : 0 < d` | ruled (plan.md section 7, project-lemma ruling) |
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `P : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `γ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `β : ℝ → EuclideanSpace ℝ (Fin d)` | ruled (plan.md section 7, project-lemma ruling) |
| `x : EuclideanSpace ℝ (Fin d)` — terminal spatial quantifier | ruled (plan.md section 7, project-lemma ruling) |

## Independent proof and dependence

At fixed x, V_t=(P'/2)||x||²+<beta',x>+gamma'. At fixed t, grad V=P x+beta, whose derivative is P times the identity, with trace dP. Expanding the squared gradient gives residual a||x||²+<B,x>+c, where a=(P²-P')/2-c2, B=P beta-P v-c1-beta', and c=||beta||²/2-<beta,v>-nu d P-c0-gamma'.

If this polynomial vanishes for every x, setting x=0 gives c=0. Values at e and -e for a unit coordinate vector give a=0; such a vector exists because d>0. Then x=B gives ||B||²=0, hence B=0. Conversely zero coefficients give zero residual. Solving these three equations yields exactly the three ODEs. Apply the same polynomial argument at T to P(T)/2,beta(T),gamma(T) for the terminal iff.

No solution existence, constant, or control is asserted. Every prescribed collection of coefficient functions is covered, with no regularity needed for c0,c2,c1,v. V depends only on P,beta,gamma and its two arguments.

## Definition checks and junk values

Body: PASS for V, literally the note's polynomial. Carrier/type: PASS, real time and finite-dimensional real Euclidean space with real values. Representative independence: PASS, no quotient. Characterization: PASS, the residual is the actual differential expression, not a symbol defined to mean the desired ODEs. Arbitrary choice: PASS, explicit V and no `Classical.choose`.

The helpers `quadraticValue` and `isotropicHJBResidual` at `lean/MFG/LinearQuadratic/QuadraticHJBAnsatz.lean:51` and `:58` have these same bodies. The unrestricted residual for a nonsmooth V would contain totalized derivatives; the audited theorem substitutes a spatial polynomial and explicitly assumes two-sided time differentiability of P,beta,gamma. Thus `deriv`, `gradient`, and `fderiv` all have their classical meanings here. Beta has a legitimate vector derivative in a real finite-dimensional normed space; the trace is an endomorphism trace. The only division is by 2.

## Vacuity, endpoints and target strength

Take d=1,t0=0,T=1 and all coefficient functions zero to realize both sides. A nonzero example is P=1,beta=gamma=v=c1=0,c2=1/2,c0=-nu*d: all three ODEs and the residual vanish for arbitrary nu. For t0>T both sides are empty and correctly equivalent; the preceding nonempty witnesses show the result is not merely vacuous. For t0=T it asserts coefficient matching at one time with genuine two-sided derivatives.

Positive dimension is necessary. With d=0,P=1,beta=gamma=0 the terminal polynomial vanishes although P(T) is not zero. With nu=c0=c1=c2=v=0 also, the HJB residual vanishes in dimension zero while its P equation would say 0=1. The hd premise excludes these failures. Positive nu is unnecessary for the algebraic equivalence; no diffusion existence for negative nu is claimed. The note clearly specifies the differentiability convention and control-theoretic scope. This is a full iff for the genuine HJB expression, not just a sufficient coefficient calculation.

## Mechanical evidence and audit scope

The existing export was checked current against this checkout's inputs. The exported production and challenge signatures agree for every target of this note. The existing challenge-check record lists every one as passed and none unproved. This is existing compiled evidence, not a fresh build or kernel replay by this audit.

The statement-warning routine used by `mfg.py coherence`, `coherence.disguised_theorems`, was run directly against these notes and the current export. It returned no warnings. Each target's local statement closure contains only the target theorem: no project-defined argument-free `Prop`, concealed premise, or bundle. This targeted check does not claim that the entire project's coherence gate passes.

Known traps concerning compact support on restricted measures, L-infinity duality, unsupported vector targets, and weak compactness from L1 boundedness do not enter this statement. The differential endpoints and algebraic degeneracies relevant here are discussed above. Euclidean targets have their actual finite-dimensional real inner-product structure.

No other system's comparison or seeded-test fixture was read. No audit or approval was recorded. Only the requested comparison files were edited.

The full `mfg.py coherence` check was then run against the confirmed-current export, without rebuilding or writing. It returned exit 0: 1620 notes, 0 problems. It emitted this workflow warning for the note: `Quadratic-HJB-Ansatz-Coefficient-ODEs is proved, but task LQ-ISOTROPIC-QUADRATIC-HJB is claimed`. This records an unclosed task, not a mathematical hypothesis, hidden proposition, or statement mismatch; it does not change this fidelity verdict. The task was left unchanged as required.

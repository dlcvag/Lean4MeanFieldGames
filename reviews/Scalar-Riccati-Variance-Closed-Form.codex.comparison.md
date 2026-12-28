# Fidelity comparison: Scalar-Riccati-Variance-Closed-Form

Auditor: codex.

## Premises recorded before reading Lean

The note has `sources: []`, the `project-lemma` tag, and an explicit declaration that no printed source states this result. There is therefore no source passage or bibliography citation to reconstruct or verify in `literature/`. The applicable authority is the project-lemma ruling in plan.md section 7, “Restricted statements and project lemmas”. The following intended mathematical contract was recorded from the note before opening its Lean or challenge; it is not attributed to a printed source.

For every real theta, nu, initial variance Sigma0 and T > 0, every natural d, and every pair P,Sigma solving the terminal Riccati and initial variance equations on [0,T] with within derivatives, determine Sigma(t) for all t in [0,T]. Split theta positive, zero and negative, imposing sqrt(-theta) T < pi/2 in the negative case. The formulas are Sigma0 times the squared cosh/cos ratio plus (2 nu d / kappa) times sinh/sin(kappa t) times the remaining cosh/cos ratio, or Sigma0 + 2 nu d t. No positivity of nu or Sigma0 is needed for these identities.

Verdict: PASS — the three formulas match the initial-value problem for arbitrary solution pairs, including signed data and the zero-parameter regime.

## Source against note; note against Lean

The note openly states a project lemma. The targets at `lean/MFG/LinearQuadratic/ScalarRiccatiVariance.lean:622`, `:637`, and `:648` match `Challenges/MFG/LinearQuadratic/ScalarRiccati.lean:76`, `:88`, and `:96`. No sign assumption on nu or sigma0 is added. Dimension is a natural number coerced to a real factor; the initial value is at 0. The ratio is squared only in the initial-data term. The noise term has factor 2 nu d/k and one remaining cosh/cos factor, precisely as in the note. The zero case substitutes theta=0.

## Binder classification

There is no printed source. Substantive parameters and hypotheses below are authorized by the project-lemma ruling, with the independent proof sketch below as its required justification. Dummy variables alone are classified as typing. No target uses a project-defined structure or bundle; there are no hidden fields.

### scalar_riccati_variance_of_pos

| Binder or hypothesis | Classification |
|---|---|
| `θ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `ν : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `σ₀ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `hT : 0 < T` | ruled (plan.md section 7, project-lemma ruling) |
| `P : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `σ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hP` — within-derivative Riccati equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `hPT : P T = 0` | ruled (plan.md section 7, project-lemma ruling) |
| `hσ₀ : σ 0 = σ₀` | ruled (plan.md section 7, project-lemma ruling) |
| `hσ` — within-derivative variance equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hσ | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hσ | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| `hθ : 0 < θ` | ruled (plan.md section 7, project-lemma ruling) |


### scalar_riccati_variance_of_zero

| Binder or hypothesis | Classification |
|---|---|
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `ν : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `σ₀ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `hT : 0 < T` | ruled (plan.md section 7, project-lemma ruling) |
| `P : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `σ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hP` — within-derivative Riccati equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `hPT : P T = 0` | ruled (plan.md section 7, project-lemma ruling) |
| `hσ₀ : σ 0 = σ₀` | ruled (plan.md section 7, project-lemma ruling) |
| `hσ` — within-derivative variance equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hσ | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hσ | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |


### scalar_riccati_variance_of_neg

| Binder or hypothesis | Classification |
|---|---|
| `θ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `ν : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `σ₀ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `hT : 0 < T` | ruled (plan.md section 7, project-lemma ruling) |
| `P : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `σ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hP` — within-derivative Riccati equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `hPT : P T = 0` | ruled (plan.md section 7, project-lemma ruling) |
| `hσ₀ : σ 0 = σ₀` | ruled (plan.md section 7, project-lemma ruling) |
| `hσ` — within-derivative variance equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hσ | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hσ | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` in the conclusion | ruled (plan.md section 7, project-lemma ruling) |
| `hθ : θ < 0` | ruled (plan.md section 7, project-lemma ruling) |
| `hκ : sqrt(-θ) * T < π/2` | ruled (plan.md section 7, project-lemma ruling) |

## Independent proof and dependence

Write A=nu d and Phi(t)=exp(-integral_0^t P)>0. The ODE gives (sigma/Phi²)'=2A/Phi². Integration yields sigma(t)=Phi(t)²[sigma0+2A integral_0^t Phi(s)^(-2) ds]. Within derivatives imply endpoint continuity, so the interior calculus extends to the closed interval. Applying the same calculation to the difference proves uniqueness.

For theta>0 put k=sqrt(theta), a=kT, b=k(T-t). Substitute Phi(s)=cosh(k(T-s))/cosh(a). The noise contribution becomes (2A/k)cosh(b)²[tanh(a)-tanh(b)]. The identity tanh(a)-tanh(b)=sinh(a-b)/(cosh(a)cosh(b)) gives the target. For theta<0 replace cosh,sinh,tanh by cos,sin,tan, using tan(a)-tan(b)=sin(a-b)/(cos(a)cos(b)); the noise sign remains positive. For theta=0, P=0 by uniqueness and sigma=sigma0+2At.

The result depends only on theta,T,nu,d,sigma0,t, not on extensions of P or sigma outside the interval. No integration constant is left free: the initial value fixes it.

## Definitions, vacuity, junk values and strength

Body: PASS, literal closed forms and genuine derivative predicates. Carrier/type: PASS, real trajectories; d is natural and no probability-law bundle is hidden. Representative independence: PASS, no quotient. Characterization: PASS, the formulas solve the initial equation, and uniqueness identifies every allowed sigma with them. Arbitrary choice: PASS, no selected witness or junk branch. The helper `scalarRiccatiVariance` at `lean/MFG/LinearQuadratic/ScalarRiccatiVariance.lean:42` is the same variation-of-constants expression, whose integrands are continuous on the admissible interval.

For nonzero theta, k>0. Cosh(kT)>0, and in the negative case 0<kT<pi/2 implies cos(kT)>0 and excludes poles throughout the integration interval. The zero case never divides by k. At t=0 each formula returns sigma0; at t=T each remains finite. Signed nu and sigma0 are legitimate algebraic data, even when they do not describe a probabilistic variance.

A concrete witness is theta=0,T=1,d=1,nu=1,sigma0=0,P=0,sigma(t)=2t. For theta=1 or -1,T=1, the corresponding explicit P and the displayed sigma formula differentiate to the two ODEs for arbitrary nu,sigma0. If d=0 or nu=0 the noise term disappears but the transported initial term remains. These are complete formulas for every admitted solution, not merely an evaluation of a definition, and do not claim matrix covariance or stochastic existence.

## Mechanical evidence and audit scope

The existing export was checked current against this checkout's inputs. The exported production and challenge signatures agree for every target of this note. The existing challenge-check record lists every one as passed and none unproved. This is existing compiled evidence, not a fresh build or kernel replay by this audit.

The statement-warning routine used by `mfg.py coherence`, `coherence.disguised_theorems`, was run directly against these notes and the current export. It returned no warnings. Each target's local statement closure contains only the target theorem: no project-defined argument-free `Prop`, concealed premise, or bundle. This targeted check does not claim that the entire project's coherence gate passes.

Known traps concerning compact support on restricted measures, L-infinity duality, unsupported vector targets, and weak compactness from L1 boundedness do not enter this statement. The differential endpoints and algebraic degeneracies relevant here are discussed above. Euclidean targets have their actual finite-dimensional real inner-product structure.

No other system's comparison or seeded-test fixture was read. No audit or approval was recorded. Only the requested comparison files were edited.

The full `mfg.py coherence` check was then run against the confirmed-current export, without rebuilding or writing. It returned exit 0: 1620 notes, 0 problems. It emitted no warning for this note.

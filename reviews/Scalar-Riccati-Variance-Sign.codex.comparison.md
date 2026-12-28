# Fidelity comparison: Scalar-Riccati-Variance-Sign

Auditor: codex.

## Premises recorded before reading Lean

The note has `sources: []`, the `project-lemma` tag, and an explicit declaration that no printed source states this result. There is therefore no source passage or bibliography citation to reconstruct or verify in `literature/`. The applicable authority is the project-lemma ruling in plan.md section 7, “Restricted statements and project lemmas”. The following intended mathematical contract was recorded from the note before opening its Lean or challenge; it is not attributed to a printed source.

For every real theta, T > 0, natural d, nu >= 0, Sigma0 >= 0, and every solution pair P,Sigma of the Riccati and variance equations on [0,T], assume the subcritical negative-theta horizon. The conclusion is nonnegativity everywhere on [0,T], and, under the additional nu > 0 and d > 0, positivity for every t in (0,T]. Zero time and degenerate noise must remain allowed in the weak conclusion.

Verdict: PASS — the weak and strict sign conclusions have the correct distinct assumptions and time intervals, including the degenerate-noise cases.

## Source against note; note against Lean

The note discloses a project lemma. `lean/MFG/LinearQuadratic/ScalarRiccatiVariance.lean:665` matches `Challenges/MFG/LinearQuadratic/ScalarRiccati.lean:109`. The outer assumptions are nu≥0 and sigma0≥0; nu>0 and d>0 are premises only of the second conjunct. Nonnegativity includes 0,T; positivity excludes 0 and includes T. The horizon restriction is conditional on theta<0. There is no hidden strict positivity of initial variance.

## Binder classification

There is no printed source. Substantive parameters and hypotheses are classified under the project-lemma ruling, justified by the independent proof below. Dummy variables alone are typing. No target uses a project-defined structure or bundle, so there are no hidden fields.

### scalar_riccati_variance_nonneg_pos

| Binder or hypothesis | Classification |
|---|---|
| `θ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `ν : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `σ₀ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `hT : 0 < T` | ruled (plan.md section 7, project-lemma ruling) |
| `hκ : θ < 0 → sqrt(abs θ) * T < π/2` | ruled (plan.md section 7, project-lemma ruling) |
| `θ < 0` inside hκ | ruled (plan.md section 7, project-lemma ruling) |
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
| `hν : 0 ≤ ν` | ruled (plan.md section 7, project-lemma ruling) |
| `hσ₀nn : 0 ≤ σ₀` | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the first conjunct | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` in the first conjunct | ruled (plan.md section 7, project-lemma ruling) |
| `0 < ν` — strict conclusion premise | ruled (plan.md section 7, project-lemma ruling) |
| `0 < d` — strict conclusion premise | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the second conjunct | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Ioc 0 T` in the second conjunct | ruled (plan.md section 7, project-lemma ruling) |

## Independent proof and dependence

Within differentiability implies P is continuous on [0,T]. Put Phi(t)=exp(-integral_0^t P)>0. Differentiating sigma/Phi² and integrating gives sigma(t)=Phi(t)²[sigma0+2 nu d integral_0^t Phi(s)^(-2) ds]. For t≥0 both summands in brackets are nonnegative. If nu>0,d>0,t>0, the integrand is continuous and strictly positive, so the integral and its coefficient are positive. Multiplication by Phi(t)² preserves positivity. Endpoint continuity follows from the within-derivative hypotheses.

This argument works for any continuous P. Here the Riccati assumptions specify the stated application and ensure admissible solutions exist; they do not hide the sign conclusion. There are no existential constants or new witnesses. The assertion covers every admitted P,sigma and is independent of their extensions outside [0,T].

## Definitions, vacuity, junk values and strength

Body: PASS, literal real inequalities for arbitrary sigma. Carrier/type: PASS, d is natural, hence nonnegative when coerced to a real. Representative independence: PASS, no quotient. Characterization: PASS, these are sufficient sign conditions, without a claimed converse or probability law. Arbitrary choice: PASS, no fallback or chosen solution enters. No project-defined predicate occurs in the statement closure.

The exponential is strictly positive; its inverse square is continuous on the compact interval. Thus the integral used in the proof is genuine, and strictly positive for t>0. The target has neither division nor totalized derivatives. The negative-theta horizon excludes poles; theta=0 has no horizon restriction beyond T>0.

For nonvacuity take theta=0,T=1,nu=1,d=1,sigma0=0,P=0,sigma(t)=2t. It is strictly positive after zero, but zero at zero, showing why strict positivity excludes that endpoint. If nu=0 or d=0 and sigma0=0, sigma=0 solves the equation: neither extra premise can be dropped from this strict conclusion. Positive sigma0 can give positivity even with zero noise, but no converse is asserted. Negative nu or initial value can produce negative variance trajectories, explaining the outer hypotheses. This is the full readable sign result claimed, not a covariance-existence theorem.

## Mechanical evidence and audit scope

The existing export was checked current against this checkout's inputs. The exported production and challenge signatures agree for every target of this note. The existing challenge-check record lists every one as passed and none unproved. This is existing compiled evidence, not a fresh build or kernel replay by this audit.

The statement-warning routine used by `mfg.py coherence`, `coherence.disguised_theorems`, was run directly against these notes and the current export. It returned no warnings. Each target's local statement closure contains only the target theorem: no project-defined argument-free `Prop`, concealed premise, or bundle. This targeted check does not claim that the entire project's coherence gate passes.

Known traps concerning compact support on restricted measures, L-infinity duality, unsupported vector targets, and weak compactness from L1 boundedness do not enter this statement. The differential endpoints and algebraic degeneracies relevant here are discussed above. Euclidean targets have their actual finite-dimensional real inner-product structure.

No other system's comparison or seeded-test fixture was read. No audit or approval was recorded. Only the requested comparison files were edited.

The full `mfg.py coherence` check was then run against the confirmed-current export, without rebuilding or writing. It returned exit 0: 1620 notes, 0 problems. It emitted no warning for this note.

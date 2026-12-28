# Fidelity comparison: Scalar-Riccati-Integrating-Factor

Auditor: codex.

## Premises recorded before reading Lean

The note has `sources: []`, the `project-lemma` tag, and an explicit declaration that no printed source states this result. There is therefore no source passage or bibliography citation to reconstruct or verify in `literature/`. The applicable authority is the project-lemma ruling in plan.md section 7, “Restricted statements and project lemmas”. The following intended mathematical contract was recorded from the note before opening its Lean or challenge; it is not attributed to a printed source.

For every real theta, T > 0, and real function P solving the terminal Riccati problem within [0,T], and for every independently chosen s,t in [0,T] (no ordering), compute exp(-integral from s to t of P). Separate theta > 0 and theta < 0, with sqrt(-theta) T < pi/2 in the latter case. The answers are the cosh and cos ratios respectively. Integrability must follow from the differential equation.

Verdict: PASS — both identities apply to every solution, allow either ordering of integration endpoints, and exclude poles and nonintegrable fallback values.

## Source against note; note against Lean

The project-lemma disclosure is accurate. `lean/MFG/LinearQuadratic/ScalarRiccatiVariance.lean:590` and `:605` match `Challenges/MFG/LinearQuadratic/ScalarRiccati.lean:59` and `:67`. Each quantifies an arbitrary solution P and independently chosen s,t in [0,T], with no s≤t premise. The exponent has the required minus sign; the numerator uses T-t and the denominator T-s. The negative regime has exactly the stated horizon bound.

## Binder classification

There is no printed source. Substantive parameters and hypotheses below are authorized by the project-lemma ruling, with the independent proof sketch below as its required justification. Dummy variables alone are classified as typing. No target uses a project-defined structure or bundle; there are no hidden fields.

### scalar_riccati_factor_of_pos

| Binder or hypothesis | Classification |
|---|---|
| `θ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hθ : 0 < θ` | ruled (plan.md section 7, project-lemma ruling) |
| `hT : 0 < T` | ruled (plan.md section 7, project-lemma ruling) |
| `P : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hP` — within-derivative Riccati equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `hPT : P T = 0` | ruled (plan.md section 7, project-lemma ruling) |
| `s : ℝ` — first oriented endpoint | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` — second oriented endpoint | ruled (plan.md section 7, project-lemma ruling) |
| `hs : s ∈ Icc 0 T` | ruled (plan.md section 7, project-lemma ruling) |
| `ht : t ∈ Icc 0 T` | ruled (plan.md section 7, project-lemma ruling) |


### scalar_riccati_factor_of_neg

| Binder or hypothesis | Classification |
|---|---|
| `θ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `T : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hθ : θ < 0` | ruled (plan.md section 7, project-lemma ruling) |
| `hT : 0 < T` | ruled (plan.md section 7, project-lemma ruling) |
| `P : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hP` — within-derivative Riccati equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `hPT : P T = 0` | ruled (plan.md section 7, project-lemma ruling) |
| `s : ℝ` — first oriented endpoint | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` — second oriented endpoint | ruled (plan.md section 7, project-lemma ruling) |
| `hs : s ∈ Icc 0 T` | ruled (plan.md section 7, project-lemma ruling) |
| `ht : t ∈ Icc 0 T` | ruled (plan.md section 7, project-lemma ruling) |
| `hκ : sqrt(-θ) * T < π/2` | ruled (plan.md section 7, project-lemma ruling) |

| Binder or hypothesis | Classification |
|---|---|
| `r : ℝ` — dummy integration variable, both targets | typing |

## Independent proof and dependence

By uniqueness, P=k tanh(k(T-r)) in the positive regime and P=-k tan(k(T-r)) in the negative regime. Let C(r) be respectively cosh(k(T-r)) or cos(k(T-r)). In both cases (log C)'=-P, so -integral_s^t P=log C(t)-log C(s). Exponentiation gives C(t)/C(s). C is positive on the entire interval. Oriented integration covers s>t and gives 1 for s=t.

The answer depends only on theta,T,s,t. It is independent of P's extension outside [0,T]; there are no existential constants or selected witnesses.

## Definitions, vacuity, junk values and strength

Body: PASS, the actual interval integral of P is exponentiated. Carrier/type: PASS, real time and a real factor. Representative independence: PASS, changing P off the interval leaves the integral unchanged. Characterization: PASS, this factor solves the corresponding scalar linear equation and equals 1 at coincident endpoints. Arbitrary choice: PASS, no selected solution or fallback branch. The proof helper `scalarRiccatiFactor` at `lean/MFG/LinearQuadratic/ScalarRiccati.lean:418` uses this same exponential for the explicit solution, rather than concealing the desired identity as an assumption.

The hP hypotheses imply continuity on [0,T], hence interval integrability between s,t in either order. In the negative regime k(T-r) lies in [0,pi/2), so cosine is positive and log has its classical meaning. In the positive regime cosh>0 everywhere. Each square-root radicand is strictly positive. Neither a nonintegrable integral nor division by zero is exploited.

Take theta=1,T=1,P(t)=tanh(1-t), or theta=-1,T=1,P(t)=-tan(1-t), with s=0,t=1 and then the reversed pair. In the negative example the factor is 1/cos(1)>1, as required by P<0. The endpoints and s=t are included. Theta=0 is outside these explicitly nonzero regimes; its factor is 1, not an unmentioned singular quotient. The claims are full identities for arbitrary solutions, without asserting a stochastic fundamental-solution theorem.

## Mechanical evidence and audit scope

The existing export was checked current against this checkout's inputs. The exported production and challenge signatures agree for every target of this note. The existing challenge-check record lists every one as passed and none unproved. This is existing compiled evidence, not a fresh build or kernel replay by this audit.

The statement-warning routine used by `mfg.py coherence`, `coherence.disguised_theorems`, was run directly against these notes and the current export. It returned no warnings. Each target's local statement closure contains only the target theorem: no project-defined argument-free `Prop`, concealed premise, or bundle. This targeted check does not claim that the entire project's coherence gate passes.

Known traps concerning compact support on restricted measures, L-infinity duality, unsupported vector targets, and weak compactness from L1 boundedness do not enter this statement. The differential endpoints and algebraic degeneracies relevant here are discussed above. Euclidean targets have their actual finite-dimensional real inner-product structure.

No other system's comparison or seeded-test fixture was read. No audit or approval was recorded. Only the requested comparison files were edited.

The full `mfg.py coherence` check was then run against the confirmed-current export, without rebuilding or writing. It returned exit 0: 1620 notes, 0 problems. It emitted no warning for this note.

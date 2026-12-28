# Fidelity comparison: Scalar-Riccati-Variance-Third-Order

Auditor: codex.

## Premises recorded before reading Lean

The note has `sources: []`, the `project-lemma` tag, and an explicit declaration that no printed source states this result. There is therefore no source passage or bibliography citation to reconstruct or verify in `literature/`. The applicable authority is the project-lemma ruling in plan.md section 7, “Restricted statements and project lemmas”. The following intended mathematical contract was recorded from the note before opening its Lean or challenge; it is not attributed to a printed source.

For real theta,T,nu, natural d and every solution pair P,Sigma on [0,T], with P(T)=0, define S1=2 nu d-2 P Sigma and S2=2(P^2+theta)Sigma-4 nu d P. At every interior t, S1 has derivative S2(t) and S2 has derivative 4 theta S1(t). At T assert only S1(T)=2 nu d and S2(T)=2 theta Sigma(T). The written Statement does not explicitly impose T > 0, a horizon bound, or a specified initial Sigma value; check these against Lean. No existence or uniqueness conclusion is intended.

Verdict: PASS — the target proves genuine interior derivative identities for every solution pair and exactly the algebraic terminal values stated in the note.

## Source against note; note against Lean

The project-lemma disclosure is explicit. `lean/MFG/LinearQuadratic/ScalarRiccatiVariance.lean:682` matches `Challenges/MFG/LinearQuadratic/ScalarRiccati.lean:120`. As recorded before reading Lean, neither the Statement nor the target imposes T>0, a horizon bound or an initial sigma0. They assert ordinary derivatives of S1,S2 on (0,T), followed only by the values of S1(T),S2(T). The target does not assert two-sided endpoint derivatives of arbitrary extensions. The summary's derivative notation must be read with the Statement and Fidelity qualification, which explicitly restrict endpoint claims to values.

## Binder classification

There is no printed source. Substantive parameters and hypotheses are classified under the project-lemma ruling, justified by the independent proof below. Dummy variables alone are typing. No target uses a project-defined structure or bundle, so there are no hidden fields.

### scalar_riccati_variance_third_order

| Binder or hypothesis | Classification |
|---|---|
| `θ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `T : ℝ` — unrestricted | ruled (plan.md section 7, project-lemma ruling) |
| `ν : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `P : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `σ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hP` — within-derivative Riccati equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hP | ruled (plan.md section 7, project-lemma ruling) |
| `hPT : P T = 0` | ruled (plan.md section 7, project-lemma ruling) |
| `hσ` — within-derivative variance equation | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` inside hσ | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc 0 T` inside hσ | ruled (plan.md section 7, project-lemma ruling) |
| `t : ℝ` in the derivative conclusion | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Ioo 0 T` in the derivative conclusion | ruled (plan.md section 7, project-lemma ruling) |

| Binder or hypothesis | Classification |
|---|---|
| `s : ℝ` in the first derivative-function lambda | typing |
| `s : ℝ` in the second derivative-function lambda | typing |

## Independent proof and dependence

Write A=nu d. At an interior t, [0,T] contains a neighborhood of t, so both within derivatives become ordinary derivatives. Product differentiation gives

S1'=-2(P²-theta)sigma-2P(2A-2P sigma)=2(P²+theta)sigma-4AP=S2.

Differentiating again gives

S2'=4P(P²-theta)sigma+2(P²+theta)(2A-2P sigma)-4A(P²-theta)=4theta(2A-2P sigma)=4theta S1.

These identities hold throughout the interior. Since sigma'=S1 locally, they imply the stated second- and third-derivative equations. Substitution of P(T)=0 gives both terminal values without differentiating any external extension. No uniqueness, extra smoothness, or division is needed.

The formulas depend on theta,nu,d and the given solution values. There are no unspecified constants or existential witnesses. T selects the interval and terminal point only.

## Definitions, vacuity, junk values and strength

Body: PASS, the two inline functions are exactly S1,S2. Carrier/type: PASS, real functions and genuine `HasDerivAt` predicates. Representative independence: PASS, no quotient; exterior values do not affect interior derivatives. Characterization: PASS, these are the claimed differential consequences, not a converse construction of a Riccati solution. Arbitrary choice: PASS, no totalized derivative, division, integral or selected solution. No project-defined predicate or bundle occurs in the target closure.

For T>0 the conclusion is substantive: theta=0,T=1,P=0,nu=1,d=1,sigma(t)=2t gives S1=2,S2=0. For T<0 the differential hypotheses and interior conclusion have empty domains; P(T)=0 still gives the algebraic equalities. For T=0 the within derivatives on a singleton are nonunique, but the target draws no endpoint derivative assertion from them. The remaining equalities are valid algebraically. These cases do not hide a false positive-time assertion.

Endpoint stress test: theta=0,T=1,P=0,nu=0 and sigma(t)=0 for t≤1, sigma(t)=t-1 for t>1. The hypotheses hold on [0,1], although sigma has no two-sided derivative at 1. The target correctly asserts only S1(1)=S2(1)=0. The motivation's word “characterizes” should not be taken as a proved converse or uniqueness without an additional initial condition; the actual Statement and target assert the necessary identities and agree. They do not masquerade as a converse existence theorem.

## Mechanical evidence and audit scope

The existing export was checked current against this checkout's inputs. The exported production and challenge signatures agree for every target of this note. The existing challenge-check record lists every one as passed and none unproved. This is existing compiled evidence, not a fresh build or kernel replay by this audit.

The statement-warning routine used by `mfg.py coherence`, `coherence.disguised_theorems`, was run directly against these notes and the current export. It returned no warnings. Each target's local statement closure contains only the target theorem: no project-defined argument-free `Prop`, concealed premise, or bundle. This targeted check does not claim that the entire project's coherence gate passes.

Known traps concerning compact support on restricted measures, L-infinity duality, unsupported vector targets, and weak compactness from L1 boundedness do not enter this statement. The differential endpoints and algebraic degeneracies relevant here are discussed above. Euclidean targets have their actual finite-dimensional real inner-product structure.

No other system's comparison or seeded-test fixture was read. No audit or approval was recorded. Only the requested comparison files were edited.

The full `mfg.py coherence` check was then run against the confirmed-current export, without rebuilding or writing. It returned exit 0: 1620 notes, 0 problems. It emitted no warning for this note.

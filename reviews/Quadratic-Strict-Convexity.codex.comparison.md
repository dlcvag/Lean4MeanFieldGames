# Fidelity comparison: Quadratic-Strict-Convexity

Auditor: codex.

## Premises recorded before reading Lean

The note has `sources: []`, the `project-lemma` tag, and an explicit declaration that no printed source states this result. There is therefore no source passage or bibliography citation to reconstruct or verify in `literature/`. The applicable authority is the project-lemma ruling in plan.md section 7, “Restricted statements and project lemmas”. The following intended mathematical contract was recorded from the note before opening its Lean or challenge; it is not attributed to a printed source.

For every natural dimension d, real p,g, and Euclidean vector b, define f(y)=(p/2)||y||^2+<b,y>+g on the whole Euclidean space. If p > 0 assert strict convexity, and if p < 0 assert strict concavity. These are implications, not converses; nothing is asserted for p=0. Dimension zero is permitted with vacuous strict inequalities.

Verdict: PASS — both strict properties follow in the intended sign regimes, with dimension zero and the unclaimed zero-coefficient case correctly handled.

## Source against note; note against Lean

The note explicitly states a project lemma. `lean/MFG/LinearQuadratic/QuadraticHJBAnsatz.lean:340` matches `Challenges/MFG/LinearQuadratic/QuadraticHJBAnsatz.lean:61`. This is a conjunction of implications, not a converse characterization of the sign of p. Both predicates concern the whole Euclidean space. The scalar multiplication, half factor and affine terms agree with the note. Its Fidelity section expressly acknowledges the dimension-zero case.

## Binder classification

There is no printed source. Mathematical parameters are classified under the explicit project-lemma ruling, justified by the independent proof below. Dummy variables alone are typing. There is no project-defined structure or bundle in the target, hence no hidden field.

### quadratic_strict_convexity

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `p : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `g : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `b : EuclideanSpace ℝ (Fin d)` | ruled (plan.md section 7, project-lemma ruling) |
| `0 < p` — premise of the first implication | ruled (plan.md section 7, project-lemma ruling) |
| `p < 0` — premise of the second implication | ruled (plan.md section 7, project-lemma ruling) |

| Binder or hypothesis | Classification |
|---|---|
| `y : EuclideanSpace ℝ (Fin d)` in the first polynomial lambda | typing |
| `y : EuclideanSpace ℝ (Fin d)` in the second polynomial lambda | typing |


### Meaning of the upstream strict-convexity and strict-concavity predicates

| Binder or hypothesis | Classification |
|---|---|
| `x` — first spatial point | ruled (plan.md section 7, project-lemma ruling) |
| `y` — second spatial point | ruled (plan.md section 7, project-lemma ruling) |
| `x ∈ univ` | ruled (plan.md section 7, project-lemma ruling) |
| `y ∈ univ` | ruled (plan.md section 7, project-lemma ruling) |
| `x ≠ y` | ruled (plan.md section 7, project-lemma ruling) |
| `s : ℝ` — first weight | ruled (plan.md section 7, project-lemma ruling) |
| `r : ℝ` — second weight | ruled (plan.md section 7, project-lemma ruling) |
| `0 < s` | ruled (plan.md section 7, project-lemma ruling) |
| `0 < r` | ruled (plan.md section 7, project-lemma ruling) |
| `s + r = 1` | ruled (plan.md section 7, project-lemma ruling) |

## Independent proof and dependence

For f(y)=(p/2)||y||²+<b,y>+g and s+r=1, inner-product expansion gives

f(sx+ry)=s f(x)+r f(y)-(p/2)sr||x-y||².

For x≠y the norm square is positive. With s,r>0 the correction is strictly positive for p>0 and strictly negative for p<0, giving respectively strict convexity and strict concavity. The whole vector space is a convex domain. The affine terms cancel, so b,g are unrestricted.

There is no existential witness, chosen constant or uniform convexity modulus. The property depends on p,b,g and covers every distinct pair of points and every permitted weight pair. It does not infer a sign for p from strict convexity in dimension zero.

## Definitions, vacuity, junk values and strength

Body: PASS, the lambda is the intended quadratic. Carrier/type: PASS, real Euclidean space and real values. Representative independence: PASS, no quotient. Characterization: PASS, the upstream strict predicates concern all distinct points and positive weights, not just one midpoint or line. Arbitrary choice: PASS, no selected point or fallback. No project-defined structure or predicate occurs in the statement closure.

A nonvacuous case is d=1,p=1,b=g=0, x=0,y=2,s=r=1/2: f(1)=1/2<1=(f(0)+f(2))/2. For p=-1 the inequality reverses. In dimension zero no distinct pair exists, so both strict predicates hold vacuously, precisely as disclosed. At p=0 and d≥1, f is affine and Jensen equality prevents either strict property; neither implication applies. The target does not falsely assert the converse in dimension zero. There are no integrals or derivatives, and division is only by 2.

The statement is readable and proves both full strict properties over the whole space. It does not claim that p=0 is never strictly convex in dimension zero, nor supply an unclaimed quantitative strong-convexity bound or control theorem.

## Mechanical evidence and audit scope

The existing export was checked current against this checkout's inputs. The exported production and challenge signatures agree for every target of this note. The existing challenge-check record lists every one as passed and none unproved. This is existing compiled evidence, not a fresh build or kernel replay by this audit.

The statement-warning routine used by `mfg.py coherence`, `coherence.disguised_theorems`, was run directly against these notes and the current export. It returned no warnings. Each target's local statement closure contains only the target theorem: no project-defined argument-free `Prop`, concealed premise, or bundle. This targeted check does not claim that the entire project's coherence gate passes.

Known traps concerning compact support on restricted measures, L-infinity duality, unsupported vector targets, and weak compactness from L1 boundedness do not enter this statement. The differential endpoints and algebraic degeneracies relevant here are discussed above. Euclidean targets have their actual finite-dimensional real inner-product structure.

No other system's comparison or seeded-test fixture was read. No audit or approval was recorded. Only the requested comparison files were edited.

The full `mfg.py coherence` check was then run against the confirmed-current export, without rebuilding or writing. It returned exit 0: 1620 notes, 0 problems. It emitted no warning for this note.

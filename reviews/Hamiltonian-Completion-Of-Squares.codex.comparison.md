# Fidelity comparison: Hamiltonian-Completion-Of-Squares

Auditor: codex.

## Premises recorded before reading Lean

The note has `sources: []`, the `project-lemma` tag, and an explicit declaration that no printed source states this result. There is therefore no source passage or bibliography citation to reconstruct or verify in `literature/`. The applicable authority is the project-lemma ruling in plan.md section 7, “Restricted statements and project lemmas”. The following intended mathematical contract was recorded from the note before opening its Lean or challenge; it is not attributed to a printed source.

For every natural dimension d, including zero, every Euclidean vector p and every Euclidean control a, assert the completion-of-squares identity, the universal lower bound -||p||^2/2, and equality iff a=-p. There are no analytical hypotheses. The minimizer depends only on p.

Verdict: PASS — the target proves the exact identity, global lower bound and unique equality case in every stated dimension.

## Source against note; note against Lean

The note discloses an elementary project lemma with no citation. `lean/MFG/LinearQuadratic/QuadraticHJBAnsatz.lean:233` matches `Challenges/MFG/LinearQuadratic/QuadraticHJBAnsatz.lean:51`. Its three conjunctions quantify every a separately: the identity, the bound, then equality iff a=-p. No regularity, sign or positive-dimension premise is added.

## Binder classification

There is no printed source. Mathematical parameters are classified under the explicit project-lemma ruling, justified by the independent proof below. Dummy variables alone are typing. There is no project-defined structure or bundle in the target, hence no hidden field.

### hamiltonian_completion_of_squares

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` — including zero | ruled (plan.md section 7, project-lemma ruling) |
| `p : EuclideanSpace ℝ (Fin d)` | ruled (plan.md section 7, project-lemma ruling) |
| `a : EuclideanSpace ℝ (Fin d)` in the identity | ruled (plan.md section 7, project-lemma ruling) |
| `a : EuclideanSpace ℝ (Fin d)` in the lower bound | ruled (plan.md section 7, project-lemma ruling) |
| `a : EuclideanSpace ℝ (Fin d)` in the equality characterization | ruled (plan.md section 7, project-lemma ruling) |

## Independent proof and dependence

In a real inner-product space, ||a+p||²=||a||²+2<p,a>+||p||². Rearrangement gives the identity. The remaining square is nonnegative, giving the lower bound. Equality holds exactly when ||a+p||²=0, equivalently a+p=0, equivalently a=-p. Substituting -p gives an actual minimizer, so the bound and equality characterization establish attainment and uniqueness.

The minimizer is explicitly -p, depending only on p, with minimum -||p||²/2. No unspecified constant depends on a. There is no approximate minimizer or compactness assumption.

## Definitions, vacuity, junk values and strength

Body: PASS, literal quadratic expressions. Carrier/type: PASS, finite-dimensional real Euclidean vectors with their canonical norm and inner product. Representative independence: PASS, no quotient. Characterization: PASS, both directions of the equality case and the universal bound characterize the unique minimizer. Arbitrary choice: PASS, explicit minimizer, no selected default. The target contains no project-defined helper or bundle.

There are no derivatives or integrals, and the only division is by 2. Every dimension admits p=0,a=0. In dimension one, p=1,a=-1 gives minimum -1/2, whereas a=0 has a strict gap 1/2. In dimension zero the space is a singleton, the expression is zero, and a=-p holds for its unique vectors: uniqueness remains true.

The minimum of the control expression is negative, consistently with the displayed identity. The positive gradient-square term in the linked HJB expression results from that equation's sign convention; it is not a claim that this minimum is positive. The target proves the full completion-of-squares result and does not claim stochastic admissibility or feedback verification.

## Mechanical evidence and audit scope

The existing export was checked current against this checkout's inputs. The exported production and challenge signatures agree for every target of this note. The existing challenge-check record lists every one as passed and none unproved. This is existing compiled evidence, not a fresh build or kernel replay by this audit.

The statement-warning routine used by `mfg.py coherence`, `coherence.disguised_theorems`, was run directly against these notes and the current export. It returned no warnings. Each target's local statement closure contains only the target theorem: no project-defined argument-free `Prop`, concealed premise, or bundle. This targeted check does not claim that the entire project's coherence gate passes.

Known traps concerning compact support on restricted measures, L-infinity duality, unsupported vector targets, and weak compactness from L1 boundedness do not enter this statement. The differential endpoints and algebraic degeneracies relevant here are discussed above. Euclidean targets have their actual finite-dimensional real inner-product structure.

No other system's comparison or seeded-test fixture was read. No audit or approval was recorded. Only the requested comparison files were edited.

The full `mfg.py coherence` check was then run against the confirmed-current export, without rebuilding or writing. It returned exit 0: 1620 notes, 0 problems. It emitted no warning for this note.

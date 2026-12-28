# FGU-AUDIT-FIX report

Date: 4 November 2026. Agent: codex. Branch verified before reading the packet: `work/FGU-AUDIT-FIX`. The initial working tree was clean.

## Source and result

Read all 22 comparisons and the corresponding revised manuscript. The ignored literature directory is absent from this clone; the exact source was read without modification at `~/Dropbox/Work/Lean/Lean4MFG/literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`. Its SHA256 is `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`, matching the audit.

The corrected definitions include the candidate's integrability, nonnegativity and actual periodic weak gradient. Transport includes density integrability. Every weak test must have an integrable variational integrand as well as a nonnegative integral; integrability is a conclusion, never a premise that skips tests. Test density positivity is almost everywhere. All three targets include dimension zero and retain the original analytical hypotheses and stronger regularity conclusions.

The spatially uniform weak-growth majorant is retained, with the failing verdict disputed using the active proof in the source. No PDE existence theorem is proved by this task. Both pilot files and the challenge JSON remain unchanged because no adjustment was required. All specification changes are logged in `docs/SPEC_CHANGES.md`; no review records are edited.

## Comparison dispositions

The overall audit failed, but sixteen individual comparisons already passed. Those correct passes are identified explicitly rather than incorrectly reported as failed or repaired. Each row corresponds to `reviews/<comparison>.comparison.md`.

| Comparison | Disposition and reason |
|---|---|
| FGU-Congestion-Growth-Assumption | Retained (PASS): exact bounds, endpoints and nonzero limiting flux remain; equivalent norms allow changing the growth constant. |
| FGU-Exponents | Retained (PASS): formulas match `eq:gamma`; all theorem uses have alpha > 1 and beta > 0. |
| FGU-Extended-Hamiltonian | Retained (PASS): positive-mass values and the unique right limit agree with (H2); monotonicity excludes the fallback on the source domain. |
| FGU-Limiting-Flux | Retained (PASS): (H3) fixes the finite boundary limit and continuity; no artificial vanishing condition is introduced. |
| FGU-Monotonicity-Assumption | Retained (PASS): signs, dot product and uniform almost-everywhere quantifier match the source. |
| FGU-Partial-Derivative | Retained (PASS): the derivative is evaluated on smooth tests; its fallback cannot be used there. The model-status prose is updated. |
| FGU-Periodic-Function | Retained (PASS): integer-translation invariance is the torus lift condition; the model-status prose is updated. |
| FGU-Power-Growth-Assumption | Retained (PASS): growth bounds and exponent restrictions match, with the disclosed equivalent-norm constant adjustment. |
| FGU-Regularity-H | Retained (PASS): the gradient is certified as the derivative, with a uniform full-measure spatial set; the recorded Borel ruling remains. |
| FGU-Simple-Flux | Retained (PASS): simple growth justifies the zero boundary extension; values at negative mass are irrelevant to nonnegative solutions. |
| FGU-Smooth-Periodic-Test-Function | Retained (PASS): the complete smooth periodic test class is used, without analyticity or compact-support restrictions. Model-status prose updated. |
| FGU-Strong-HJB-Condition | Retained (PASS): this equation predicate has the correct extended-real inequality and equality; the note points to the full solution's new gradient conditions. |
| FGU-Strong-Solution | Fixed: internalized L1 membership, nonnegativity and genuine weak derivatives. The original conditional PASS was accurate, but its spurious-gradient caveat no longer affects the standalone full predicate. |
| FGU-Strong-Transport-Condition | Fixed: density integrability is now internal, so nonintegrable densities cannot pass by default-zero integrals; the earlier PASS required that ambient domain. |
| FGU-Theorem-Congestion-Growth | Fixed: removed `Fact (0 < d)` and inherited the complete strong-solution conditions; all source flux and exponent conclusions remain. |
| FGU-Theorem-Simple-Power-Growth | Fixed: removed `Fact (0 < d)` and inherited the complete strong-solution conditions, without adding a boundary-flux assumption. |
| FGU-Theorem-Weak-Growth | Fixed dimension and finite-integral conclusion; disputed the uniform-majorant objection for the same active-source reason as FGU-Weak-Growth-Assumption. No added analytical hypothesis or discarded test. |
| FGU-Unit-Cube | Retained (PASS): normalized half-open fundamental cell, including the dimension-zero singleton; model-status prose updated. |
| FGU-Weak-Growth-Assumption | Disputed FAIL: the active proof at source line 1963 invokes this bound to obtain an L-infinity composite gradient for every bounded positive test, supporting one continuous majorant uniform in x. The note retains the ambiguity for the author. |
| FGU-Weak-Partial-Derivative | Fixed: both the function and its derivative must be in L1, so both test integrals are finite. The original PASS was on that external domain. |
| FGU-Weak-Solution | Fixed: complete candidate regularity and integrability of every full test integrand are conjoined with the unchanged inequality; the reported singular-potential example is rejected. |
| FGU-Weak-Test-Pair | Fixed: the lower bound is almost everywhere on the cube, matching positive essential infimum and restoring invariance under null-set changes. |

## Points for the author and next audit

- The general `def:weak` assumes only measurable V, which does not ensure finite test integrals. This specification uses finite integrals; the main theorem's existing growth and dual-exponent assumptions justify them. The weak-solution note asks whether the general definition intends finite or extended integrals.
- In `onH.weakgrowth`, explicitly put the existence of one continuous majorant before the spatial almost-everywhere quantifier. The active proof supports this reading; no author ruling is claimed. The comparison's unbounded-coefficient example separates the readings but does not refute the interpretation used in the proof.
- Dimension zero needs no restriction: m = 1, empty gradient and u = V - H(x,0,1) solve the strong system on the singleton, and the weak integrand reduces to the monotonicity expression. This is a mathematical explanation of the endpoint; the three general existence targets still await proofs.
- The recorded Borel interpretation and coordinate norm remain. Migration to the adopted hybrid torus model and the Lebesgue-measurability corollary are separate work.

## Validation and delivery

- `python3 tools/mfg.py doctor`: passed.
- `lake build Papers Challenges.Papers.FerreiraGomesUcer2025.MainTheorems`: passed, including both unchanged pilots. Only expected challenge admissions and module-style warnings were reported; the pre-existing Hamiltonian long line was subsequently shortened.
- `lake env lean /tmp/FGURegression.lean`: passed all eight scratch regression theorems. They include constant strong and weak solutions in every dimension, rejection of a spurious gradient that the equation clauses alone accept, rejection of every nonintegrable potential in the audit's zero-data example through the constant test, and admissibility of densities almost everywhere equal to one. The weak solution example reduces every test integrand to the integrable nonnegative square `(μ - 1)^2`. The scratch file is outside the repository and is not part of the change set.
- `LEAN4MFG_JOBS=1 python3 tools/mfg.py check`: passed with exit 0 in the isolated copy `/private/tmp/fgu-audit-check-fmv7gmto/repo`. Kernel replay checked 1,212 declarations in 48 modules; the axiom check passed; both book PDFs built; coherence reported 130 notes and zero problems. The first broad build was interrupted under memory pressure, then 30 remaining modules were prebuilt sequentially. The first completed gate found five note list-formatting cases, which were corrected before the final passing run. No gate was removed or weakened. The final log is `/private/tmp/fgu-audit-check-fmv7gmto/check-final.log`.
- The checker rewrites every generated note, the ledger, review queue and book artifacts. Running it in a temporary copy kept those out-of-packet writes out of this workspace. Six changed, authorized notes were copied back from the official generator after verifying their handwritten sections matched. The workspace and check copy have identical Lean/checker input hash `4700aabe81e1b0269546453327ff71c84ee454bffce7fe930cb9b0eabf981b6d`.
- Final scope: all 20 changed/new files are in the packet, and the report has exactly one row for each of the 22 comparisons. `git diff --check` passed.
- Commit status: **uncommitted**. The requested staging attempt failed with `Unable to create .../.git/index.lock: Operation not permitted`; the sandbox permits only read access to `.git`. No files were staged. Suggested commit subject: `fix(fgu): repair audited solution specifications`, with trailer `Agent: codex`. A person can use `commit-worker FGU-AUDIT-FIX` from the main checkout.

No push or landing is performed. No file encountered asked for an action outside this task; general project workflows were kept within the delegated scope.

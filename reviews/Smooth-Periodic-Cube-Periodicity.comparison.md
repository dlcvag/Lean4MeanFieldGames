# Fidelity comparison: Smooth-Periodic-Cube-Periodicity

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before opening Lean or challenges

Brezis2011.pdf uses periodic functions (e.g. Exercise 4.18, printed pp. 123–124: f(x+T)=f(x) almost everywhere). No cited printed theorem states a bridge between two Lean coordinate models. Independently, the intended bridge has: arbitrary finite dimension d, a real-valued smooth function on Euclidean d-space invariant under every integer vector translation, every coordinate vector x, and every integer vector k. Reading the same function through the canonical linear coordinate identification preserves that translation identity. This is a project lemma, not a new periodicity theorem of Brezis.

Sources checked locally under `literature/books/foundations/`; bibliography keys were checked in `bibliography/mfgv10_nn.bib`. This section was written before reading the formal declarations. Other reviewers' comparisons were not read.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ (plan.md §7, project lemmas) | ruled |
| φ : SmoothPeriodic d (plan.md §7, project lemmas) | ruled |
| φ.toFun : EuclideanSpace ℝ (Fin d) → ℝ (plan.md §7, project lemmas) | ruled |
| φ.smooth : ContDiff ℝ ∞ φ.toFun (plan.md §7, project lemmas) | ruled |
| φ.periodic : IsPeriodic φ.toFun (plan.md §7, project lemmas) | ruled |
| IsPeriodic: every k : Fin d → ℤ (plan.md §7, project lemmas) | ruled |
| IsPeriodic: every x : EuclideanSpace ℝ (Fin d) (plan.md §7, project lemmas) | ruled |
| conclusion k : Fin d → ℤ (plan.md §7, project lemmas) | ruled |
| conclusion x : Fin d → ℝ (plan.md §7, project lemmas) | ruled |

All `ruled` rows refer to **plan.md §7, “Restricted statements and project lemmas”**, which permits a source-free project bridge with a proof sketch and explicit project-lemma disclosure. They describe the independently reconstructed project claim, not premises printed by Brezis. The missing disclosure metadata below prevents using that rule for an overall pass.

## Comparison and proof sketch

The Statement, production declaration in `lean/AnalysisBase/Domains/CubeTorus.lean`, and identically named challenge declaration agree, including d=0. The carrier is the full finite coordinate space, not the unit cube alone. The map `WithLp.toLp 2` preserves coordinate addition and integer casts. Substitution of the converted x into φ.periodic gives exactly the displayed equality. The apparently repeated periodicity is a useful bridge between coordinate types, not a replacement for a larger theorem.

Definition checks of `SmoothPeriodic` and `IsPeriodic`: body PASS (all integer translations and genuine C-infinity regularity); carrier PASS (global real-valued Euclidean function); representative independence PASS (literal functions, no quotient choices); characterization PASS (exactly smooth integer-periodic functions); arbitrary-choice check PASS (no choice or default). The bundle has exactly the three fields inventoried above. Smoothness/periodicity are part of what a smooth periodic test means, not an extra theorem concealed in a bundle. Constants give inhabitants in every dimension, and sin(2πx₁) gives a nonconstant positive-dimensional example. No integrals, derivatives at singular points, divisions, hidden constants or witnesses occur in this theorem. The conclusion is readable as an ordinary coordinate change.

## Verdict

Verdict: FAIL

The mathematical statement and Lean/challenge agreement pass. The failure is the explicit **project-lemma disclosure requirement of plan.md §7**: this source-free bridge still lists Brezis as its source, lacks the `project-lemma` tag, and does not plainly say that no source prints the result. “Project bridge theorem” identifies its role but does not supply the required tag or source disclaimer. The cited book does not formulate a statement about `SmoothPeriodic` and `WithLp` coordinate conversion.

Counterexample to the claimed source correspondence: Brezis Exercise 4.18 concerns an almost-everywhere T-periodic locally Lp function on R and a sequence f(nx); it contains neither this globally smooth d-dimensional bundle nor this coordinate-change assertion. There is **no mathematical counterexample to the theorem**, as the proof sketch above establishes. This is a metadata/source-disclosure failure, not a refutation. Add the required tag and explicit source-free disclosure; no Lean change is needed.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 solely because the generated book edition is out of date. It printed no warning for this statement and no zero-argument Prop warning in this batch. The five task-status warnings concern FGU/GPSM notes outside this batch. No book was regenerated. This is a fidelity audit by source and code inspection, not a new compilation or kernel replay. No other comparison was read. The compact-support-on-restricted-measure, L-infinity-dual, missing vector-target hypotheses and weak compactness of L1 traps do not enter this claim.

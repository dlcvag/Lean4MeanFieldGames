# Fidelity comparison: Regularized-Strong-Variational-Inequality

Auditor: codex.

## Premises reconstructed before Lean

No printed source is claimed (sources is empty); this is a project lemma under plan.md section 7. Independent mathematical contract before opening Lean: for every real reflexive normed space X, closed convex K, monotone hemicontinuous A and monotone hemicontinuous coercive B on K, and every epsilon > 0, there exists u in K with (A(u)+epsilon B(u))(v-u) >= 0 for every v in K. Coercivity must include a base point in K. The witness may depend on all these data. Monotonicity bounds A from below by its value at that base point, so the coercive B term dominates a linear error.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| X | typing |
| [NormedAddCommGroup X] | typing |
| [NormedSpace ℝ X] | typing |
| hX: surjective canonical double-dual inclusion | ruled (plan.md section 7, Restricted statements and project lemmas) |
| K: subset of X | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hK: convex K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hK_closed: closed K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| A: X → continuous dual | ruled (plan.md section 7, Restricted statements and project lemmas) |
| B: X → continuous dual | ruled (plan.md section 7, Restricted statements and project lemmas) |
| ε: real | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hε: ε > 0 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hA_mono: monotonicity of A on K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hA_hemi: hemicontinuity of A on K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hB_mono: monotonicity of B on K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hB_coer: coercivity of B on K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hB_hemi: hemicontinuity of B on K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsMonotoneOperator: every v₁ in K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsMonotoneOperator: every v₂ in K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsMonotoneOperator: nonnegative difference pairing | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsCoerciveOperator: exists v₀ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsCoerciveOperator: v₀ belongs to K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsCoerciveOperator: normalized difference pairing tends to +∞ along cobounded ∩ K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsHemicontinuousOperator: every u in K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsHemicontinuousOperator: every v in K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsHemicontinuousOperator: every w in X | ruled (plan.md section 7, Restricted statements and project lemmas) |
| IsHemicontinuousOperator: continuity of the scalar pairing for t in [0,1] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Conclusion: exists u in K | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Conclusion: every v in K | ruled (plan.md section 7, Restricted statements and project lemmas) |

Verdict: PASS

The Statement is exactly the project lemma reconstructed above, not an attribution to an absent source. The `project-lemma` tag and explicit no-printed-source disclosure meet section 7. The solution at `lean/AnalysisBase/Monotone/OperatorCalculus.lean:124` and challenge at line 94 have the same binders and conclusion. In particular, the operator is evaluated at the solution u, not at the test v: this is the strong VI, not merely Minty's weak formulation.

Independent proof sketch: choose the coercivity base point v₀ in K. For C=A+εB, monotonicity gives (C(v)-C(v₀))(v-v₀) ≥ ε(B(v)-B(v₀))(v-v₀). Thus C is coercive in the project's precise normalized-difference definition. Adding the fixed functional C(v₀) changes the normalized pairing by a bounded quantity as norm(v) tends to infinity. C is monotone, and its segment pairings are continuous by addition and scalar multiplication. Reflexivity gives weak compactness of closed bounded balls; the finite-intersection/Minty argument for monotone VIs on a sufficiently large ball gives a weak VI point. Coercivity prevents escape to the ball boundary. Closed convex K is weakly closed. Testing the segment u+t(v-u) and taking t down to zero by hemicontinuity gives C(u)(v-u)≥0. This also explains the use of `exists_strong_vi` in `VariationalInequality.lean:460`.

Definition checks: body PASS for monotonicity, coercivity and hemicontinuity in `Spec/Monotone/Basic.lean`; carrier PASS (real continuous dual); representative independence PASS (ordinary functions, no quotient); characterization PASS for the explicitly linked definitions; arbitrary-choice dependence PASS (none). The coercivity predicate subtracts B(v₀), a bounded linear correction to the usual formulation. Its existential base point excludes empty K. On bounded K its limiting filter is empty, which is legitimate: weak compactness then supplies existence without growth at infinity. Division at v=0 has no influence on a limit outside bounded sets. Surjectivity onto the Banach double dual makes X complete via its canonical isometry, so missing a separate CompleteSpace binder is harmless.

Nonvacuity: X=ℝ, K=ℝ, A=0, B(v)(w)=vw and any ε>0 meet the assumptions, with u=0. Also a singleton K works. No integral, arbitrary selection, finite-dimensional fallback, L∞ dual identification or L1 weak-compactness claim is used. Reflexive compactness is the appropriate compactness hypothesis. The witness u can depend on X,K,A,B,ε; no uniformity or uniqueness is asserted. All hypotheses are standard functional-analysis language and serve regularization. This is a complete existence result for its stated scope, not an assumed existence theorem hidden in a bundle.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without write options. It reported the built book edition out of date, five unrelated open-task warnings (FGU and GPSM notes), and the global count of 421 undocumented upstream declarations. It printed no mechanical warning for this statement and no argument-free Prop warning for its closure. No other system's comparison was read. This is a fidelity audit of the inspected source, note, specification and theorem text, not a fresh kernel replay. No audit record or git write was made.

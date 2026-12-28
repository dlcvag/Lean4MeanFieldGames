# Fidelity comparison: Sinh-Turnpike-Bound

## Premises recorded before opening Lean or challenge

The source metadata is `sources: []`. The note identifies a project lemma or project definition adapted from an unspecified private formalization, not a printed result. No bibliography key or passage in `literature/` is cited; this checkout has no `literature/` directory. Accordingly no independent printed-source premises can be reconstructed. The following is an independent mathematical contract reconstructed from the project statement, before inspecting its Lean, under the project-lemma provision of `plan.md` section 7. It does not purport to verify the unavailable private original.

For every positive real T,mu and real function V continuous on [0,T], twice differentiable on (0,T), with V-double-prime >= mu squared times V there, every value V(t) for t in [0,T] is bounded above by the sinh interpolation of V(0),V(T). Endpoint values may have either sign. Independently, each interpolation kernel is at most the exponential of minus mu times distance from its endpoint. There is no unspecified constant or extra denominator factor.

## Binder and hypothesis inventory

There is no printed-source attribution for these rows. `ruled` means the expressly declared project contract allowed by section 7, justified by the independent verification below; it does not claim an external source states these assumptions. There are no project-defined structures, bundles, hidden fields, or typeclass assumptions. Repeated binders are listed separately for each declaration.

| Binder or hypothesis | Classification |
| --- | --- |
| `sinh_turnpike_bound`: `T : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `μ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `hT : 0 < T` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `hμ : 0 < μ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `V : ℝ → ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `hV_cont : ContinuousOn V (Icc 0 T)` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `hV_diff1 : DifferentiableOn ℝ V (Ioo 0 T)` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `hV_diff2 : DifferentiableOn ℝ (deriv V) (Ioo 0 T)` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `hineq : ∀ t ∈ Ioo 0 T, μ² * V t ≤ deriv (deriv V) t` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `t : ℝ` inside `hineq` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `t ∈ Ioo 0 T` inside `hineq` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `t : ℝ` in the conclusion | ruled (plan.md section 7, project-lemma provision) |
| `sinh_turnpike_bound`: `t ∈ Icc 0 T` in the conclusion | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_left`: `μ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_left`: `T : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_left`: `t : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_left`: `hμ : 0 < μ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_left`: `hT : 0 < T` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_left`: `ht : t ∈ Icc 0 T` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_right`: `μ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_right`: `T : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_right`: `t : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_right`: `hμ : 0 < μ` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_right`: `hT : 0 < T` | ruled (plan.md section 7, project-lemma provision) |
| `sinh_ratio_le_exp_right`: `ht : t ∈ Icc 0 T` | ruled (plan.md section 7, project-lemma provision) |

## Comparison and independent proof

Verdict: PASS

The three signatures at `lean/AnalysisBase/TimeSpaces/SinhComparison.lean:98`, `:202`, `:211` agree with the note and `Challenges/AnalysisBase/TimeSpaces/SinhComparison.lean:31`, `:42`, `:47`. All are targets of its JSON configuration. The interpolation result assumes neither nonnegative V nor nonnegative endpoint values. The kernel results are separate assertions about kernels, not multiplication of their inequalities by arbitrary signed endpoint values.

Independent proof: define

`B(t) = sinh(μ(T-t))/sinh(μT) * V(0) + sinh(μt)/sinh(μT) * V(T)`.

Since μT>0, the denominator is positive. Direct differentiation gives B''=μ²B, while B(0)=V(0), B(T)=V(T). The function h=V-B has zero endpoint values and h''≥μ²h on the interior, so the maximum principle gives h≤0. This proves exactly the signed-endpoint interpolation statement.

For the left kernel put A=μT and b=μt≥0. Expanding sinh gives

`exp(-b) sinh(A) - sinh(A-b) = exp(-A) sinh(b) ≥ 0`.

Dividing by sinh(A)>0 gives the asserted left bound. For the right bound replace t by T-t, which is also in [0,T]. There is no missing factor `1/(1-exp(-2μT))`; that would only weaken these exact inequalities.

All constants are explicit: only μ,T and endpoint data enter, and the decay rate is μ. There is no dependence on unknown derivatives, an interior point selected by the proof, or an unmentioned function norm. Endpoints are included; the interpolant equals V at each endpoint. For any real endpoint pair the function B itself is an equality witness, including negative or mixed endpoint signs. V=0 is a further witness. T>0 prevents an empty interior, and μ,T>0 prevent division by zero. A mu=0 interpolation formula would require its limiting linear kernels, rather than the literal displayed quotient; it is not silently hidden in this formulation.

Both derivative assumptions hold on the open interval, so global `deriv` agrees with the classical derivative at every point where the inequality is imposed. Endpoint regularity remains only continuity. There are no project-defined structures or fixed propositions; all constants are upstream real calculus operations. No integral, arbitrary representative, scalar-duality, compact-support, or weak compactness trap arises. The “turnpike” motivation does not authorize replacing signed endpoint coefficients by their exponential upper bounds without sign checks; the Statement and Lean correctly avoid that stronger claim. The three conclusions supply the complete declared project lemma.

## Mechanical checks and audit scope

`mfg.py coherence` reported no argument-free `Prop` or disguised-theorem warnings. It exited with a stale `docs/ledger.csv` error; its other general notice was that 380 upstream declarations lack notes. These are record/coverage issues, not additional mathematical premises. The declaration bodies inspected here introduce no hidden fixed proposition. No records were regenerated.

The statement-specific warning was “Sinh-Turnpike-Bound is proved, but task INTERVAL-SINH-COMPARISON is claimed.” This is task bookkeeping and does not change the mathematical comparison; it was left unchanged.

This is a fidelity audit of the current source text and challenge signatures, not a new compilation or kernel replay. No other system's comparison or seeded-test fixture was consulted. No audit, approval, review, or committing command was run. The requested comparison form was checked with `mfg.py audit-form`.

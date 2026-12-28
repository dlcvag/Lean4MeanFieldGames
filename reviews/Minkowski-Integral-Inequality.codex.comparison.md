# Fidelity comparison: Minkowski-Integral-Inequality

Auditor: codex. Date: 2026-11-27.

## Source premises reconstructed before formal inspection

No external source is claimed (sources metadata is empty). Independent project-lemma reconstruction: for sigma-finite measure spaces (X,mu),(Y,nu), every jointly measurable nonnegative extended-real kernel F and every finite real p>=1, the p-norm of x↦∫ F(x,y)dnu is at most ∫ (∫ F(x,y)^p dmu)^(1/p)dnu. Integrals are lower integrals and may be infinite. The constant is exactly one. At p=1 this is Tonelli. The infinity version is a separate essential-supremum statement, not substitution into real powers.

These premises were written before opening the Lean statement or challenge. Citation metadata and source-location prose were consulted to locate the sources; no other comparison was read.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| α | ruled | General measure-space carrier; plan.md section 14; argument below. |
| β | ruled | Independent parameter-space carrier; plan.md section 14; argument below. |
| [MeasurableSpace α] | typing | Sigma algebra for μ and joint measurability. |
| [MeasurableSpace β] | typing | Sigma algebra for ν and joint measurability. |
| μ : Measure α | ruled | Project measure-space statement under plan.md section 14. |
| ν : Measure β | ruled | Parameter measure under plan.md section 14. |
| [SigmaFinite μ] | ruled | Project Tonelli setting under plan.md section 14; enables exhaustion below. |
| [SigmaFinite ν] | ruled | plan.md section 14; same argument for the other variable. |
| p : ℝ | ruled | Finite-exponent project lemma under plan.md section 14. |
| hp : 1 ≤ p | ruled | Minkowski range for this project lemma; plan.md section 14. |
| F : α → β → ℝ≥0∞ | ruled | Nonnegative kernel formulation under plan.md section 14. |
| hF : Measurable (Function.uncurry F) | ruled | Joint measurability in the project Tonelli formulation; plan.md section 14. |
| x : α in each lower integral | typing | Bound integration variable, not an extra premise. |
| y : β in each lower integral | typing | Bound integration variable, not an extra premise. |

## Comparison and independent argument

Verdict: PASS

This is expressly a project lemma, not a transcription of a cited book. Accordingly the mathematical parameters above are classified under the general-measure ruling, rather than inventing a source. The note, production theorem at `lean/AnalysisBase/Lp/MinkowskiIntegral.lean:73`, and challenge give exactly the same inequality, quantifier order, two sigma-finite measures, and joint measurability. Currying does not change joint measurability: `uncurry F` is measurable on the product sigma algebra. No project-defined bundles or predicates occur in this signature.

Independent proof of the general statement: p=1 is Tonelli. For p>1 truncate F by N on products of increasing finite-measure exhausting sets. Write A(x)=∫F_N(x,y)dν and I=∫A^p. This I is finite. Tonelli followed by Hölder in x gives I≤B I^(1-1/p), where B=∫||F_N(.,y)||_p dν. If I=0 the desired bound is immediate; otherwise cancel the finite positive factor. Each truncated right side is at most the original right side. Monotone convergence gives the full inequality, including infinite left sides. This proof uses no Euclidean geometry and serves kernel estimates with independent domain and parameter measures, as section 14 requires.

The constant is exactly 1; it depends on no measure, exponent, kernel, or truncation. There is no existential witness in the conclusion. Positive p and 1/p exclude division by zero; lower integrals preserve infinity instead of assigning zero to divergent integrals. F≡0 satisfies the hypotheses for every allowed p; constant positive kernels on probability spaces attain equality. These establish nonvacuity. Measurable kernels with infinite norm are legitimately covered by an extended-real inequality, not falsely claimed integrable.

The source-free finite-real-power formulation does not encode p=infinity. An essential-supremum variant is mathematically true, but is a separate formulation; no infinity result is claimed by this note. This is the full finite-p integral inequality, not a finite-sum substitute or a bound assuming the conclusion. Scalar duality, compact support and vector-target completeness traps do not occur. The parameters have standard measure-theoretic meanings and the formula is readable.

## Mechanical checks and review scope

Ran `python3 -B tools/mfg.py coherence` without `--write`. It reported no statement-specific warning for this note, and no no-argument Prop in any of the ten audited statement closures. The run exited 1 because the built book edition is out of date. Its three open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; none is a premise or dependency of this statement. The aggregate message that 388 upstream declarations lack notes is a documentation backlog, not an extra hypothesis or a semantic pass certificate. These global issues were not changed.

This is a source/statement fidelity audit, not a fresh Lean build or an audit-record operation. The production signatures and definitions were read directly and compared with their challenges where present. No other review comparison or seeded-test fixture was read. Only the ten requested comparison files were written; no audit, approve, review, commit or other Git write was run.

# Fidelity comparison: Wiener-Algebra-Derivative-Estimate

## Premises recorded before opening Lean or challenge

The source metadata is `sources: []`. The note identifies a project lemma or project definition adapted from an unspecified private formalization, not a printed result. No bibliography key or passage in `literature/` is cited; this checkout has no `literature/` directory. Accordingly no independent printed-source premises can be reconstructed. The following is an independent mathematical contract reconstructed from the project statement, before inspecting its Lean, under the project-lemma provision of `plan.md` section 7. It does not purport to verify the unavailable private original.

For every pair of real levels rho < rho-prime and each sequence c summable at rho-prime, multiplication of its k-th coefficient by 2 pi i k is summable at rho and has norm at most 2 pi/[e(rho-prime-rho)] times the original norm. Independently, for every Hermitian complex sequence this multiplier preserves Hermitian symmetry. Neither level is required to be nonnegative.

## Binder and hypothesis inventory

There is no printed-source attribution for these rows. `ruled` means the expressly declared project contract allowed by section 7, justified by the independent verification below; it does not claim an external source states these assumptions. There are no project-defined structures, bundles, hidden fields, or typeclass assumptions. Repeated binders are listed separately for each declaration.

| Binder or hypothesis | Classification |
| --- | --- |
| `wienerSummable_diffFourier`: `ρ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_diffFourier`: `ρ' : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_diffFourier`: `hρ : ρ < ρ'` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_diffFourier`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_diffFourier`: `hc : WienerSummable ρ' c` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_diffFourier_le`: `ρ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_diffFourier_le`: `ρ' : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_diffFourier_le`: `hρ : ρ < ρ'` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_diffFourier_le`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_diffFourier_le`: `hc : WienerSummable ρ' c` | ruled (plan.md section 7, project-lemma provision) |
| `realFourier_diffFourier`: `a : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `realFourier_diffFourier`: `ha : RealFourier a` | ruled (plan.md section 7, project-lemma provision) |
| `realFourier_diffFourier`: `k : ℤ` in the expanded Hermitian hypothesis and conclusion | ruled (plan.md section 7, project-lemma provision) |

## Comparison and independent proof

Verdict: PASS

The three statements at `lean/AnalysisBase/FunctionalAnalysis/WienerAlgebra.lean:193`, `:198`, `:216` match `Challenges/AnalysisBase/FunctionalAnalysis/WienerAlgebra.lean:52`, `:57`, `:63`. Both summability and the precise bound are stated. The separate Hermitian result assumes only Hermitian symmetry, with no radius or convergence requirement; this agrees with the note's independent “Moreover” clause.

Set `δ=ρ'-ρ>0`. Calculus gives the maximum of `x exp(-δx)` on `x≥0` at `x=1/δ`, with value `1/(eδ)`. Therefore

`abs((Dc)(k)) exp(ρ abs(k)) ≤ [2π/(eδ)] abs(c(k)) exp(ρ' abs(k))`.

Comparison of nonnegative families proves derivative summability, and comparison of their actual sums gives the norm bound. The proof is valid for negative levels as well as positive ones: only their difference enters. For symmetry, conjugation changes `i` to `-i`, exactly cancelling the sign from replacing k by -k, so `(Da)(-k)=conjugate((Da)(k))`.

The constant depends only on `ρ'-ρ` and the fixed period-one normalization `2π`. It depends on neither coefficients nor a point of evaluation. `exp(1)>0` and the strict gap make the denominator positive. No totalized division by zero is used. Weighted summability on the input is explicit and summability on the output is proved, so the bound cannot exploit a junk norm. The Fourier derivative is an algebraic multiplier, not Lean's totalized `deriv` of a possibly nondifferentiable function.

Zero and every finite-support sequence meet the premises. Symmetric finite support gives nonzero Hermitian examples. The excluded equal-radius endpoint cannot carry a uniform bounded derivative operator: the unit mass at mode N has output/input norm ratio `2π abs(N)`, unbounded as N grows. There is thus no missing bounded-operator endpoint; the theorem does not claim necessity of strict radius loss for each individual sequence.

The used definitions are fully expanded in `lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean:28` through `:41`: weighted summability, totalized norm, the multiplier, and pointwise conjugation symmetry. No structure has hidden fields and no argument-free proposition occurs. The note states exactly a coefficient estimate and a symmetry fact, not a full holomorphic-extension theorem. They are readable project lemmas with the independent proofs above. No integral, representative choice, compact-support, duality, or weak compactness trap arises.

## Mechanical checks and audit scope

`mfg.py coherence` reported no argument-free `Prop` or disguised-theorem warnings. It exited with a stale `docs/ledger.csv` error; its other general notice was that 380 upstream declarations lack notes. These are record/coverage issues, not additional mathematical premises. The declaration bodies inspected here introduce no hidden fixed proposition. No records were regenerated.

This is a fidelity audit of the current source text and challenge signatures, not a new compilation or kernel replay. No other system's comparison or seeded-test fixture was consulted. No audit, approval, review, or committing command was run. The requested comparison form was checked with `mfg.py audit-form`.

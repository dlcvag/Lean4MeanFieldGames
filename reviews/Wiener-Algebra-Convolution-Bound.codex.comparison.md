# Fidelity comparison: Wiener-Algebra-Convolution-Bound

## Premises recorded before opening Lean or challenge

The source metadata is `sources: []`. The note identifies a project lemma or project definition adapted from an unspecified private formalization, not a printed result. No bibliography key or passage in `literature/` is cited; this checkout has no `literature/` directory. Accordingly no independent printed-source premises can be reconstructed. The following is an independent mathematical contract reconstructed from the project statement, before inspecting its Lean, under the project-lemma provision of `plan.md` section 7. It does not purport to verify the unavailable private original.

For arbitrary real levels and complex sequences indexed by all integers, membership means actual summability of the positive weighted absolute values. At levels rho1 <= rho2, membership and the norm decrease with the level. For any real rho, two members satisfy the triangle inequality. At nonnegative rho, their convolution is a member and satisfies submultiplicativity. No normalization, finite support, reality, or sign condition on coefficients is implicit.

## Binder and hypothesis inventory

There is no printed-source attribution for these rows. `ruled` means the expressly declared project contract allowed by section 7, justified by the independent verification below; it does not claim an external source states these assumptions. There are no project-defined structures, bundles, hidden fields, or typeclass assumptions. Repeated binders are listed separately for each declaration.

| Binder or hypothesis | Classification |
| --- | --- |
| `wienerSummable_mono`: `ρ₁ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_mono`: `ρ₂ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_mono`: `hρ : ρ₁ ≤ ρ₂` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_mono`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_mono`: `hc : WienerSummable ρ₂ c` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_mono`: `ρ₁ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_mono`: `ρ₂ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_mono`: `hρ : ρ₁ ≤ ρ₂` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_mono`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_mono`: `hc : WienerSummable ρ₂ c` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_add_le`: `ρ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_add_le`: `a : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_add_le`: `b : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_add_le`: `ha : WienerSummable ρ a` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_add_le`: `hb : WienerSummable ρ b` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_add_le`: `k : ℤ` in the pointwise sum | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_conv`: `ρ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_conv`: `hρ : 0 ≤ ρ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_conv`: `a : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_conv`: `b : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_conv`: `ha : WienerSummable ρ a` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_conv`: `hb : WienerSummable ρ b` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_conv_le`: `ρ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_conv_le`: `hρ : 0 ≤ ρ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_conv_le`: `a : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_conv_le`: `b : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_conv_le`: `ha : WienerSummable ρ a` | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm_conv_le`: `hb : WienerSummable ρ b` | ruled (plan.md section 7, project-lemma provision) |

## Comparison and independent proof

Verdict: PASS

The five conclusions and all their assumptions match the three bullets of the Statement. See `lean/AnalysisBase/FunctionalAnalysis/WienerAlgebra.lean:38`, `:44`, `:57`, `:159`, `:163`; the corresponding challenge signatures are at `Challenges/AnalysisBase/FunctionalAnalysis/WienerAlgebra.lean:24`, `:29`, `:34`, `:40`, `:46`. Both monotonicity results allow arbitrary real levels; only the convolution results require a nonnegative level. The addition is pointwise. All five names appear in the challenge configuration. This is the entire stated project lemma, not a replacement for an unformalized printed theorem.

Independent proof: write `wρ(k)=exp(ρ abs(k))`. If `ρ₁≤ρ₂`, the nonnegative summands for the first weight are bounded by those for the second. Comparison proves summability and then comparison of sums proves the norm bound. For addition, the complex triangle inequality bounds the weighted summand by the sum of two summable families; this also proves that the left-hand norm is a genuine sum. For convolution at `ρ≥0`,

`wρ(k) ≤ wρ(j) wρ(k-j)`.

Consequently the double majorant `abs(a(j)) wρ(j) abs(b(k-j)) wρ(k-j)` has finite total sum `normρ(a) normρ(b)`, by the bijection `(k,j) ↦ (j,k-j)`. Every coefficient convolution converges absolutely, and summing its triangle inequality proves both membership and the norm estimate. The proof at `:117` explicitly establishes coefficientwise summability before estimating the totalized convolution.

The constants are exactly one and depend on nothing; all sequences and parameters are universally quantified. Membership is a real summability assertion, not a hypothesis equivalent to the desired conclusion. Finite-support sequences give nonzero witnesses, with `a=b=delta0` attaining equality for convolution. The zero sequence is also allowed. The endpoint `ρ=0` is included. Negative levels cannot retain this submultiplicative constant: for `ρ<0`, unit masses at N and -N have convolution norm one but product of norms `exp(2ρN)<1` for N>0. Thus this range restriction has mathematical content.

The local definitions expand to weighted moduli, ordinary discrete convolution and an explicitly totalized sum. They contain no bundled assumptions or arbitrary nonunique data. Hypotheses and the preceding comparison argument eliminate every zero fallback in these inequalities. There is no integral, differential operator, division, compact-support issue, duality assertion, or compactness inference. Complex coefficients have the usual complete scalar target. The scalar sequence setting and every hypothesis are readable.

An expository qualification outside the Statement: the note's “analytic functions” motivation should be read for positive radius; `A_0` includes nonanalytic continuous functions. Also the period-one normalization converts the exponential weight rho to complex strip half-width `rho/(2π)`, not rho. Neither an analytic-extension theorem at radius zero nor a geometric strip-width equality is among the audited statements or challenge targets.

## Mechanical checks and audit scope

`mfg.py coherence` reported no argument-free `Prop` or disguised-theorem warnings. It exited with a stale `docs/ledger.csv` error; its other general notice was that 380 upstream declarations lack notes. These are record/coverage issues, not additional mathematical premises. The declaration bodies inspected here introduce no hidden fixed proposition. No records were regenerated.

The statement-specific warning was “Wiener-Algebra-Convolution-Bound is proved, but task FOURIER-WIENER-ALGEBRA-ANALYTIC is claimed.” This concerns task closure, not fidelity; it was left unchanged.

This is a fidelity audit of the current source text and challenge signatures, not a new compilation or kernel replay. No other system's comparison or seeded-test fixture was consulted. No audit, approval, review, or committing command was run. The requested comparison form was checked with `mfg.py audit-form`.

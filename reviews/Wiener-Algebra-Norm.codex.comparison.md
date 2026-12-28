# Fidelity comparison: Wiener-Algebra-Norm

## Premises recorded before opening Lean or challenge

The source metadata is `sources: []`. The note identifies a project lemma or project definition adapted from an unspecified private formalization, not a printed result. No bibliography key or passage in `literature/` is cited; this checkout has no `literature/` directory. Accordingly no independent printed-source premises can be reconstructed. The following is an independent mathematical contract reconstructed from the project statement, before inspecting its Lean, under the project-lemma provision of `plan.md` section 7. It does not purport to verify the unavailable private original.

For every real rho and every complex sequence c on all integers, A_rho membership means convergence of the nonnegative weighted absolute-value series sum_k |c(k)| exp(rho |k|). The real-valued norm expression is its sum on that domain, and explicitly zero off that domain. No nonnegative-level premise is imposed in these definitions, and no claim is made that this totalized function is a norm on all sequences.

## Binder and hypothesis inventory

There is no printed-source attribution for these rows. `ruled` means the expressly declared project contract allowed by section 7, justified by the independent verification below; it does not claim an external source states these assumptions. There are no project-defined structures, bundles, hidden fields, or typeclass assumptions. Repeated binders are listed separately for each declaration.

| Binder or hypothesis | Classification |
| --- | --- |
| `WienerSummable`: `ρ : ℝ` (all real levels) | ruled (plan.md section 7, project-lemma provision) |
| `WienerSummable`: `c : ℤ → ℂ` (all sequences) | ruled (plan.md section 7, project-lemma provision) |
| `WienerSummable`: `k : ℤ` in the weighted family | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm`: `ρ : ℝ` (all real levels) | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm`: `c : ℤ → ℂ` (all sequences) | ruled (plan.md section 7, project-lemma provision) |
| `wienerNorm`: `k : ℤ` in the sum | ruled (plan.md section 7, project-lemma provision) |

## Comparison and independent verification

Verdict: PASS

The definitions at `lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean:28` and `:31` exactly encode the note's weighted summability predicate and totalized sum. There is no independent challenge for this definition note. `docs/SPEC_CHANGES.md:1293` records the introduction of this Spec module, not an earlier mathematical approval.

| Definition | Body | Carrier/type | Representatives | Characterization | Arbitrary choice |
| --- | --- | --- | --- | --- | --- |
| `WienerSummable` | PASS: `Summable` of precisely the nonnegative weighted moduli | PASS: real level, integer-indexed complex sequence, proposition | PASS: actual functions, no quotient representatives | PASS: equivalent to finiteness of the classical nonnegative series, not mere finiteness of a totalized real number | PASS: an existence predicate, no selected witness affects it |
| `wienerNorm` | PASS: the same weighted family under `tsum` | PASS: real-valued function; a norm only on the stated summable domain | PASS: pointwise equality of sequences determines the value | PASS: the actual sum on that domain and exactly the declared zero otherwise | PASS: the fallback is disclosed; the convergent sum is unique in ℝ |

For the characterization, positive weights make every summand nonnegative. Bounded finite partial sums are equivalent to existence of a finite sum in ℝ, which is exactly `Summable`. In particular the membership predicate is not the tautology `wienerNorm ρ c < ∞` for a real-valued totalized function. On members, positivity, homogeneity, and the triangle inequality are the usual weighted ℓ¹ facts; if the norm vanishes, each positive weight times modulus vanishes and every coefficient is zero.

The zero sequence belongs at every real level. The unit at zero belongs and has norm one. Conversely `c(k)=exp(-ρ abs(k))`, viewed as complex numbers, makes every weighted summand one: it is not a member but its totalized norm is zero. This deliberate stress test agrees with the note's explicit fallback, rather than making membership vacuous. Negative levels are meaningful weighted sequence spaces, although they need not represent ordinary convergent Fourier series; the note's analytic interpretation is expressly for positive levels.

The pinned Mathlib definition in `.lake/packages/mathlib/Mathlib/Topology/Algebra/InfiniteSum/Defs.lean` uses unconditional sums over finite subsets. For this nonnegative family, that is the usual finite-sum criterion. Its implementation uses classical choice for a convergent sum, but uniqueness in ℝ makes the value independent of that choice. No integral, derivative, or division occurs. There are no constants or witnesses whose dependence could be hidden. The concrete sequence model is readable and serves the stated Fourier use. No compact-support, scalar-duality, vector-space-completeness, or weak-L¹-compactness trap applies.

## Mechanical checks and audit scope

`mfg.py coherence` reported no argument-free `Prop` or disguised-theorem warnings. It exited with a stale `docs/ledger.csv` error; its other general notice was that 380 upstream declarations lack notes. These are record/coverage issues, not additional mathematical premises. The declaration bodies inspected here introduce no hidden fixed proposition. No records were regenerated.

This is a fidelity audit of the current source text and challenge signatures, not a new compilation or kernel replay. No other system's comparison or seeded-test fixture was consulted. No audit, approval, review, or committing command was run. The requested comparison form was checked with `mfg.py audit-form`.

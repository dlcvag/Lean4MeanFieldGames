# Fidelity comparison: Wiener-Algebra-Exponential-Bound

## Premises recorded before opening Lean or challenge

The source metadata is `sources: []`. The note identifies a project lemma or project definition adapted from an unspecified private formalization, not a printed result. No bibliography key or passage in `literature/` is cited; this checkout has no `literature/` directory. Accordingly no independent printed-source premises can be reconstructed. The following is an independent mathematical contract reconstructed from the project statement, before inspecting its Lean, under the project-lemma provision of `plan.md` section 7. It does not purport to verify the unavailable private original.

For every nonnegative real rho and every complex sequence c in A_rho, its convolution exponential belongs to A_rho and has norm at most exp(norm(c)). Hermitian symmetry is preserved by that exponential and by convolution of two Hermitian sequences. The norm bound has coefficient one and no unspecified constant. Definitions totalize nonsummable coefficient sums to zero.

## Binder and hypothesis inventory

There is no printed-source attribution for these rows. `ruled` means the expressly declared project contract allowed by section 7, justified by the independent verification below; it does not claim an external source states these assumptions. There are no project-defined structures, bundles, hidden fields, or typeclass assumptions. Repeated binders are listed separately for each declaration.

| Binder or hypothesis | Classification |
| --- | --- |
| `wienerSummable_expWiener`: `ρ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_expWiener`: `hρ : 0 ≤ ρ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_expWiener`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `wienerSummable_expWiener`: `hc : WienerSummable ρ c` | ruled (plan.md section 7, project-lemma provision) |
| `realFourier_expWiener`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `realFourier_expWiener`: `hreal : RealFourier c` | ruled (plan.md section 7, project-lemma provision) |
| `realFourier_expWiener`: `k : ℤ` in the expanded Hermitian conditions | ruled (plan.md section 7, project-lemma provision) |
| `realFourier_convFourier`: `a : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `realFourier_convFourier`: `b : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `realFourier_convFourier`: `ha : RealFourier a` | ruled (plan.md section 7, project-lemma provision) |
| `realFourier_convFourier`: `hb : RealFourier b` | ruled (plan.md section 7, project-lemma provision) |
| `realFourier_convFourier`: `k : ℤ` in the expanded Hermitian conditions | ruled (plan.md section 7, project-lemma provision) |

## Comparison and independent proof

Verdict: PASS

The membership theorem has a conjunctive conclusion containing both summability and the norm bound; the latter is not lost despite the declaration's name. See `lean/AnalysisBase/FunctionalAnalysis/WienerAlgebra.lean:275`, `:301`, `:221` and the matching challenge at `Challenges/AnalysisBase/FunctionalAnalysis/WienerAlgebra.lean:72`, `:77`, `:67`. All three names are configured targets. The symmetry conclusions actually hold for every Hermitian sequence, as the note's convolution clause asserts, with the declared sum convention.

Independent proof: write `M=normρ(c)`. The convolution bound and `normρ(delta0)=1` give by induction `normρ(c^{*n})≤M^n`, with every power in the space. The nonnegative double series of weighted absolute values, divided by `n!`, is bounded by `sum_n M^n/n!=exp(M)`. Hence each coefficient exponential is absolutely summable and its weighted norm is at most that bound; summability of the output follows from the same majorant. The implementation's auxiliary result at `:249` and its coefficientwise argument at `:281` confirm that the inner sums are genuine, rather than relying on zero for a divergent series.

For Hermitian convolution substitute `j ↦ -j` in the coefficient at -k and conjugate. Complex conjugation is an additive continuous equivalence; summability is preserved in both directions, and in the nonsummable case both totalized sums are zero. Hermitian powers follow by induction from the real unit. Real factorial coefficients and conjugation then give Hermitian exponential, including the same symmetric behavior of the fallback if any coefficient series diverges. Thus no unannounced summability premise is needed for those two symmetry identities.

The bound has no unspecified constant: it is exactly `exp(normρ(c))`. Its dependence is only through the given norm. Factorials never vanish; rho zero is included. With `c=0`, the exponential is `delta0`, giving norm one and equality. More generally, `c=r delta0` with `r≥0` is a nonzero equality witness. The Hermitian clauses have nontrivial finite-support witnesses too.

All project definitions in the closure are the nine elementary Spec definitions at `lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean:28` through `:49`; they contain no structures or hypotheses in disguise. The canonical sum in ℂ is unique when convergent, and the only fallback is the one the definitions note discloses. The norm theorem never uses it. No integrals, derivative defaults, representatives, compact support, scalar duality, or weak-L¹ compactness enter. The statements give the promised exponential bound and symmetries, not a weak surrogate for a stronger source theorem.

## Mechanical checks and audit scope

`mfg.py coherence` reported no argument-free `Prop` or disguised-theorem warnings. It exited with a stale `docs/ledger.csv` error; its other general notice was that 380 upstream declarations lack notes. These are record/coverage issues, not additional mathematical premises. The declaration bodies inspected here introduce no hidden fixed proposition. No records were regenerated.

This is a fidelity audit of the current source text and challenge signatures, not a new compilation or kernel replay. No other system's comparison or seeded-test fixture was consulted. No audit, approval, review, or committing command was run. The requested comparison form was checked with `mfg.py audit-form`.

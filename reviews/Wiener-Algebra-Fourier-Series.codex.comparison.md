# Fidelity comparison: Wiener-Algebra-Fourier-Series

## Premises recorded before opening Lean or challenge

The source metadata is `sources: []`. The note identifies a project lemma or project definition adapted from an unspecified private formalization, not a printed result. No bibliography key or passage in `literature/` is cited; this checkout has no `literature/` directory. Accordingly no independent printed-source premises can be reconstructed. The following is an independent mathematical contract reconstructed from the project statement, before inspecting its Lean, under the project-lemma provision of `plan.md` section 7. It does not purport to verify the unavailable private original.

For every sequence c and real x, Fourier evaluation is one-periodic, using the explicitly totalized evaluation definition. For c in A_0 with Hermitian symmetry it is real at every x. For each a,b in A_0 it carries convolution to pointwise product, and for each c in A_0 it carries convolution exponential to complex exponential. For each rho>0 and c in A_rho it is differentiable at every real x with derivative equal to the evaluation of the multiplier 2 pi i k c(k).

## Binder and hypothesis inventory

There is no printed-source attribution for these rows. `ruled` means the expressly declared project contract allowed by section 7, justified by the independent verification below; it does not claim an external source states these assumptions. There are no project-defined structures, bundles, hidden fields, or typeclass assumptions. Repeated binders are listed separately for each declaration.

| Binder or hypothesis | Classification |
| --- | --- |
| `evalFourier_periodic`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_periodic`: `a : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_real`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_real`: `_hc : WienerSummable 0 c` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_real`: `hreal : RealFourier c` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_real`: `a : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_real`: `k : ℤ` in the expanded Hermitian hypothesis | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_conv`: `a : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_conv`: `b : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_conv`: `ha : WienerSummable 0 a` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_conv`: `hb : WienerSummable 0 b` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_conv`: `x : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_expWiener`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_expWiener`: `hc : WienerSummable 0 c` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier_expWiener`: `x : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `hasDerivAt_evalFourier`: `ρ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `hasDerivAt_evalFourier`: `hρ : 0 < ρ` | ruled (plan.md section 7, project-lemma provision) |
| `hasDerivAt_evalFourier`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `hasDerivAt_evalFourier`: `hc : WienerSummable ρ c` | ruled (plan.md section 7, project-lemma provision) |
| `hasDerivAt_evalFourier`: `a : ℝ` | ruled (plan.md section 7, project-lemma provision) |

## Comparison and independent proof

Verdict: PASS

All five bullets match the signatures at `lean/AnalysisBase/FunctionalAnalysis/WienerAlgebra.lean:308`, `:314`, `:337`, `:379`, `:403`, and `Challenges/AnalysisBase/FunctionalAnalysis/WienerAlgebra.lean:81`, `:85`, `:90`, `:95`, `:100`. The product/exponential equalities hold at every real x, hence are the function equalities printed in the note. The derivative theorem concludes `HasDerivAt`, which asserts existence of the actual derivative as well as its value. `im=0` is exactly real-valuedness in ℂ. No hypothesis is accidentally introduced by a section or namespace.

Independent proofs:

- Each phase is unchanged by replacing x by x+1, since k is an integer. The whole family of summands is identical; even a nonsummable family's declared zero is consequently periodic. This relies on the linked definition's explicit totalization, not on an implicit assertion that every Fourier series converges.
- On `A_0`, all phases have modulus one and the Fourier family is absolutely summable. Conjugating and reindexing k to -k gives the same sum for Hermitian coefficients, hence zero imaginary part. Although `_hc` is unused by the Lean proof because the symmetry also respects its zero fallback, it is part of the note's declared convergent-series contract, not an imported source restriction or concealed conclusion.
- For a,b in `A_0`, the absolutely summable double family over j,l allows rearrangement. With k=j+l, the phase splits into the product of the two phases, giving evaluation of convolution as the product of evaluations.
- Induction gives evaluation of the n-th convolution power as the n-th power of the evaluation. The double series is absolutely summable by `sum_n norm₀(c)^n/n!<∞`; interchanging n and k gives the complex exponential series.
- For rho positive, the coefficient derivative estimate from level rho to zero gives `sum_k 2π abs(k) abs(c(k))<∞`. These terms bound the derivatives of the modes uniformly in x, while `A_0` summability gives convergence of the original series. Termwise differentiation therefore yields the claimed derivative at every real point. Its real-domain/complex-codomain `HasDerivAt` is the ordinary derivative of a curve in ℂ, not a holomorphic derivative on an unstated complex domain.

No existential constant or derivative witness is chosen: the derivative is explicitly the evaluated multiplier. All phase and derivative bounds use only the coefficients and the specified radius. At rho zero differentiability of every member would be false: coefficients `c(k)=1/k²` for nonzero integer k and `c(0)=0` yield the periodic quadratic `2π²(x²-x+1/6)` on [0,1], whose one-sided derivatives disagree at the identified endpoint. Thus the positive-radius clause is substantive, and the zero-radius endpoint is correctly retained for the other analytic identities. Finite-support sequences supply nonzero witnesses for all five assertions.

All local definitions are the concrete Spec formulas at `lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean:28` through `:49`. No project structure hides a hypothesis. Product, exponential and differentiability claims have actual summability; only universal periodicity deliberately covers the disclosed fallback. ℂ is complete and Hausdorff, so no vector-target or nonunique-sum issue occurs. There is no integral, compact-support/density assertion, scalar-duality claim, or weak compactness inference. The pointwise statements deliver the note's entire contract; no full Fourier representation theorem is being substituted or claimed.

## Mechanical checks and audit scope

`mfg.py coherence` reported no argument-free `Prop` or disguised-theorem warnings. It exited with a stale `docs/ledger.csv` error; its other general notice was that 380 upstream declarations lack notes. These are record/coverage issues, not additional mathematical premises. The declaration bodies inspected here introduce no hidden fixed proposition. No records were regenerated.

This is a fidelity audit of the current source text and challenge signatures, not a new compilation or kernel replay. No other system's comparison or seeded-test fixture was consulted. No audit, approval, review, or committing command was run. The requested comparison form was checked with `mfg.py audit-form`.

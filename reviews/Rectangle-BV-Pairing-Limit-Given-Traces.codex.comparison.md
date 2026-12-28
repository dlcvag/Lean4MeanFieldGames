# Fidelity comparison: Rectangle-BV-Pairing-Limit-Given-Traces

## Source premises and quantifiers

Almadeh–Bakaryan–Gomes–Üçer, literature/papers/AlmadehBakaryanGomesUcer2026/main.tex:943–957 (Lemma 3.8, lem:limit_bv), with Appendix A at 1502–1538: U is an arbitrary bounded Lipschitz open subset of R^n; f_k∈W^{1,1}_0(U), f_k⇀*f in BV(U), and φ^k→φ uniformly with all functions in C(closure U). For each coordinate i, the limit is ∫φ dD_i f minus ∫boundary φν_i tr f. Standing BV conventions give L¹ convergence, finite derivative measures, a uniform total-variation bound, and L¹ boundary traces. The preceding Gauss–Green theorem uses all C¹(R^n) tests. Appendix A uses only the coordinate integration-by-parts identities, the L¹ convergence, the uniform derivative-mass bound and uniform approximation of continuous functions by C¹ functions. It does not print the coordinate-only abstract lemma under audit, nor prove weak L¹ sequential compactness.

Process disclosure: the initial citation lookup opened the note, including its generated signature, before this source reconstruction was written. This does not satisfy the requested premises-first reading order. The source reconstruction above was written before opening the corresponding project Lean implementation and challenge. No other comparison of this note was read.

## Source against note; note against Lean

The note explicitly identifies an auxiliary project lemma, not the whole bounded-Lipschitz-domain Lemma 3.8. It specializes geometry to a planar rectangle and extracts the one-coordinate hypotheses actually used by Appendix A. A BV hypothesis and an existence theorem for traces have not been silently replaced by an assumed conclusion: it states from the outset that the measure and traces are given and satisfy Gauss–Green. The separate combined BV theorem at `lean/AnalysisBase/BoundedVariation/RectangleLimit.lean:704` obtains traces and uses these coordinate results; that stronger result is not being audited here.

The implementations at `lean/AnalysisBase/BoundedVariation/RectangleLimit.lean:203` and `:455` agree with the targets at `Challenges/AnalysisBase/BoundedVariation/RectangleLimit.lean:35` and `:75`. The first derivative direction is (1,0) and its boundary terms are at t=b,a; the second is (0,1) and its boundary terms are at x=d,c. In both, the limit is positive Jordan pairing minus the boundary term, whose outward-normal signs are upper minus lower. All four kinds of integrability asserted by the note are present as conjuncts, including both Jordan components separately. The tests converge uniformly on the closed rectangle, not merely its interior or almost everywhere.

## Binder tables

The coordinate-only generalization is permitted by plan.md section 14's concrete Euclidean calculus setting, and serves the identified rectangle BV application. The source's BV hypotheses imply every ruled analytic row, but the auxiliary theorem only needs these weaker hypotheses. The independent argument below validates that extension. Each theorem is tabulated separately; no project-defined structure is used.

### t coordinate

| Binder or hypothesis | Classification |
|---|---|
| a : ℝ, first lower endpoint | ruled (plan.md section 14) |
| b : ℝ, first upper endpoint | ruled (plan.md section 14) |
| c : ℝ, second lower endpoint | ruled (plan.md section 14) |
| d : ℝ, second upper endpoint | ruled (plan.md section 14) |
| hab : a < b | ruled (plan.md section 14) |
| hcd : c < d | ruled (plan.md section 14) |
| f : ℝ × ℝ → ℝ | ruled (plan.md section 14) |
| hf : IntegrableOn f Ω | ruled (plan.md section 14) |
| μ_t : SignedMeasure (ℝ × ℝ) | ruled (plan.md section 14) |
| hμ_t_disj : measure vanishes on every measurable set disjoint from Ω | standing |
| A : Set (ℝ × ℝ) inside the support condition | standing |
| MeasurableSet A inside the support condition | typing |
| Disjoint A Ω inside the support condition | standing |
| f_a : ℝ → ℝ, lower-side trace | ruled (plan.md section 14) |
| f_b : ℝ → ℝ, upper-side trace | ruled (plan.md section 14) |
| hfa : integrability of f_a on (c,d) | source |
| hfb : integrability of f_b on (c,d) | source |
| hgreen : coordinate Gauss–Green equality for the given f, measure and traces | ruled (plan.md section 14) |
| ζ : ℝ × ℝ → ℝ inside hgreen | source |
| ContDiff ℝ 1 ζ inside hgreen | source |
| f_k : ℕ → ℝ × ℝ → ℝ | ruled (plan.md section 14) |
| g_k : ℕ → ℝ × ℝ → ℝ, weak coordinate derivatives | ruled (plan.md section 14) |
| hf_k : each f_k is integrable on Ω | ruled (plan.md section 14) |
| k : ℕ inside hf_k | source |
| hg_k : each g_k is integrable on Ω | ruled (plan.md section 14) |
| k : ℕ inside hg_k | source |
| hzero_k : coordinate integration by parts with no boundary term | ruled (plan.md section 14) |
| k : ℕ inside hzero_k | source |
| ζ : ℝ × ℝ → ℝ inside hzero_k | source |
| ContDiff ℝ 1 ζ inside hzero_k | source |
| hf_tendsto : L¹ convergence of f_k to f | standing |
| k : ℕ in the sequence in hf_tendsto | source |
| M : ℝ, given uniform mass bound | source |
| hM : ∀ k, integral of abs (g_k k) ≤ M | standing |
| k : ℕ inside hM | source |
| φ_k : ℕ → ℝ × ℝ → ℝ | source |
| φ : ℝ × ℝ → ℝ | source |
| hφ_k_cont : each φ_k continuous on K | source |
| k : ℕ inside hφ_k_cont | source |
| hφ_cont : φ continuous on K | source |
| hφ_unif : uniform convergence on K | source |
| ε : ℝ inside hφ_unif | source |
| 0 < ε inside hφ_unif | source |
| k : ℕ eventually atTop inside hφ_unif | source |
| z : ℝ × ℝ inside hφ_unif | source |
| z ∈ K inside hφ_unif | source |
| k : ℕ in the integrability conclusion | source |
| k : ℕ in the sequence whose limit is asserted | source |
| z : ℝ × ℝ, bound variable in the volume and Jordan integrals | typing |
| x : ℝ, bound variable in the side integral | typing |


### x coordinate

| Binder or hypothesis | Classification |
|---|---|
| a : ℝ, first lower endpoint | ruled (plan.md section 14) |
| b : ℝ, first upper endpoint | ruled (plan.md section 14) |
| c : ℝ, second lower endpoint | ruled (plan.md section 14) |
| d : ℝ, second upper endpoint | ruled (plan.md section 14) |
| hab : a < b | ruled (plan.md section 14) |
| hcd : c < d | ruled (plan.md section 14) |
| f : ℝ × ℝ → ℝ | ruled (plan.md section 14) |
| hf : IntegrableOn f Ω | ruled (plan.md section 14) |
| μ_x : SignedMeasure (ℝ × ℝ) | ruled (plan.md section 14) |
| hμ_x_disj : measure vanishes on every measurable set disjoint from Ω | standing |
| A : Set (ℝ × ℝ) inside the support condition | standing |
| MeasurableSet A inside the support condition | typing |
| Disjoint A Ω inside the support condition | standing |
| f_c : ℝ → ℝ, lower-side trace | ruled (plan.md section 14) |
| f_d : ℝ → ℝ, upper-side trace | ruled (plan.md section 14) |
| hfc : integrability of f_c on (a,b) | source |
| hfd : integrability of f_d on (a,b) | source |
| hgreen : coordinate Gauss–Green equality for the given f, measure and traces | ruled (plan.md section 14) |
| ζ : ℝ × ℝ → ℝ inside hgreen | source |
| ContDiff ℝ 1 ζ inside hgreen | source |
| f_k : ℕ → ℝ × ℝ → ℝ | ruled (plan.md section 14) |
| h_k : ℕ → ℝ × ℝ → ℝ, weak coordinate derivatives | ruled (plan.md section 14) |
| hf_k : each f_k is integrable on Ω | ruled (plan.md section 14) |
| k : ℕ inside hf_k | source |
| hh_k : each h_k is integrable on Ω | ruled (plan.md section 14) |
| k : ℕ inside hh_k | source |
| hzero_k : coordinate integration by parts with no boundary term | ruled (plan.md section 14) |
| k : ℕ inside hzero_k | source |
| ζ : ℝ × ℝ → ℝ inside hzero_k | source |
| ContDiff ℝ 1 ζ inside hzero_k | source |
| hf_tendsto : L¹ convergence of f_k to f | standing |
| k : ℕ in the sequence in hf_tendsto | source |
| M : ℝ, given uniform mass bound | source |
| hM : ∀ k, integral of abs (h_k k) ≤ M | standing |
| k : ℕ inside hM | source |
| φ_k : ℕ → ℝ × ℝ → ℝ | source |
| φ : ℝ × ℝ → ℝ | source |
| hφ_k_cont : each φ_k continuous on K | source |
| k : ℕ inside hφ_k_cont | source |
| hφ_cont : φ continuous on K | source |
| hφ_unif : uniform convergence on K | source |
| ε : ℝ inside hφ_unif | source |
| 0 < ε inside hφ_unif | source |
| k : ℕ eventually atTop inside hφ_unif | source |
| z : ℝ × ℝ inside hφ_unif | source |
| z ∈ K inside hφ_unif | source |
| k : ℕ in the integrability conclusion | source |
| k : ℕ in the sequence whose limit is asserted | source |
| z : ℝ × ℝ, bound variable in the volume and Jordan integrals | typing |
| t : ℝ, bound variable in the side integral | typing |


`SignedMeasure` is an upstream finite signed measure, not a project bundle. Its Jordan measures are finite positive measures. Neither a project BV structure nor an unproved proposition without arguments occurs in these signatures. The assumptions are named formulas rather than a package concealing an extra compactness or trace hypothesis.

## Independent justification and constants

Let Ω be the open rectangle and K its compact closure. The condition that μ vanishes on every measurable set disjoint from Ω implies that both Jordan measures vanish on Ωᶜ: apply it also to measurable subsets of Ωᶜ intersected with a Hahn decomposition. It is stronger than merely μ(Ωᶜ)=0, which would allow cancellation. Thus continuous functions on K are integrable against both finite Jordan measures, and arbitrary extensions away from K do not affect the result. Continuous functions on K are bounded; multiplying by each L¹ derivative or trace gives every asserted product integrability. Global C¹ test derivatives are bounded on K, making all integrals in hgreen and hzero_k genuine as well.

For a fixed global C¹ test ζ, integration by parts and L¹ convergence give ∫ζ g_k→-∫f∂_tζ. Gauss–Green identifies this limit as Λ(ζ)=∫ζ dμ_t-∫(f_bζ(b,·)-f_aζ(a,·)). Its operator bound on C(K) is at most the sum of the two Jordan masses and the two L¹ trace norms. Polynomials restricted to K are uniformly dense in C(K), so choose a globally C¹ ζ with ||ζ-φ||_K<δ. Then

    |∫φ_k g_k - Λ(φ)|
      ≤ M ||φ_k-ζ||_K + |∫ζ g_k - Λ(ζ)| + ||Λ|| δ.

Uniform convergence, followed by δ→0, proves the limit. The x-coordinate proof is identical with the two axes exchanged. This argument uses no control of the other derivative, no bounded variation of f_k in the other coordinate, and no assumption that f_k vanishes on the other sides. It proves the ruled generalization independently of the Lean proof.

There are no new existential constants or traces in either conclusion. All data, including the traces, are fixed before convergence is asserted. M is a single input bounding every k and is automatically nonnegative. Proof-only approximation tolerances may depend on M, the Jordan masses, the trace L¹ norms and the requested error; the index of convergence may also depend on the given sequences and test functions. No uniform convergence rate over all input data is claimed. This matches the source's Appendix A.

## Vacuity, boundary checks, and known traps

For a nonzero explicit instance on (0,1)², take f_k=f=t(1-t), g_k=1-2t, μ_t with density 1-2t on Ω, and f_a=f_b=0. All t-hypotheses hold with M=1, including the full integration-by-parts formula; the functions do not vanish on the x-sides. With φ_k=φ=t, the common pairing is ∫₀¹ t(1-2t)dt=-1/6. This tests that the statement does not accidentally require zero trace on all four sides. Exchanging t and x gives the second theorem's example. All-zero data are also admissible.

To test the boundary correction, use zero-trace cutoffs approaching f(t,x)=t on (0,1)², μ_t=volume restricted to Ω, f_a=0, f_b=1, and φ=1. The integral of each zero-trace derivative is 0, while the interior measure pairing is 1; subtracting the upper boundary term 1 gives exactly 0. Omitting the boundary term would be false. Integrals over c..d and a..b have the forward orientation because hab,hcd are strict; differences between open intervals and interval-integral endpoints have Lebesgue measure zero, and corner values do not alter the side integrals.

No integral in the hypotheses or conclusion is saved by the totalized nonintegrable default. The L¹ convergence integral is genuine from hf_k and hf. fderiv is applied only to C¹ tests, not to the possibly nonsmooth f. The approximation uses all global C¹ functions, not an erroneous identification of HasCompactSupport with support inside Ω. There is no extraction of a weakly convergent subsequence from L¹ boundedness: the entire sequence has prescribed L¹ convergence and a prescribed Gauss–Green limit. All pairings are scalar, with no concealed vector-valued Radon–Nikodym condition or (L∞)*=L¹ assertion. The geometric specialization and given-traces scope are readable and clearly disclosed, so this is not a weak auxiliary target advertised as the full paper lemma. No discrepancy was found in the cited source passage or its recorded misprints.

Verdict: PASS — both coordinate statements faithfully express the stated given-traces project lemma, including integrability and the boundary correction.

## Mechanical checks and scope of verification

`mfg.py coherence` was run against an export whose input hash matches this tree. It reported no mechanical warning for this note, including no argument-free project `Prop` in the statement closure. Its sole global failure was the stale `docs/ledger.csv`; no ledger was rewritten. This is a source-and-statement audit with selected proof inspection, not a new build or kernel replay. No other comparison of this note or seeded-test answer was read. The premises-first process deviation disclosed above remains a limitation; a fresh independent reading is needed to satisfy that procedural requirement fully.

Form validation: `mfg.py audit-form` accepted this comparison. A whitespace-normalized textual comparison also found every audited theorem signature identical to its challenge target. Only the six requested comparison files were modified; no audit record or Git write command was run.

# Fidelity comparison: Extragradient-Ergodic-Rate

## Source reconstruction, recorded before opening the audited Lean or challenge

The checked printed source is Charles Meynard, *Extragradient methods for mean field games of controls and mean field type FBSDEs*, [arXiv:2602.14621v3](https://arxiv.org/pdf/2602.14621), pp. 5 and 10–12. The local `literature/` collection (including the main checkout's collection) does not contain this paper. The related formalization README uses the earlier numbering Lemma 1.2 / Theorems 2.5, 2.6, 2.11 / Corollary 3.2; the accessible printed revision instead numbers the corresponding dual-extrapolation, ergodic and linear results 1.4, 2.9 and 2.11. I do not claim to have checked an unavailable earlier PDF. The notes explicitly describe extracted project lemmas rather than full MFG/FBSDE theorems; no bibliography key has been invented.

The printed control-space result takes any initial control, a positive step with γ Lip(v)≤1, and the solution of its variational inequality, under strong monotonicity with positive modulus. It bounds the squared error of the midpoint average by initial squared distance/(2γ c n) for every n≥1; the proof also bounds partial sums of squared midpoint errors. The FBSDE application observes reconstructed variables rather than controls. An arbitrary observation map Φ is not a printed theorem: for the extracted engine its justified replacement must be the explicit inequality c‖Φx−Φy‖²≤〈v(x)−v(y),x−y〉 for every x,y, with c>0. The VI must hold against every test point. Averaging is in the observation space; continuity, linearity or injectivity of Φ should not be smuggled in. Summability alone must not be used to claim an o(1/n) rate.

## Binder and hypothesis table

Here `source` refers to the extracted mathematical engine in the related formalization, distinguished above from the printed application. Nested quantifiers are also listed; there are no project-defined structures or bundles in these target statements. Mathlib algebraic typeclasses are not extra project hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| `K : Type*` (including its universe level) | typing |
| `[NormedAddCommGroup K]` | standing |
| `[InnerProductSpace ℝ K]`: real inner-product geometry without completeness | ruled (plan.md section 14, functional-analysis setting; proof sketch below) |
| `E : Type*` (including its universe level) | typing |
| `[NormedAddCommGroup E]` | standing |
| `[InnerProductSpace ℝ E]`: observation-space geometry | source |
| `v : K → K` | source |
| `Φ : K → E`: arbitrary observation map | source |
| `L : ℝ` | source |
| `c : ℝ` | source |
| `γ : ℝ` | source |
| `hc : 0 < c` | source |
| `hγ : 0 < γ` | source |
| `hv_lip`: global L bound on v | source |
| `hstep : γ * L ≤ 1` | source |
| `hmono`: c times squared Φ-distance is bounded by the monotone pairing | source |
| `α : ℕ → K` | source |
| `hα`: recurrence at every natural index | source |
| `αStar : K` | source |
| `hvi`: VI against every point of K | source |
| `x : K` in `hv_lip` and separately in `hmono` | source |
| `y : K` in `hv_lip` and separately in `hmono` | source |
| `i : ℕ` in `hα` | source |
| `x : K` in `hvi` | source |
| `n : ℕ` in the first conclusion | source |
| `0 < n`: guard for the average and denominator | source |
| `i ∈ Finset.range n` in the average | typing |
| `i : ℕ` in the summable scalar sequence | source |

## Source against note; note against Lean

The exact generalized source is `<private source>/HilbertExtragradient.lean:301`, `eg_ergodic_general_monotone_rate`. It already has the observation map, both real inner product spaces, the same coercive pairing, the VI and both conclusions. Thus this is a source engine for several printed applications, not a claim that the paper itself printed arbitrary Φ. Replacing the canonical orbit by the recurrence is equivalent by induction. `lean/AnalysisBase/Monotone/Extragradient.lean:604` and `Challenges/AnalysisBase/Monotone/Extragradient.lean:62` preserve every quantifier and coefficient in the note's mathematical statement.

The quantity decaying as O(1/n) is the **squared norm of the average error**. The unsquared norm has the corresponding O(n^(-1/2)) estimate; the brief summary must be read with the displayed square. Averaging Φ(midpoint), rather than applying Φ to the average, is essential because Φ need not be linear. Summability is of the nonnegative real sequence of squared errors, not an E-valued infinite sum. The scalar bound is explicit: ‖αStar−α_0‖²/(2γcn). A witness to scalar summability may depend on the orbit and Φ; no independent uniform constant is hidden in that assertion.

## Independent proof and allowed generality

Put z_i=α_i−γv(α_i), e_i=Φ(z_i)−Φ(αStar). Monotonicity and the VI give `c‖e_i‖² ≤ 〈v(z_i),z_i−αStar〉`. The regret bound therefore gives partial sums `Σ_(i<n) ‖e_i‖² ≤ ‖αStar−α_0‖²/(2γc)` for every n. A nonnegative real series with bounded partial sums converges. For n>0, the triangle and scalar Cauchy–Schwarz inequalities give `‖Σ e_i‖² ≤ n Σ‖e_i‖²`; divide by n². No completeness of K or E is used, only completeness of ℝ for the scalar series. This proves the generalized setting allowed by plan.md section 14 and identifies its use for partial observables.

## Vacuity, definitions, junk values, readability and strength

A nontrivial witness is K=E=ℝ, v=Φ=id, L=c=1, γ=1/2, αStar=0, α_i=(3/4)^i. To test that Φ is not assumed injective, take K=ℝ², E=ℝ, v(x₁,x₂)=(x₁,0) and Φ(x₁,x₂)=x₁, with the same constants; the second coordinate remains free. The full-space VI is equivalent to v(αStar)=0 by testing x=αStar−v(αStar), so it is an ordinary root condition, not an impossible assumption. n=0 is explicitly excluded from the average estimate; γ,c,n are positive in every denominator. Negative L can only occur for singleton K, where Φ is constant and both conclusions remain true. No integral, derivative, totalized infinite sum, representative choice, or project bundle occurs. No little-o claim is inferred from summability. The target gives both announced conclusions, and none of the compact-support, L∞ duality or weak-L¹ traps applies; the vector-space hypotheses are explicit.

Verdict: PASS
The arbitrary-observable engine is faithfully stated, with genuine scalar summability and the correctly squared O(1/n) error bound.

## Mechanical evidence and scope

The current export was checked as current before running `mfg.py coherence` without write options. Its only failure was the pre-existing stale `docs/ledger.csv`; it also reported 395 upstream declarations without notes project-wide. No fixed, argument-free `Prop` warning occurred for this target. Its exported local statement closure contains only the target theorem, so no project predicate, hidden structure field, or assumed theorem can be concealed in it. The current challenge export records this target as passed; this is existing checked evidence, not a new compilation or kernel replay in this audit. No other comparison or seeded-test fixture was read, and no audit record was written.

Coherence specifically warned that `EXTRAGRADIENT-HILBERT-RATES` is still claimed although this theorem is proved. That is a task-lifecycle warning, not a missing mathematical premise; no task record was changed.

Form validation: `mfg.py audit-form` accepted this comparison with no form errors on 18 December 2026.

# Fidelity comparison: Extragradient-Regret-Bound

## Source reconstruction, recorded before opening the audited Lean or challenge

The checked printed source is Charles Meynard, *Extragradient methods for mean field games of controls and mean field type FBSDEs*, [arXiv:2602.14621v3](https://arxiv.org/pdf/2602.14621), pp. 5 and 10–12. The local `literature/` collection (including the main checkout's collection) does not contain this paper. The related formalization README uses the earlier numbering Lemma 1.2 / Theorems 2.5, 2.6, 2.11 / Corollary 3.2; the accessible printed revision instead numbers the corresponding dual-extrapolation, ergodic and linear results 1.4, 2.9 and 2.11. I do not claim to have checked an unavailable earlier PDF. The notes explicitly describe extracted project lemmas rather than full MFG/FBSDE theorems; no bibliography key has been invented.

The source's constant-step argument fixes an arbitrary initial control in its real Hilbert control space and a positive step with γ Lip(v)≤1. For every comparison control and every positive finite horizon, the sum of pairings of midpoint operator values against midpoint-minus-comparison is bounded by the initial squared distance divided by 2γ. The parent MFG theorem has stronger coefficient and strong-monotonicity assumptions; this intermediate estimate uses only global Lipschitzness and the explicit two-stage recurrence, not a solution, monotonicity, probability, or completeness. The zero horizon should also satisfy the empty-sum bound.

## Binder and hypothesis table

Here `source` refers to the extracted mathematical engine in the related formalization, distinguished above from the printed application. Nested quantifiers are also listed; there are no project-defined structures or bundles in these target statements. Mathlib algebraic typeclasses are not extra project hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| `K : Type*` (including its universe level) | typing |
| `[NormedAddCommGroup K]` | standing |
| `[InnerProductSpace ℝ K]`: real inner-product geometry without completeness | ruled (plan.md section 14, functional-analysis setting; proof sketch below) |
| `v : K → K` | source |
| `L : ℝ`: supplied global Lipschitz bound | source |
| `γ : ℝ` | source |
| `hγ : 0 < γ` | source |
| `hv_lip`: global norm inequality | source |
| `hstep : γ * L ≤ 1` | source |
| `α : ℕ → K`: any orbit, with free initial value | source |
| `hα`: two-stage recurrence for all indices | source |
| `x : K`: arbitrary comparator | source |
| `n : ℕ`: arbitrary horizon | source |
| `x : K` inside `hv_lip` | source |
| `y : K` inside `hv_lip` | source |
| `i : ℕ` inside `hα` | source |
| `i ∈ Finset.range n` in the conclusion | typing |

## Source against note; note against Lean

The extracted source is `<private source>/HilbertExtragradient.lean:242`. Replacing the explicitly constructed `egSeq` by any sequence satisfying the same recurrence loses no initial values: induction gives α_i=egSeq(v,γ,α_0)_i. The note's display is exactly `lean/AnalysisBase/Monotone/Extragradient.lean:589` and the target at `Challenges/AnalysisBase/Monotone/Extragradient.lean:49`. In particular v is evaluated at the midpoint on the left; this is not the usually false forward-step substitute. No monotonicity, root or VI premise was slipped into this intermediate estimate. All constants are explicit; the bound depends only on γ and the initial comparator distance, with L used for the admissible step range.

## Independent proof and allowed generality

Specialize dual extrapolation to X_i=α_i, Xmid_i=α_i−γv(α_i), Y_i=γ⁻¹α_i, V_i=v(α_i), Vmid_i=v(Xmid_i), with constant γ. Its inverse-step correction is zero. When L≥0, the error is at most `(γ L²−γ⁻¹) ‖Xmid_i−X_i‖² ≤ 0`. If L<0, the Lipschitz inequality for any distinct x,y would bound a nonnegative norm by a negative number, so K is a singleton and every norm and pairing is zero. This also repairs the implicit sign step in the note's proof sketch. Division by 2 yields the required estimate. No completeness or measure-space assumptions enter, justifying the real-inner-product setting under plan.md section 14.

## Vacuity, definitions, junk values, readability and strength

Take K=ℝ, v(x)=x, L=1, γ=1/2, α_i=(3/4)^i a for arbitrary a. These are nonstationary admissible orbits when a≠0. At γL=1, the estimate still holds although outer convergence need not. At n=0 the bound is 0≤‖x−α_0‖²/(2γ). For L=0 a nonzero constant operator is permitted; its linearly moving orbit is also covered. The only division uses γ>0. There are no custom definitions in the target closure, derivatives, integrals, or choices. It is the actual accumulated-regret estimate, not a theorem asserting its own premises; standard inner-product notation keeps it readable. No compact-support, scalar-duality, or weak-L¹ argument is involved.

Verdict: PASS
The full regret estimate and every hypothesis match the extracted source and note, including the endpoint and harmless negative-L singleton case.

## Mechanical evidence and scope

The current export was checked as current before running `mfg.py coherence` without write options. Its only failure was the pre-existing stale `docs/ledger.csv`; it also reported 395 upstream declarations without notes project-wide. No fixed, argument-free `Prop` warning occurred for this target. Its exported local statement closure contains only the target theorem, so no project predicate, hidden structure field, or assumed theorem can be concealed in it. The current challenge export records this target as passed; this is existing checked evidence, not a new compilation or kernel replay in this audit. No other comparison or seeded-test fixture was read, and no audit record was written.

No task warning was emitted for this note.

Form validation: `mfg.py audit-form` accepted this comparison with no form errors on 18 December 2026.

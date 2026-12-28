# Fidelity comparison: Extragradient-Dual-Extrapolation

## Source reconstruction, recorded before opening the audited Lean or challenge

The checked printed source is Charles Meynard, *Extragradient methods for mean field games of controls and mean field type FBSDEs*, [arXiv:2602.14621v3](https://arxiv.org/pdf/2602.14621), pp. 5 and 10–12. The local `literature/` collection (including the main checkout's collection) does not contain this paper. The related formalization README uses the earlier numbering Lemma 1.2 / Theorems 2.5, 2.6, 2.11 / Corollary 3.2; the accessible printed revision instead numbers the corresponding dual-extrapolation, ergodic and linear results 1.4, 2.9 and 2.11. I do not claim to have checked an unavailable earlier PDF. The notes explicitly describe extracted project lemmas rather than full MFG/FBSDE theorems; no bibliography key has been invented.

The source allows arbitrary vectors X_i, Y_i, V_i and midpoint vectors in a real Hilbert space, with positive nonincreasing steps. Initially Y_1=X_1/γ_1; at each step the midpoint is X_i−γ_i V_i, Y_{i+1}=Y_i−Vbar_i and X_{i+1}=γ_{i+1}Y_{i+1}. The test vector and finite horizon are arbitrary. There is no monotonicity or Lipschitz premise on these arbitrary direction sequences. The conclusion bounds twice the summed pairings by initial distance, the change in inverse step times the test-vector norm squared, and the sum of stepwise squared-direction errors. Indexing from zero is a reindexing; completeness is not used by this finite algebraic estimate.

## Binder and hypothesis table

Here `source` refers to the extracted mathematical engine in the related formalization, distinguished above from the printed application. Nested quantifiers are also listed; there are no project-defined structures or bundles in these target statements. Mathlib algebraic typeclasses are not extra project hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| `K : Type*` (including its universe level) | typing |
| `[NormedAddCommGroup K]` | standing |
| `[InnerProductSpace ℝ K]`: real inner-product geometry without completeness | ruled (plan.md section 14, functional-analysis setting; proof sketch below) |
| `X : ℕ → K`: arbitrary outer vectors | source |
| `Xmid : ℕ → K`: arbitrary midpoint vectors | source |
| `Y : ℕ → K`: arbitrary dual vectors | source |
| `V : ℕ → K`: arbitrary directions | source |
| `Vmid : ℕ → K`: arbitrary midpoint directions | source |
| `γ : ℕ → ℝ` | source |
| `hγ_pos`: every step is strictly positive | source |
| `hγ_antitone`: γ(i+1)≤γ(i) for every i | source |
| `hY₀`: initial scaling relation | source |
| `hXmid`: midpoint recurrence for every i | source |
| `hY_succ`: dual recurrence for every i | source |
| `hX_succ`: outer scaling for every i | source |
| `x : K`: arbitrary comparison vector | source |
| `n : ℕ`: arbitrary finite horizon, including zero | source |
| `i : ℕ` in each of the five universally quantified sequence hypotheses | source |
| `i ∈ Finset.range n` in both finite sums | typing |

## Source against note; note against Lean

The extracted source is `<private source>/HilbertExtragradient.lean:119`. After replacing its namespace, the zero-indexed formula and every premise are preserved. The source's one-indexed companion confirms that the inverse step at the end is γ_n for indices i<n, not γ_(n−1). The note's display agrees term by term with `lean/AnalysisBase/Monotone/Extragradient.lean:561` and `Challenges/AnalysisBase/Monotone/Extragradient.lean:30`: factor 2, signs, all squared norms, initial index, terminal inverse step, and all four recurrence constraints. Neither Lipschitzness nor monotonicity of the directions has been added. There is no existential constant or witness: all coefficients and dependence on x, n and the sequences are explicit.

## Independent proof and allowed generality

Write g=γ_i, h=γ_(i+1). The initial scaling and outer recursion imply X_i=gY_i for every i. Expanding the norm squares shows that the right side of the one-step telescoping inequality minus 2〈Vmid_i,Xmid_i−x〉 equals

`(g−h) ‖Y_(i+1)‖² ≥ 0`.

Summing gives the displayed right side minus the nonnegative terminal energy ‖x−X_n‖²/γ_n. Dropping that energy proves the target. This computation uses only inner-product identities and finite sums, so it works in a noncomplete real inner product space; this checks the section-14 generalization rather than merely citing it. The identified use is the subsequent regret and convergence estimates.

## Vacuity, definitions, junk values, readability and strength

For a concrete nonzero witness on ℝ, take γ_i=1, Y_i=X_i=1−i, V_i=Vmid_i=1 and Xmid_i=−i. Every recurrence holds. At n=0 both sums and the inverse-step difference vanish and only a nonnegative initial energy remains. Every denominator is nonzero by `hγ_pos`; there is no derivative, integral, quotient representative, or arbitrary-choice definition in the target. The recurrences are ordinary vector recurrences and the theorem supplies the full finite-horizon estimate. The compact-support, L∞-duality and L¹ weak-compactness traps do not arise; the required vector geometry is explicit.

Verdict: PASS
The source engine, note and challenge agree, and the extension from Hilbert spaces to real inner product spaces is justified by the finite algebraic proof.

## Mechanical evidence and scope

The current export was checked as current before running `mfg.py coherence` without write options. Its only failure was the pre-existing stale `docs/ledger.csv`; it also reported 395 upstream declarations without notes project-wide. No fixed, argument-free `Prop` warning occurred for this target. Its exported local statement closure contains only the target theorem, so no project predicate, hidden structure field, or assumed theorem can be concealed in it. The current challenge export records this target as passed; this is existing checked evidence, not a new compilation or kernel replay in this audit. No other comparison or seeded-test fixture was read, and no audit record was written.

No task warning was emitted for this note.

Form validation: `mfg.py audit-form` accepted this comparison with no form errors on 18 December 2026.

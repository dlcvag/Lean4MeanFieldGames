# Fidelity comparison: Extragradient-Boundary-Step-Counterexample

## Source reconstruction, recorded before opening the audited Lean or challenge

The checked printed source is Charles Meynard, *Extragradient methods for mean field games of controls and mean field type FBSDEs*, [arXiv:2602.14621v3](https://arxiv.org/pdf/2602.14621), pp. 5 and 10–12. The local `literature/` collection (including the main checkout's collection) does not contain this paper. The related formalization README uses the earlier numbering Lemma 1.2 / Theorems 2.5, 2.6, 2.11 / Corollary 3.2; the accessible printed revision instead numbers the corresponding dual-extrapolation, ergodic and linear results 1.4, 2.9 and 2.11. I do not claim to have checked an unavailable earlier PDF. The notes explicitly describe extracted project lemmas rather than full MFG/FBSDE theorems; no bibliography key has been invented.

There is no printed theorem for this example. The related formalization README identifies an endpoint sharpness example for the explicit algorithm. Fix the real line, v(x)=x, the zero 0, step γ=1 and initial point 1. The source algorithm is α_{i+1}=α_i−v(α_i−v(α_i)). Every natural index is quantified, and every sequence satisfying this initial value and recurrence must remain at 1, with midpoint 0. No extra Lipschitz, monotonicity, or convergence premise is needed; the example itself must establish the operator's 1-Lipschitz and 1-strongly-monotone properties.

## Binder and hypothesis table

Here `source` refers to the extracted mathematical engine in the related formalization, distinguished above from the printed application. Nested quantifiers are also listed; there are no project-defined structures or bundles in these target statements. Mathlib algebraic typeclasses are not extra project hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| `x : ℝ` in the Lipschitz assertion | source |
| `y : ℝ` in the Lipschitz assertion | source |
| `x : ℝ` in the strong-monotonicity assertion | source |
| `y : ℝ` in the strong-monotonicity assertion | source |
| `α : ℕ → ℝ`: arbitrary sequence | source |
| `α 0 = 1`: initial value premise | source |
| Two-stage recurrence premise with v=id and step 1 | source |
| `i : ℕ` in that recurrence | source |
| `n : ℕ` in the conclusion | source |

## Source against note; note against Lean

The source engine's sharpness remark is `<private source>/HilbertExtragradient.lean:833`, `counterexample_eg_boundary_step_no_last_iterate`. Its concrete canonical orbit is replaced by a universal conditional statement about every orbit with the same initial value and recurrence. This is equivalent, since the recurrence uniquely determines the sequence and has the explicit witness α_n=1. The three operator facts and both iterate assertions agree with `lean/AnalysisBase/Monotone/Extragradient.lean:645` and `Challenges/AnalysisBase/Monotone/Extragradient.lean:96`. No choice of a favorable orbit is hidden, and the Lipschitz and monotonicity assertions are conclusions, not assumptions. All data and constants are fixed; there are no existential witnesses or constant-dependence restrictions.

## Direct verification, definitions and vacuity

For v=id on ℝ, ‖v(x)−v(y)‖=‖x−y‖ and 〈v(x)−v(y),x−y〉=‖x−y‖²; v(0)=0. The midpoint is α_i−α_i=0. The recurrence reduces to α_(i+1)=α_i; induction from α_0=1 proves α_n=1 for every n, including zero. Thus every midpoint is exactly zero while every outer-iterate distance to the unique zero is exactly one. The hypotheses are jointly satisfiable by the explicit constant sequence, so the conditional conclusion is not vacuous. Here “does not converge” in the sharpness discussion means **does not converge to the solution zero**: the constant sequence does of course converge to 1 in the ordinary topological sense.

The body of `id` is the identity and the real inner product is ordinary multiplication. No project definition or bundle occurs in the target closure. No division, derivative, integral, quotient representative or arbitrary choice occurs. This is a genuine endpoint counterexample to convergence to the root, not merely a failure to establish a rate. It does not contradict the ergodic result because every midpoint already equals the root. None of the support, duality, vector-target or weak-L¹ traps is involved.

Verdict: PASS
The fixed scalar example is nonvacuous and establishes every advertised operator and iterate identity, showing the necessity of the strict step condition for convergence to the root.

## Mechanical evidence and scope

The current export was checked as current before running `mfg.py coherence` without write options. Its only failure was the pre-existing stale `docs/ledger.csv`; it also reported 395 upstream declarations without notes project-wide. No fixed, argument-free `Prop` warning occurred for this target. Its exported local statement closure contains only the target theorem, so no project predicate, hidden structure field, or assumed theorem can be concealed in it. The current challenge export records this target as passed; this is existing checked evidence, not a new compilation or kernel replay in this audit. No other comparison or seeded-test fixture was read, and no audit record was written.

No task warning was emitted for this note.

Form validation: `mfg.py audit-form` accepted this comparison with no form errors on 18 December 2026.

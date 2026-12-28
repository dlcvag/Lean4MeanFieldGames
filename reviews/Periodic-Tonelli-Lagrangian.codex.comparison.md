# Fidelity comparison: Periodic-Tonelli-Lagrangian

## Source premises reconstructed first

Source inspected: `literature/books/Tran2021/` in the main checkout (the audit worktree has no literature directory). The following reconstruction was written before opening the target Lean or challenges.

Standing assumptions: dimension n is finite; position lies in the flat unit torus, velocity in real Euclidean n-space; L is autonomous, C² jointly, and periodic in position. There exists θ>0 such that θ|w|² ≤ D²vv L(y,v)[w,w] ≤ θ⁻¹|w|² for every y,v,w. Time horizon T is positive. Integrals are Lebesgue integrals; AC paths have an almost-everywhere velocity. Infinite positive action cannot beat a finite-action competitor. `appendix-minimizers.tex:19–25`, display `eq: L Tonelli`, is precisely the jointly C² and two-sided uniform velocity-Hessian condition above. Quadratic growth and linear growth of D_v L are consequences, not extra hypotheses. θ is an existential positive witness, not a bound allowed to vary with y or v.

Verdict: PASS

The structure and its constructor encode exactly the five stated conditions, with no hidden solvability, minimizer-existence or regularity conclusion among their fields.

## Binder and field inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` (or `d`): dimension of `Euc = EuclideanSpace ℝ (Fin n)` | standing |
| `L : Euc n → Euc n → ℝ`: autonomous Lagrangian | source |
| `θ : ℝ`: a fixed uniform Hessian-bound witness | source |
| `hL : IsPeriodicTonelli L θ` | standing |
| `theta_pos : 0 < θ` (also a constructor argument) | source |
| `periodic : ∀ v, IsPeriodic (fun y => L y v)` (also a constructor argument) | standing |
| `contDiff : ContDiff ℝ 2 (Function.uncurry L)` (also a constructor argument) | source |
| `hess_lower : ∀ y v w, θ * ‖w‖² ≤ D²vv L(y,v)[w,w]` (also a constructor argument) | source |
| `hess_upper : ∀ y v w, D²vv L(y,v)[w,w] ≤ θ⁻¹ * ‖w‖²` (also a constructor argument) | source |
| `y : Euc n` in each Hessian field | source |
| `v : Euc n` in periodicity and each Hessian field | source |
| `w : Euc n` in each Hessian field | source |
| `k : Fin n → ℤ` in `IsPeriodic` | standing |
| `x : Euc n` in `IsPeriodic`; invariance under `x ↦ x + k` | standing |

## Source → note → Lean

`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46` gives precisely `theta_pos`, `periodic`, `contDiff`, `hess_lower`, and `hess_upper`. `IsPeriodicTonelli.mk` takes those five proofs and no extra mathematical hypothesis. The note's numbered clauses match these fields. Joint C² is on the uncurried function, not merely separate differentiability. The second derivative is a bilinear continuous map evaluated twice on the same direction, which is the Hessian quadratic form; no entrywise matrix order has been substituted.

The source's existential θ is exposed as a parameter of the predicate. Saying that L has the source property means there exists a positive θ satisfying this predicate; the predicate does not claim every θ works. In positive dimension the two bounds force θ≤1; in dimension zero the unique direction is zero, a harmless degenerate extension.

## Separate definition checks

- Body: PASS. Exactly the two uniform quadratic-form inequalities plus regularity and periodicity.
- Carrier/type: PASS. Real Euclidean space is the specified calculus setting; periodic position functions encode functions on the unit torus.
- Representatives: PASS. Translating position by a lattice vector leaves L and its differentiated velocity maps unchanged, so each condition is independent of the position lift.
- Characterization: PASS. A C² function on the flat torus lifts to exactly such a jointly C² periodic function, and conversely a periodic C² function descends. There is no additional growth field; growth is derived.
- Arbitrary choice/junk: PASS. No `Classical.choose` occurs. Joint C² makes both Fréchet derivatives genuine everywhere; θ>0 makes inversion genuine.

The example L(y,v)=‖v‖²/2−V(y), with periodic C² V, satisfies the predicate for θ=1. L=0 in positive dimension fails the lower Hessian bound, and L=‖v‖⁴ fails the upper bound. The predicate is neither empty nor automatically true, and is readable as the source's standing assumption. There is no theorem target being substituted for an unproved result.

## Mechanical checks and scope

The compiled export was checked current before running read-only `mfg.py coherence`. It printed no argument-free `Prop` warning for any target; the target closures were also inspected directly with `coherence.disguised_theorems`, returning no warnings. Coherence did report this note's generated book page out of sync and the ledger out of date, plus a project-wide count of 489 missing upstream notes. These are recorded here as generation/coverage issues, not mathematical evidence. No generated file was changed. No fresh compilation or kernel replay is claimed. Only this requested comparison was written for this note; no other auditor's comparison was opened.

The bibliography key resolves to Hung Vinh Tran, *Hamilton–Jacobi Equations: Theory and Applications*, AMS GSM 213 (2021), in `bibliography/mfgv10_nn.bib:16365`. Source passages were checked in the local TeX, not inferred from the note. Compact-support density, L∞ duality and abstract-target-space traps do not enter these statements. Euclidean target spaces are finite dimensional; where compactness is used it is based on the quadratic L² bound, not weak compactness of a merely bounded L¹ sequence.

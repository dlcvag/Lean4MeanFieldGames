# Fidelity comparison: Lagrangian-Gradients

## Source premises reconstructed first

Source inspected: `literature/books/Tran2021/` in the main checkout (the audit worktree has no literature directory). The following reconstruction was written before opening the target Lean or challenges.

Standing assumptions: dimension n is finite; position lies in the flat unit torus, velocity in real Euclidean n-space; L is autonomous, C² jointly, and periodic in position. There exists θ>0 such that θ|w|² ≤ D²vv L(y,v)[w,w] ≤ θ⁻¹|w|² for every y,v,w. Time horizon T is positive. Integrals are Lebesgue integrals; AC paths have an almost-everywhere velocity. Infinite positive action cannot beat a finite-action competitor. `appendix-minimizers.tex:27–30,216–230`: D_v L and D_x L are the Euclidean gradients of the partial functions, holding the other variable fixed. For every y,v their pairing with w is the corresponding directional derivative. The x-gradient is intrinsic to the flat torus via periodic lifts. Neither a chosen optimizer nor a coordinate-dependent non-Euclidean duality is involved.

Verdict: PASS

The two definitions are exactly the partial Euclidean gradients in the stated argument order. Their nondifferentiability fallback is explicitly disclosed by the note and excluded in the cited C² source setting.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, dimension in both definitions | standing |
| `L : Euc d → Euc d → ℝ`, in both definitions | source |
| `x : Euc d`, position held fixed in DvL | source |
| `v : Euc d`, velocity held fixed in DxL | source |
| `y : Euc d` in the partial function defining DxL | typing |
| Velocity argument of the partial function `L x` in DvL | typing |

## Source → note → Lean

`lean/PDEBase/Spec/Control/Action.lean:38` is `gradient (fun y => L y v) x`; line 41 is `gradient (L x) v`. The Statement has exactly these partial maps. There is no swap of position and velocity and no omitted sign. Appendix D's momentum and Euler–Lagrange formulas use precisely these gradients.

## Separate definition checks

- Bodies: PASS for both DxL and DvL; each takes the gradient after fixing the other argument.
- Carriers/types: PASS. Mathlib's gradient uses the real Hilbert-space Riesz identification, so on Euclidean space its output is the usual gradient vector, not a covector in the wrong normed dual.
- Representatives: PASS. These are functions of actual Euclidean points. For periodic L, translating position by an integer vector preserves either partial gradient. There is no torus section and no dependence on a chosen representative.
- Characterization: PASS at every differentiability point, since pairing the output with w equals the differential applied to w. In the source, joint C² guarantees these partial derivatives everywhere.
- Arbitrary choice/junk: PASS with the note's express convention. At a nondifferentiability point, the raw total Mathlib gradient is zero. The Behaviour paragraph states this and does not treat it as a classical derivative. No `Classical.choose` is introduced by the wrappers.

For L(x,v)=‖v‖²/2−V(x), DxL=−∇V and DvL=v, checking both the derivative variable and sign. In dimension one L(x,v)=|v| gives DvL(x,0)=0 only as the declared fallback; it does not falsify a classical differentiability claim because none is made there. The definitions assume no unsatisfiable regularity premise and do not serve as weak substitutes for an Euler–Lagrange theorem.

## Mechanical checks and scope

The compiled export was checked current before running read-only `mfg.py coherence`. It printed no argument-free `Prop` warning for any target; the target closures were also inspected directly with `coherence.disguised_theorems`, returning no warnings. Coherence did report this note's generated book page out of sync and the ledger out of date, plus a project-wide count of 489 missing upstream notes. These are recorded here as generation/coverage issues, not mathematical evidence. No generated file was changed. No fresh compilation or kernel replay is claimed. Only this requested comparison was written for this note; no other auditor's comparison was opened.

The bibliography key resolves to Hung Vinh Tran, *Hamilton–Jacobi Equations: Theory and Applications*, AMS GSM 213 (2021), in `bibliography/mfgv10_nn.bib:16365`. Source passages were checked in the local TeX, not inferred from the note. Compact-support density, L∞ duality and abstract-target-space traps do not enter these statements. Euclidean target spaces are finite dimensional; where compactness is used it is based on the quadratic L² bound, not weak compactness of a merely bounded L¹ sequence.

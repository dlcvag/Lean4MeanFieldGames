# Fidelity comparison: Velocity-Path

## Source reconstruction — recorded before reading Lean

Source: `literature/books/Tran2021/appendix-minimizers.tex:15–43`, cited as `tranHamiltonJacobiEquationsTheory2021`. The source text was read in the main checkout because this worktree has no literature directory.

Appendix D uses torus-valued AC curves on [0,T] with T>0 and prescribed final point x₁. L is C², periodic in position, uniformly convex and quadratically bounded in velocity; g is Lipschitz. Finite action gives square-integrable velocity. A lifted Euclidean AC curve with given terminal point is represented by x−∫_s^T ω for integrable velocity ω, modulo integer spatial translation on the torus. No arbitrary real exponent or unqualified equivalence of every AC curve with Lʳ velocity is printed. The functions used to encode velocities must have sufficient integrability for the integral formula; no class of representatives should affect the path.

Verdict: PASS

The definitions accurately encode an Lʳ velocity and its integral path, with the mathematical use restricted to integrable velocities and the nonintegrable fallback explicitly disclosed. The note distinguishes lifted Euclidean paths from the source's torus curves.

## Source against note; note against Lean

Read the bodies in `lean/PDEBase/Spec/Control/Path.lean:29` and `:36`, and `lean/PDEBase/Spec/Control/Action.lean:34`. `Euc d` is exactly EuclideanSpace ℝ (Fin d); `Admissible r T t ω` is MemLp with exponent ENNReal.ofReal r and measure volume restricted to Ioc t T; `path x t ω s` is x plus the oriented interval integral from t to s. There is no challenge. The prose formula, starting-point convention, exponent conversion and restriction of a.e. dependence to the relevant interval all agree with these definitions.

Appendix D prescribes a terminal point on the torus rather than an initial point in Euclidean space. The note expressly explains the lift and finite-action L² reading, so it does not falsely identify all AC curves with L² paths. Given a lift γ, put x=γ(t) and ω=γ′; conversely an integrable ω reconstructs the lift by the fundamental theorem for absolutely continuous functions. For a prescribed terminal point, solve x=x₁−∫_t^T ω. Integer translates project to the same torus curve and the periodic Lagrangian has the same action.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` in `Euc`, `Admissible` and `path` | standing |
| `r : ℝ` in `Admissible` | ruled (plan.md, section 14, Lp setting; finite-action use r=2 explained below) |
| `T : ℝ` in `Admissible` | source |
| `t : ℝ` in `Admissible` and `path` | ruled (plan.md, section 14, interval measure setting; time translation) |
| `ω : ℝ → Euc d` in `Admissible` and `path` | source |
| `x : Euc d` in `path` | source |
| `s : ℝ` in `path` | source |
| Integration variable `σ` | typing |
| `MemLp` field/content: a.e. strong measurability on Ioc t T | standing |
| `MemLp` field/content: finite Lʳ seminorm at ENNReal.ofReal r | source |


No project-defined bundle adds any field. `Admissible` is a predicate on actual functions, not an Lp equivalence-class carrier. In the pinned Mathlib `MemLp` is defined by finite eLpNorm, which itself enforces a.e. strong measurability. For r≤0 the converted exponent is zero, leaving precisely that measurability requirement. This agrees with the note's qualified convention; it is not classical negative-exponent Lp.

## Separate definition verdicts

- Body — PASS for all three definitions. The sign and integral endpoints give γ(t)=x and γ′=ω a.e. whenever integrable, not the negative velocity.
- Carrier/type — PASS. `Euc` is the intended real Hilbert space. `Admissible` is the Lʳ membership predicate on a time-restricted measure. `path` returns an actual Euclidean curve; the note explicitly describes the lift rather than claiming it is already torus-valued.
- Independence of representatives — PASS on the claimed interval. A.e.-equal velocities on (t,T] have identical admissibility. If t≤s≤T, they have the same integral from t to s and hence the same path there. Equality on that interval does not determine the path outside it, and no such equality is claimed.
- Characterization — PASS with the note's stated scope. For r≥1 and t≤T, finite-measure Hölder gives L¹ integrability on every subinterval, and the integral path is AC with derivative ω a.e. Conversely every AC lift has integrable derivative. The Tonelli lower bound c‖v‖²−C makes finite-action AC lifts L²; the upper quadratic bound makes every L² lift have finite action. Thus the r=2 representation exactly captures finite-action competitors used in Appendix D. The higher/lower finite-exponent predicate is an explicitly parameterized Lp definition, not an assertion of AC for 0<r<1.
- Arbitrary choice/junk — PASS as documented. There is no `Classical.choose`. Nonintegrable velocities can give the zero integral and hence x, exactly as the Behaviour section says. For example ω(s)=1/s on (0,1], ω(0)=0 in one dimension has this fallback for every s>0 and is not admissible at r=2. No theorem identifying it with a genuine AC velocity is asserted. If t>T, Ioc t T is empty; the useful interval claims are restricted to t≤s≤T. No extrapolation beyond the admissible interval is licensed.

## Generality, nonvacuity and traps

The section 14 generality is measure-theoretic and has the identified application to quadratic Tonelli actions. The independent proof is the finite-measure Hölder/fundamental-theorem argument above, plus time translation of [0,T] to [t,T]. The definition makes no theorem claim about a lost p=∞ endpoint; its required application is r=2. The zero velocity is admissible and gives a constant path; a non-L² velocity on a nontrivial interval is not admissible. The note does not claim boundedness in L¹ gives weak sequential compactness, identify any dual of L∞, or confuse relative-measure compact support with compact support inside a domain. There are no unspecified constants or chosen witnesses.

## Mechanical checks

`mfg.py coherence` emitted no statement warnings, including no argument-free `Prop` warning. Its only problem was an out-of-date `docs/ledger.csv` (1445 notes); it also printed the aggregate upstream-note count. No records were rewritten and no fresh build is claimed. No other auditor's comparison was read. The comparison form is checked with `mfg.py audit-form`.

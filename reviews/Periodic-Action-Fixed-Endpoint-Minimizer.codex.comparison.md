# Fidelity comparison: Periodic-Action-Fixed-Endpoint-Minimizer

## Source premises reconstructed before reading the note or Lean

Source read first: `literature/books/Tran2021/appendix-minimizers.tex:15–36`. The spatial domain is the unit flat torus T^n. L is a real C² Lagrangian, periodic in position; there exists θ>0 with θI ≤ D²_vv L ≤ θ⁻¹I for every position and velocity. Thus L has uniform quadratic upper and lower bounds, and D_v L has linear growth. Fix any T>0 and terminal point x₁. Paths are absolutely continuous on [0,T]; action is the Lebesgue integral, allowing +∞ for paths of infinite cost, not assigning them zero. A finite upper action bound forces square-integrable velocity. These standing assumptions precede all the appendix results.

Source `appendix-minimizers.tex`, lemma `existence of minimizers with fixed endpoints`: for every additional x₀ in T^n there is an AC path with endpoints x₀,x₁ minimizing action among ALL AC torus paths with these endpoints, including different winding classes. A straight torus competitor makes the infimum finite. The minimizer depends on L,T,x₀,x₁.

Verdict: PASS

This passes as the explicitly stated fixed-Euclidean-endpoint result under the restricted-statement rule of plan.md section 7. It must not count by itself as existence across all torus winding classes in Lemma D.2.

## Binder and hypothesis inventory

Repeated names have the same meaning throughout this statement; fields are expanded below rather than treating the bundle as an opaque premise. Conclusion quantifiers are included.

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension of the unit torus; n=0 is a harmless singleton case. |
| L : Euc n → Euc n → ℝ | source | Position and velocity arguments of the Lagrangian. |
| θ : ℝ | standing | Chosen Tonelli ellipticity constant. |
| hL : IsPeriodicTonelli L θ | standing | The appendix standing assumption, consisting exactly of the following five fields. |
| hL.theta_pos | standing | 0 < θ. |
| hL.periodic | standing | For every velocity, L is invariant under integer translations in position. |
| hL.contDiff | standing | Joint C² regularity of L. |
| hL.hess_lower | standing | θ‖w‖² ≤ D²_vv L(y,v)[w,w]. |
| hL.hess_upper | standing | D²_vv L(y,v)[w,w] ≤ θ⁻¹‖w‖². |
| y in the Hessian fields | standing | Every position in Euc n. |
| v in periodicity and Hessian fields | standing | Every velocity in Euc n. |
| w in the Hessian fields | standing | Every test direction in Euc n. |
| k : Fin n → ℤ in IsPeriodic | standing | Every lattice translation, not only coordinate periods. |
| x in IsPeriodic | standing | Every position to be translated. |
| T : ℝ | source | Time horizon. |
| hT : 0 < T | source | Positive time, as fixed before Theorem D.1. |
| x₀ : Euc n | ruled (plan.md section 7, restricted statements) | Fixed initial Euclidean lift, explicitly disclosed in the Statement and Fidelity. |
| x₁ : Euc n | ruled (plan.md section 7, restricted statements) | Fixed terminal Euclidean lift; this selects a winding class. |
| ω : ℝ → Euc n | source | Existential minimizing velocity. |
| Admissible 2 T 0 ω | standing | Finite-action AC representation in L². |
| path x₀ 0 ω T = x₁ | ruled (plan.md section 7, restricted statements) | Equality of the lifted endpoints. |
| ω′ : ℝ → Euc n | source | Every competing velocity in this class. |
| Admissible 2 T 0 ω′ | standing | Every finite-action competitor has L² velocity. |
| path x₀ 0 ω′ T = x₁ | ruled (plan.md section 7, restricted statements) | Competitor stays in the same fixed lift class. |

## Source → note → Lean

Lemma D.2 is at `literature/books/Tran2021/appendix-minimizers.tex:59–66`; the preceding text fixes x₁, resolving the scope issue recorded as misprint 20. `lean/PDEBase/Control/PeriodicActionMinimizers.lean:165` and `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean:67` assert exactly the note’s L² fixed-lift minimization. There is an actual existential competitor with both endpoints, and comparison against every admissible competitor, not merely a lower bound on an infimum.

The restriction is real and disclosed: the book fixes torus endpoints, while the Statement fixes x₀,x₁ in R^n and the Fidelity paragraph describes the remaining minimization over lifts. For example L=‖v‖²/2, T=1, x₀=0, x₁=1 in dimension one has the lifted minimizer γ(s)=s with action 1/2, whereas its projected torus endpoints coincide and the constant torus competitor has action zero. This is not a counterexample to the note; it explains why approval is only for the stated restricted result.

Independent proof: a constant velocity (x₁−x₀)/T is admissible and supplies a finite upper bound; the quadratic lower bound supplies −KT. Extract an action-minimizing sequence using compactness and lower semicontinuity; uniform convergence preserves both lifted endpoints. Thus `fixedEndpointValue` is an infimum over a nonempty, lower-bounded set, and the witness attains it. This verifies the restricted result independently of the fact that its Lean proof exists. The minimizer may depend on L,θ,T,x₀,x₁; no uniform choice is asserted.

A precision issue in the note’s last Fidelity sentence: the initial-cost theorem does optimize the initial lift freely, but does not itself constrain it to lifts of a PRESCRIBED torus starting point. Thus that sentence is not a proof of the missing torus fixed-endpoint step. Such a step follows separately by coercivity: among integer translates of the prescribed start, only finitely many can beat a fixed finite competitor. The pass here relies only on the explicitly restricted Statement and its acknowledged lift difference.

## Definitions, finite values, and nonvacuity

The dependency bodies were read in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:41`, `lean/PDEBase/Spec/Control/Action.lean:34`, `lean/PDEBase/Spec/Control/Path.lean:29`, and `lean/AnalysisBase/Spec/Domains/Torus.lean:27`. **Body: PASS** on the stated Tonelli domain: `Admissible 2 T 0 ω` is `MemLp` for restricted Lebesgue measure on `(0,T]`; `path x 0 ω s = x + ∫₀ˢ ω`; `lagAction` is the integral of L along that path. The five Tonelli fields are actual differentiability, periodicity and Hessian bounds, not conclusions in disguise. **Carrier/type: PASS**: finite-dimensional real Euclidean space with its Hilbert norm, real time, and real finite action. **Representative independence: PASS**: changing a velocity on a null subset of `(0,T]` changes neither its path on `[0,T]` nor its action; translating a lift by a single integer vector preserves action. **Characterization: PASS** in the specified lift setting: an AC path with finite action has L² velocity by the quadratic lower bound, and conversely every L² velocity has integrable Lagrangian by the upper bound and continuity. Infinite-action competitors cannot lower a finite infimum. **Arbitrary choice: PASS**: none of these definitions uses a chosen witness.

In particular, `intervalIntegrable_lag_path` at `lean/PDEBase/Control/PeriodicActionCompactness.lean:357` proves the integrability used here. L² on a finite interval implies L¹; hence the path integral is genuine at every time in `[0,T]`. Hessians are genuine derivatives by C² regularity, and θ⁻¹ is not division by zero. A concrete witness is L(y,v)=‖v‖²/2, θ=1/2, and constant velocities, with the relevant endpoint and action bound chosen accordingly. These statements are substantive: velocities of growing magnitude have growing action.

For `fixedEndpointValue`, body and real carrier pass on this domain by nonemptiness and the uniform lower bound. It is invariant under simultaneous integer translation of both endpoints, but not under independent changes of lifts; this is precisely the restricted meaning, not a well-defined torus endpoint value. It involves no `Classical.choose`.

## Mechanical checks and scope

`mfg.py coherence` was run read-only. It reported no note-specific problem and no argument-free Prop warning for this note. Its global ledger-staleness report and unrelated missing-link reports do not change the declaration checked here; no generated records were changed. The bibliography key `tranHamiltonJacobiEquationsTheory2021` was checked in `bibliography/mfgv10_nn.bib:16365` against the local Tran sources. No other system’s comparison was read. This is a source/statement audit, not a new compilation or kernel replay. The conclusion and shared binders were read in both the production declaration and its challenge. The completed comparison is checked with `mfg.py audit-form`.

Known traps: weak compactness here is in L², never inferred from mere L¹ boundedness; finite-dimensional vector values supply completeness and the required Hilbert geometry. No claim about L∞ duality or compactly supported tests occurs. The endpoints 0 and T are included in uniform path statements; `(0,T]` in the integral only chooses a null-set convention.

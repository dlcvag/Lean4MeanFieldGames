# Fidelity comparison: Periodic-Action-Minimizer-Initial-Cost

## Source premises reconstructed before reading the note or Lean

Source read first: `literature/books/Tran2021/appendix-minimizers.tex:15–36`. The spatial domain is the unit flat torus T^n. L is a real C² Lagrangian, periodic in position; there exists θ>0 with θI ≤ D²_vv L ≤ θ⁻¹I for every position and velocity. Thus L has uniform quadratic upper and lower bounds, and D_v L has linear growth. Fix any T>0 and terminal point x₁. Paths are absolutely continuous on [0,T]; action is the Lebesgue integral, allowing +∞ for paths of infinite cost, not assigning them zero. A finite upper action bound forces square-integrable velocity. These standing assumptions precede all the appendix results.

Source `appendix-minimizers.tex:38–54`: for every Lipschitz g:T^n→R, every T>0 and terminal x₁, there exists an AC path ending at x₁ attaining the infimum of action plus g(γ(0)) over all such paths. Its starting point is free; no bound or prescribed winding class is imposed. The witness may depend on L,g,T,x₁.

Verdict: PASS

The free starting point retains every torus path and winding class. The source’s Lipschitz periodic initial cost, terminal condition and attainment claim are all present.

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
| x₁ : Euc n | source | Chosen terminal lift, with no restriction on the initial lift. |
| g : Euc n → ℝ | source | Initial cost. |
| Kg : NNReal | typing | Witness for the Lipschitz constant of g. |
| hg : LipschitzWith Kg g | source | The source takes g Lipschitz on the torus. |
| _hgper : IsPeriodic g | standing | g descends to the unit torus. |
| x₀ : Euc n | source | Existential free starting point. |
| ω : ℝ → Euc n | source | Existential minimizing velocity. |
| Admissible 2 T 0 ω | standing | Finite-action AC representation. |
| path x₀ 0 ω T = x₁ | source | Prescribed terminal point. |
| x : Euc n | source | Every possible starting point, including every lift. |
| ω′ : ℝ → Euc n | source | Every competing velocity. |
| Admissible 2 T 0 ω′ | standing | Finite-action competitors suffice by coercivity. |
| path x 0 ω′ T = x₁ | source | All competitors end at the same terminal lift. |

## Source → note → Lean

Theorem D.1 is at `literature/books/Tran2021/appendix-minimizers.tex:50–53`, with the functional at 38–43 and proof at 150–157. The theorem at `lean/PDEBase/Control/PeriodicActionMinimizers.lean:238` and its challenge at `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean:86` match the note. In particular `_hgper` is present even though unused by the proof. This is not a restricted fixed-homotopy minimization: EVERY x in Euclidean space and every terminally anchored admissible path is tested. Each torus path can be lifted to end at the chosen x₁, and periodic g gives the same initial cost to its lifts.

Independent existence argument: a constant path has finite cost; periodic g is bounded below, and action is bounded below by −KT. A minimizing sequence has uniformly bounded action; terminal anchoring and the compactness theorem give a uniform limit and lower-semicontinuous action. Continuity of g makes the initial costs converge, proving attainment. Equivalently the lifted fixed-endpoint value has coercive quadratic growth in x₀, so V+g attains a minimum on a sufficiently large ball. This explains why the noncompact lift space causes no loss.

The conclusion quantifies ∃x₀,ω before all competitors x,ω′, with the correct plus sign and evaluation g(x₀). Witnesses may depend on L,T,x₁,g and the chosen Lipschitz bound, and are independent of the competitor. The source requires no canonical choice. Choosing g=0 and quadratic L yields the constant path at x₁ and establishes nonvacuity.

## Definitions, finite values, and nonvacuity

The dependency bodies were read in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:41`, `lean/PDEBase/Spec/Control/Action.lean:34`, `lean/PDEBase/Spec/Control/Path.lean:29`, and `lean/AnalysisBase/Spec/Domains/Torus.lean:27`. **Body: PASS** on the stated Tonelli domain: `Admissible 2 T 0 ω` is `MemLp` for restricted Lebesgue measure on `(0,T]`; `path x 0 ω s = x + ∫₀ˢ ω`; `lagAction` is the integral of L along that path. The five Tonelli fields are actual differentiability, periodicity and Hessian bounds, not conclusions in disguise. **Carrier/type: PASS**: finite-dimensional real Euclidean space with its Hilbert norm, real time, and real finite action. **Representative independence: PASS**: changing a velocity on a null subset of `(0,T]` changes neither its path on `[0,T]` nor its action; translating a lift by a single integer vector preserves action. **Characterization: PASS** in the specified lift setting: an AC path with finite action has L² velocity by the quadratic lower bound, and conversely every L² velocity has integrable Lagrangian by the upper bound and continuity. Infinite-action competitors cannot lower a finite infimum. **Arbitrary choice: PASS**: none of these definitions uses a chosen witness.

In particular, `intervalIntegrable_lag_path` at `lean/PDEBase/Control/PeriodicActionCompactness.lean:357` proves the integrability used here. L² on a finite interval implies L¹; hence the path integral is genuine at every time in `[0,T]`. Hessians are genuine derivatives by C² regularity, and θ⁻¹ is not division by zero. A concrete witness is L(y,v)=‖v‖²/2, θ=1/2, and constant velocities, with the relevant endpoint and action bound chosen accordingly. These statements are substantive: velocities of growing magnitude have growing action.

## Mechanical checks and scope

`mfg.py coherence` was run read-only. It reported no note-specific problem and no argument-free Prop warning for this note. Its global ledger-staleness report and unrelated missing-link reports do not change the declaration checked here; no generated records were changed. The bibliography key `tranHamiltonJacobiEquationsTheory2021` was checked in `bibliography/mfgv10_nn.bib:16365` against the local Tran sources. No other system’s comparison was read. This is a source/statement audit, not a new compilation or kernel replay. The conclusion and shared binders were read in both the production declaration and its challenge. The completed comparison is checked with `mfg.py audit-form`.

Known traps: weak compactness here is in L², never inferred from mere L¹ boundedness; finite-dimensional vector values supply completeness and the required Hilbert geometry. No claim about L∞ duality or compactly supported tests occurs. The endpoints 0 and T are included in uniform path statements; `(0,T]` in the integral only chooses a null-set convention.

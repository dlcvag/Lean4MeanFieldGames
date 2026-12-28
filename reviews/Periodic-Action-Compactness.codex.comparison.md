# Fidelity comparison: Periodic-Action-Compactness

## Source premises reconstructed before reading the note or Lean

Source read first: `literature/books/Tran2021/appendix-minimizers.tex:15–36`. The spatial domain is the unit flat torus T^n. L is a real C² Lagrangian, periodic in position; there exists θ>0 with θI ≤ D²_vv L ≤ θ⁻¹I for every position and velocity. Thus L has uniform quadratic upper and lower bounds, and D_v L has linear growth. Fix any T>0 and terminal point x₁. Paths are absolutely continuous on [0,T]; action is the Lebesgue integral, allowing +∞ for paths of infinite cost, not assigning them zero. A finite upper action bound forces square-integrable velocity. These standing assumptions precede all the appendix results.

Source `appendix-minimizers.tex`, lemma `compactness for minimizers`: for every sequence γ_k of AC torus paths terminating at x₁ and every common finite action bound C>0, there exist a strictly increasing subsequence and an AC limit, uniformly convergent on [0,T], whose action is at most the liminf of the ORIGINAL sequence of actions. The limit has the same endpoint. The subsequence and limit may depend on L,T,x₁ and the entire sequence. Choose a subsequence realizing the scalar liminf first.

Verdict: PASS

The note and challenge state the full compactness conclusion, including the lower limit of the original sequence. The use of terminally normalized Euclidean lifts and L² velocities does not remove any finite-action torus path.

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
| C : ℝ | source | Finite common action upper bound; C need not be positive because it can be replaced by max(C,1). |
| x : ℕ → Euc n | source | Starting points of the lifted sequence. |
| ω : ℕ → ℝ → Euc n | source | Velocities of the sequence. |
| x₁ : Euc n | source | Fixed common terminal lift. |
| hω : ∀ k, Admissible 2 T 0 (ω k) | standing | L² version of finite-action AC paths, justified by coercivity. |
| k : ℕ in hω, hend and hC | source | Every member of the given sequence. |
| hend | source | Each lifted path terminates at x₁. |
| hC | source | Every action is at most C. |
| φ : ℕ → ℕ | source | Existential subsequence selector. |
| x₀ : Euc n | source | Existential initial point of the limit lift. |
| ω₀ : ℝ → Euc n | standing | Existential L² velocity representation of the limit. |
| StrictMono φ | source | Strictly increasing subsequence, not a constant extraction. |
| Admissible 2 T 0 ω₀ | standing | Finite-action AC limit has L² velocity. |
| path x₀ 0 ω₀ T = x₁ | source | Endpoint inherited by uniform convergence. |
| j : ℕ in TendstoUniformlyOn | source | Subsequence index tending to infinity. |
| s ∈ Icc 0 T in uniform convergence | source | Uniformity on the entire closed interval. |
| k : ℕ in liminf | source | The ORIGINAL sequence, not the extracted one. |

## Source → note → Lean

The source is Lemma D.3, `literature/books/Tran2021/appendix-minimizers.tex:79–93`, with proof at 181–203. The note accurately discloses the lifted setting and the repair to the proof’s subsequence selection, already recorded as misprint 25 in `paper_registry/misprints/Tran2021.md`. There is no added bound on initial points: the terminal condition and L² bound imply it. Each torus path ending at x₁ has a unique lift ending at a chosen representative, so winding is retained. Projection of uniform lift convergence gives torus convergence.

`lean/PDEBase/Control/PeriodicActionCompactness.lean:1074` and `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean:53` have the same premise and conclusion expressions. `StrictMono φ`, `TendstoUniformlyOn ... (Icc 0 T)`, the endpoint equality and the uncomposed `liminf (fun k => lagAction ...)` match the Statement. This is not merely equicontinuity or compactness without action control.

Independent proof check: coercivity bounds velocities in L²; the endpoint anchors the uniformly Hölder paths, hence Arzelà–Ascoli supplies a uniform subsequence. Weak L² compactness and integration against interval indicators identify its limit as the primitive of an L² velocity. Convexity in velocity and the linear growth of D_v L give the action lower bound. First select actions converging to their finite liminf and then apply compactness. Both upper and lower scalar bounds, C and −KT, exclude a junk real liminf. The production proof explicitly performs this preliminary extraction.

The existential selector, initial point and velocity may depend on all input data and the sequence, exactly as in the source. No false universal choice independent of the sequence is claimed.

## Definitions, finite values, and nonvacuity

The dependency bodies were read in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:41`, `lean/PDEBase/Spec/Control/Action.lean:34`, `lean/PDEBase/Spec/Control/Path.lean:29`, and `lean/AnalysisBase/Spec/Domains/Torus.lean:27`. **Body: PASS** on the stated Tonelli domain: `Admissible 2 T 0 ω` is `MemLp` for restricted Lebesgue measure on `(0,T]`; `path x 0 ω s = x + ∫₀ˢ ω`; `lagAction` is the integral of L along that path. The five Tonelli fields are actual differentiability, periodicity and Hessian bounds, not conclusions in disguise. **Carrier/type: PASS**: finite-dimensional real Euclidean space with its Hilbert norm, real time, and real finite action. **Representative independence: PASS**: changing a velocity on a null subset of `(0,T]` changes neither its path on `[0,T]` nor its action; translating a lift by a single integer vector preserves action. **Characterization: PASS** in the specified lift setting: an AC path with finite action has L² velocity by the quadratic lower bound, and conversely every L² velocity has integrable Lagrangian by the upper bound and continuity. Infinite-action competitors cannot lower a finite infimum. **Arbitrary choice: PASS**: none of these definitions uses a chosen witness.

In particular, `intervalIntegrable_lag_path` at `lean/PDEBase/Control/PeriodicActionCompactness.lean:357` proves the integrability used here. L² on a finite interval implies L¹; hence the path integral is genuine at every time in `[0,T]`. Hessians are genuine derivatives by C² regularity, and θ⁻¹ is not division by zero. A concrete witness is L(y,v)=‖v‖²/2, θ=1/2, and constant velocities, with the relevant endpoint and action bound chosen accordingly. These statements are substantive: velocities of growing magnitude have growing action.

## Mechanical checks and scope

`mfg.py coherence` was run read-only. It reported no note-specific problem and no argument-free Prop warning for this note. Its global ledger-staleness report and unrelated missing-link reports do not change the declaration checked here; no generated records were changed. The bibliography key `tranHamiltonJacobiEquationsTheory2021` was checked in `bibliography/mfgv10_nn.bib:16365` against the local Tran sources. No other system’s comparison was read. This is a source/statement audit, not a new compilation or kernel replay. The conclusion and shared binders were read in both the production declaration and its challenge. The completed comparison is checked with `mfg.py audit-form`.

Known traps: weak compactness here is in L², never inferred from mere L¹ boundedness; finite-dimensional vector values supply completeness and the required Hilbert geometry. No claim about L∞ duality or compactly supported tests occurs. The endpoints 0 and T are included in uniform path statements; `(0,T]` in the integral only chooses a null-set convention.

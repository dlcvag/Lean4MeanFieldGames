# Fidelity comparison: Periodic-Action-Equi-Absolute-Continuity

## Source premises reconstructed before reading the note or Lean

Source read first: `literature/books/Tran2021/appendix-minimizers.tex:15–36`. The spatial domain is the unit flat torus T^n. L is a real C² Lagrangian, periodic in position; there exists θ>0 with θI ≤ D²_vv L ≤ θ⁻¹I for every position and velocity. Thus L has uniform quadratic upper and lower bounds, and D_v L has linear growth. Fix any T>0 and terminal point x₁. Paths are absolutely continuous on [0,T]; action is the Lebesgue integral, allowing +∞ for paths of infinite cost, not assigning them zero. A finite upper action bound forces square-integrable velocity. These standing assumptions precede all the appendix results.

Source `appendix-minimizers.tex`, lemma `gam k compact`: for every sequence satisfying the preceding compactness lemma, it is equi-absolutely continuous. For each ε>0 there is δ>0 common to every path and every finite disjoint family of subintervals of total length <δ, such that the sum of endpoint displacements is <ε. The proof gives ∫_B |γ′_k| ≤ C |B|^(1/2) for every Borel B, from a uniform L² bound. δ depends on ε,L,T and the action bound, not k or the intervals.

Verdict: PASS

The target includes genuine equi-absolute continuity, not merely a common Hölder modulus. All the additional bounds are those in the source proof and use one common constant.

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
| C : ℝ | source | Common finite action bound; its sign is immaterial. |
| x : ℕ → Euc n | source | Arbitrary starting points. |
| ω : ℕ → ℝ → Euc n | source | Sequence of velocities. |
| hω | standing | Each velocity is in L² on (0,T], equivalent to finite action under the standing bounds. |
| k in hω and hC | source | Every natural index. |
| hC | source | Each action is at most C. |
| M : ℝ | source | Existential common constant from the source proof. |
| 0 ≤ M | source | Nonnegative estimate constant. |
| k in all three bounds | source | Uniformity over the sequence. |
| B : Set ℝ | source | Every measurable test set. |
| MeasurableSet B | source | The source proof tests Borel/measurable sets. |
| B ⊆ Ioc 0 T | source | Test sets lie in the time interval; null endpoints are immaterial. |
| a : ℝ | source | Every first interval endpoint. |
| a ∈ Icc 0 T | source | First endpoint lies in the closed interval. |
| b : ℝ | source | Every second interval endpoint. |
| b ∈ Icc 0 T | source | Second endpoint lies in the closed interval. |
| ε : ℝ in EquiAbsolutelyContinuousOnInterval | source | Every tolerance. |
| 0 < ε | source | Positive tolerance. |
| δ : ℝ | source | Existential common length threshold. |
| 0 < δ | source | Positive threshold. |
| k in EquiAbsolutelyContinuousOnInterval | source | Threshold must work for every curve. |
| E : ℕ × (ℕ → ℝ × ℝ) | typing | Finite list of pairs of interval endpoints. |
| E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 T | source | All endpoints lie in [0,T] and intervals are pairwise disjoint. |
| sum of interval lengths < δ | source | Total length condition. |
| i in Finset.range E.1 | typing | Finite-sum index for the interval family. |

## Source → note → Lean

The source is Lemma D.5 at `literature/books/Tran2021/appendix-minimizers.tex:161–178`. `lean/PDEBase/Control/PeriodicActionCompactness.lean:509` and the challenge at `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean:35` agree. The note correctly makes the common L², measurable-set and Hölder bounds explicit. Unlike D.3, no terminal point is assumed: the source proof of D.5 uses only velocities and action, and neither the estimates nor equi-absolute continuity changes under translations of individual curves. Dropping that unused premise is mathematically justified.

Independent argument: choose K from L≥θ‖v‖²/4−K and M=√max(4(C+KT)/θ,0). Then ∫‖ω_k‖²≤M². Cauchy–Schwarz yields ∫_B‖ω_k‖≤M√|B|, giving the two-point bound. For a disjoint interval family, bound the sum of displacements by the integral over the UNION, then by M times the square root of its total length. Summing individual Hölder estimates alone would not suffice, and the target avoids that trap. Any δ<(ε/(M+1))² works uniformly. Lebesgue measurable B is a valid completion of the source’s Borel formulation: replace it by a Borel set modulo null sets.

`EquiAbsolutelyContinuousOnInterval` at `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:58` puts ∃δ BEFORE ∀k and ∀E. Its body, carrier, representative independence, characterization and absence of arbitrary choices all pass: it is the finite-disjoint-interval definition, and depends only on the continuous primitives on [0,T]. The definition of `disjWithin` was also checked in Mathlib; it really requires pairwise disjoint intervals inside the interval.

The theorem’s quantifier order allows M to depend on the input sequence, but the displayed proof gives the stronger source dependence only on L,θ,T,C. Neither M nor δ varies with k or B. The source itself states no sharper numerical constant. Since B is contained in a finite interval, `(volume B).toReal` is its actual finite measure, not the infinity fallback.

## Definitions, finite values, and nonvacuity

The dependency bodies were read in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:41`, `lean/PDEBase/Spec/Control/Action.lean:34`, `lean/PDEBase/Spec/Control/Path.lean:29`, and `lean/AnalysisBase/Spec/Domains/Torus.lean:27`. **Body: PASS** on the stated Tonelli domain: `Admissible 2 T 0 ω` is `MemLp` for restricted Lebesgue measure on `(0,T]`; `path x 0 ω s = x + ∫₀ˢ ω`; `lagAction` is the integral of L along that path. The five Tonelli fields are actual differentiability, periodicity and Hessian bounds, not conclusions in disguise. **Carrier/type: PASS**: finite-dimensional real Euclidean space with its Hilbert norm, real time, and real finite action. **Representative independence: PASS**: changing a velocity on a null subset of `(0,T]` changes neither its path on `[0,T]` nor its action; translating a lift by a single integer vector preserves action. **Characterization: PASS** in the specified lift setting: an AC path with finite action has L² velocity by the quadratic lower bound, and conversely every L² velocity has integrable Lagrangian by the upper bound and continuity. Infinite-action competitors cannot lower a finite infimum. **Arbitrary choice: PASS**: none of these definitions uses a chosen witness.

In particular, `intervalIntegrable_lag_path` at `lean/PDEBase/Control/PeriodicActionCompactness.lean:357` proves the integrability used here. L² on a finite interval implies L¹; hence the path integral is genuine at every time in `[0,T]`. Hessians are genuine derivatives by C² regularity, and θ⁻¹ is not division by zero. A concrete witness is L(y,v)=‖v‖²/2, θ=1/2, and constant velocities, with the relevant endpoint and action bound chosen accordingly. These statements are substantive: velocities of growing magnitude have growing action.

## Mechanical checks and scope

`mfg.py coherence` was run read-only. It reported no note-specific problem and no argument-free Prop warning for this note. Its global ledger-staleness report and unrelated missing-link reports do not change the declaration checked here; no generated records were changed. The bibliography key `tranHamiltonJacobiEquationsTheory2021` was checked in `bibliography/mfgv10_nn.bib:16365` against the local Tran sources. No other system’s comparison was read. This is a source/statement audit, not a new compilation or kernel replay. The conclusion and shared binders were read in both the production declaration and its challenge. The completed comparison is checked with `mfg.py audit-form`.

Known traps: weak compactness here is in L², never inferred from mere L¹ boundedness; finite-dimensional vector values supply completeness and the required Hilbert geometry. No claim about L∞ duality or compactly supported tests occurs. The endpoints 0 and T are included in uniform path statements; `(0,T]` in the integral only chooses a null-set convention.

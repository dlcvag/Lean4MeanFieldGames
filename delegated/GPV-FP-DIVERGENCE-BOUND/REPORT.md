# Task Report: `GPV-FP-DIVERGENCE-BOUND`

## Summary

Formalized Chapter 4, §4.4.1, Theorem 4.11 (case `d > 2`, printed pp. 39–40) of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016) in `lean/PDEBase/FokkerPlanck/DivergenceBound.lean` (namespace `PDEBase.FokkerPlanck`).

## Results Stated and Proved

- `fokker_planck_divergence_power_identity` (GPV (4.15), p. 40): `C¹` regularity of `t ↦ ∫ m(x, t)^(β + 1) dx` and the identity `d/dt ∫ m^(β + 1) + (4 β / (β + 1)) ∫ ‖∇(m^((β + 1)/2))‖² = -β ∫ (div b) m^(β + 1)`.
- `fokker_planck_divergence_holder_step` (GPV (4.14), pp. 39–40): Hölder interpolation with conjugate exponents `d / 2` and `d / (d - 2)` giving `∫ m^(2 β_{n+1} + 1) ≤ (∫ m^(β_n + 1))^(2 / d) * (∫ (m^((β_{n+1} + 1)/2))^(2*))^(2 / 2*)`.
- `fokker_planck_divergence_bound_step` (single induction step of Theorem 4.11, pp. 39–40): produces `M_next > 0` quantified before `m` and `b`, bounding `∫ m(x, t)^(β_{n+1} + 1) dx ≤ M_next` for all `t ∈ [0, T]` from the previous step's bound `M_n`, `∫ m(x, 0)^(β_{n+1} + 1) ≤ M₀`, `∫_0^T ∫ |div b|² m ≤ C_div`, and the torus Sobolev inequality with constant `C_S`.
- `fokker_planck_divergence_bound` (GPV Theorem 4.11, part 1, `d > 2`, pp. 39–40): produces `C_r > 0` quantified before `m` and `b` (depending only on `d, T, r, C_div, M₀, C_S`) such that `∫ m(x, t)^r dx ≤ C_r` for every `t ∈ [0, T]` and `1 ≤ r < d / (d - 2)`.

## Reuse, Hypotheses, and Scope

- **Reused**: `PDEBase.FokkerPlanck.fokker_planck_mass_conservation` (`ClassicalBasics.lean`), `PDEBase.FokkerPlanck.fokker_planck_entropy_dissipation` (`EntropyDissipation.lean`), `AnalysisBase.Domains` (`IsPeriodic`, `partialDeriv`, `euclideanCell`, `integrableOn_euclideanCell`, `integral_lift`), and Mathlib's `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`.
- **Torus Sobolev inequality (GPV Proposition 4.10)**: Not yet in `AnalysisBase.Sobolev`, so per `TASK.md` it is taken as an explicit hypothesis `hsob` with constant `C_S > 0`.
- **Initial data and horizon constants**: Because the book fixes initial data `m₀` and horizon `T` in (4.2)–(4.3), quantifying `C_r` before `m` and `b` requires explicit upper bounds `M₀` on `m(·, 0)` and `T` on the time horizon, in addition to `C_div`, `r`, `d`, and `C_S`.
- **Case `d ≤ 2`**: Left out per `TASK.md` ("Treat `d > 2` first; the case `d ≤ 2` may be left, and say so").
- **New definitions**: None public (`expSeq` is `private`).

## Verification

- `lake build PDEBase.FokkerPlanck.DivergenceBound check_axioms`: succeeded cleanly.
- `lake exe check_axioms PDEBase.FokkerPlanck.DivergenceBound`: `check_axioms: OK (194 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11239 declarations in 470 modules)`, `check_axioms: OK (10400 declarations)`, `coherence: 462 notes, 0 problems`).

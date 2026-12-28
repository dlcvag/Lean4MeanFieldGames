# Fidelity audit: `GR-Positive-Data`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Positive-Data.md`
- **Lean:** `GomesRicciardiChallenge.HypothesisPositive`, `GomesRicciardiChallenge.HypothesisPositive.mk`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Assumption `hp3`, item `item8`, lines 742–748).
- **Fingerprint:** `109ee6a19dc284b493e4319f2c24fcd23f229463bfafdf7b37e5d7e8db01c0e7`

## Premises first

From `final_version.tex`, Assumption `hp3`, item `item8` (lines 742–748):
- There exists a constant $C > 0$ such that $\frac{1}{C} \le m_0(x) \le C$ for all $x \in \Omega$, and $\frac{1}{C} \le j(t, x) \le C$ for all $(t, x) \in (0,T) \times \partial\Omega$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}` | standing | Ambient spatial dimension |
| `(a b : Point N)` | source | Box endpoints defining $\Omega$ |
| `(T : ℝ)` | source | Terminal time $T$ |
| `(m0 : Point N → ℝ)` | source | Initial density $m_0$ (`hp3`, l. 746) |
| `(j : SpaceTime N → ℝ)` | source | Boundary inflow $j$ (`hp3`, l. 746) |
| `(Cd : ℝ)` | source | Positive bound constant (`hp3`, l. 746, named `Cd` to decouple from `C` of `hp`) |
| `HypothesisPositive.C_pos` | source | $C_d > 0$ (`hp3`, l. 746) |
| `HypothesisPositive.m0_bounds` | source | $C_d^{-1} \le m_0(x) \le C_d$ on `boxOpen a b` (`hp3`, l. 746) |
| `HypothesisPositive.j_bounds` | source | $C_d^{-1} \le j(z) \le C_d$ on `lateralSet a b T` (`hp3`, l. 746; equivalent to $(0,T)\times\partial\Omega$ since $j$ is continuous on `[0,T] × ∂Ω` by `hp` item 1) |

## Definition checks

- **Body:** Structure with `C_pos : 0 < Cd`, `m0_bounds`, `j_bounds`.
- **Carrier / type:** `Prop`-valued structure.
- **Representative independence:** Pointwise bounds on `m0` and `j`.
- **Characterization:** Exact match to Assumption `hp3` (under the standing continuity of $j$ on $[0,T]\times\partial\Omega$, the bounds on $(0,T)\times\partial\Omega$ and $[0,T]\times\partial\Omega$ are equivalent; and using a separate constant `Cd` is equivalent to reusing `C` by taking $\max(C, C_d)$).
- **Arbitrary choice / junk values:** None; `0 < Cd` prevents division by zero in `Cd⁻¹`.

## Source vs note and note vs Lean

- Source vs note: Accurate; Fidelity explains both the closed time interval `[0,T]` for `j` and the separate constant `Cd`.
- Note vs Lean: Exact match.
- Non-vacuity: Satisfied by $m_0 \equiv 1$, $j \equiv 1$, $C_d = 1$.

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Positive-Data`.

Verdict: PASS

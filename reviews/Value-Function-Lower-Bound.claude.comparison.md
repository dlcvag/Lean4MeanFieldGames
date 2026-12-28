# Audit of Value-Function-Lower-Bound (claude, claude-audit-1)

Fingerprint: e8556a3c25015a596913ddf4deedf797843615d50dd23f4dc0eb571f71abb45c

Audited at commit 7366e6e2 of `land/mfg-energy-contracts`. The note, the challenge and the source were read before the fingerprint could be computed, because the worktree's build was waiting for the machine's build slot; the fingerprint above is of that same commit.

## Premises first (from the source, before opening the Lean or the challenge)

Source: Gomes, Pimentel, Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), Chapter 6, printed pp. 61–62, Proposition 6.2.

Standing assumptions of the chapter (p. 61):
- The time-dependent system (6.2): `-u_t - ε Δu + |Du|²/2 + V(x) = F(m)`, `m_t - ε Δm - div(m Du) = 0`, with `T > 0`, unknowns `u, m : T^d × [0,T] → R`, `m ≥ 0`, and the conditions (6.3): `u(x,T) = u_T(x)`, `m(x,0) = m_0(x)`, with `m_0 > 0` and `∫ m_0 = 1`.
- `V : T^d → R` is C^∞. `F : R^+ → R` in the local case, C^∞ on `m > 0`. All functions are C^∞, in particular `u_T`, `m_0`; `m` and `m_0` are strictly positive.
- A classical solution of (6.2)–(6.3): `u`, `m` C^∞, `m > 0`, solving (6.2) and (6.3).
- The estimates of Sections 6.1–6.4 hold for every `ε ≥ 0`.

Proposition 6.2: let `u` be a classical solution of (6.2) and `F ≥ 0`. Then `u` is bounded from below. The proof gives the bound: for all `(x,t)`, `u(x,t) ≥ -‖u_T‖_{L^∞(T^d)} - (T-t) ‖V‖_{L^∞}`. Quantifiers: all data fixed; the bound is for every `x` and every `t ∈ [0,T]`; no constant is hidden.

Own proof sketch. With `v(x,t) = -‖u_T‖_∞ - (T-t)‖V‖_∞`, `w = u - v + δ(T-t)` is nonnegative at `t = T`. If `w` were negative somewhere, a minimum over the compact `T^d × [0,T]` would be at `t_0 < T`, where `Du = 0`, `Δu ≥ 0`, `w_t ≥ 0`, so `-u_t ≤ -‖V‖_∞ - δ`; the equation gives `F(m) = -u_t - εΔu + V ≤ -δ < 0`, against `F ≥ 0` at `m > 0`. Only the Hamilton–Jacobi equation, `u(T) = u_T`, `m > 0`, `F ≥ 0` on `(0,∞)`, `ε ≥ 0` and periodicity of `u` are used.

## Note against source

The Statement gives the explicit bound of the source's proof, which is stronger than the printed "bounded from below" and is what the proof shows. It keeps the Hamilton–Jacobi equation with the source's signs, `u(T,·) = u_T`, `m > 0`, `F ≥ 0` on `(0,∞)`, `ε ≥ 0`. It drops the Fokker–Planck equation, the smoothness and periodicity of `m`, `m(0) = m_0`, and `T > 0`; each omission only widens the class of `(u, m)`, and the Fidelity section says so. The suprema of `|u_T|` and `|V|` over `R^d` are the source's `L^∞` norms, since both are continuous and periodic. Page and number are right.

One thing the Fidelity section does not list: in the source `u` lives on `T^d × [0,T]`, and here `u` is jointly C^∞ on all of `R × R^d` with the equation and periodicity asked only for `t ∈ [0,T]`. The Statement says this in words, so nothing is hidden. It loses nothing: a function C^∞ up to the boundary of `[0,T]` in time extends to a jointly C^∞ function on `R × R^d` (Seeley's extension in `t`), and the conclusion only concerns `t ∈ [0,T]`. A line in "Differences from the source" would be welcome; this is not a reason to fail.

## Note against Lean

`MFG.TimeDependentExistence.valueFunction_lower_bound` matches the Statement term by term: the equation `-deriv (fun s => u s x) t - ε * Σ_i ∂_i ∂_i (u t) x + (Σ_i (∂_i (u t) x)^2)/2 + V x = F (m t x)` on `t ∈ Icc 0 T`, and the conclusion `-sSup (range |uT|) - (T - t) * sSup (range |V|) ≤ u t x` for `t ∈ Icc 0 T` and all `x`.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | source | Dimension of the torus; `d = 0` is allowed and harmless. |
| u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ | source | The value function, as a periodic lift, time first. |
| m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ | source | The density; only its positivity is used. |
| V : SmoothPeriodic d | source | The C^∞ potential on the torus. |
| uT : SmoothPeriodic d | source | The C^∞ terminal datum. |
| SmoothPeriodic.toFun | typing | The lift of a torus function to `R^d`. |
| SmoothPeriodic.smooth | standing | "All functions are C^∞" (p. 61). |
| SmoothPeriodic.periodic | typing | The lift is `Z^d`-periodic, which is what a function on `T^d` is. |
| F : ℝ → ℝ | typing | The source's `F : R^+ → R`, made total; only values on `(0,∞)` enter. |
| ε : ℝ, hε : 0 ≤ ε | standing | "Any value of `ε ≥ 0`" (p. 61). Used: the sign of `-εΔu` at a minimum. |
| T : ℝ | source | The horizon. `T > 0` of the source is dropped; for `T < 0` there is no `t`. |
| hu_smooth : ContDiff ℝ ∞ (uncurry u) | standing | Classical solutions are C^∞; on `R × R^d`, see the remark on extension above. |
| hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t) | typing | `u(·,t)` is a function on the torus. |
| hm_pos : ∀ t ∈ Icc 0 T, ∀ x, 0 < m t x | standing | `m > 0` for a classical solution. |
| hF_nonneg : ∀ s > 0, 0 ≤ F s | source | `F ≥ 0`, on the domain `R^+` of `F`. |
| hu_term : ∀ x, u T x = uT x | source | The terminal condition of (6.3). |
| hHJ | source | The first equation of (6.2), same signs and factor 1/2. |
| t, ht : t ∈ Icc 0 T | source | The time at which the bound is stated. |
| x | source | The point at which the bound is stated. |

No `excess` row.

## Checks

- Vacuity: `u = 0, m = 1, V = 0, u_T = 0, F = 0` satisfies everything for `T ≥ 0`. For `T < 0` both the hypotheses on `[0,T]` and the conclusion's `t` range are empty, which is harmless.
- Junk values: `deriv` and `fderiv` (inside `partialDeriv`) are applied to a jointly C^∞ function, so they are true derivatives; at `t = 0` and `t = T` the two-sided `deriv` is that of the function on `R`. Both `sSup` are of nonempty sets bounded above (continuous periodic functions, `R^d` nonempty even for `d = 0`), so neither is the junk value 0 of an unbounded set.
- Definitions: `partialDeriv i f x = fderiv ℝ f x (single i 1)`, `IsPeriodic` (invariance under integer translations) and `SmoothPeriodic` are the library's `Spec` definitions, used as intended.
- Theorem constants: none; the bound is explicit in `u_T`, `V`, `T`, `t`, as in the source.
- Weak target: the conclusion is the full bound of the source's proof, not a weakening.
- Known traps: sign of the time derivative and of `(T - t)`; `|Du|²/2`; closed interval `Icc 0 T`. All as in the source.
- Readability: reads as the classical statement.
- Mechanical warnings from `mfg.py coherence` for this statement: none. Run in the worktree after its export was rebuilt, `coherence` prints no warning about this note or its declaration; its one problem is that the branch's ledger is out of date, which recording this audit refreshes.

## Misprints

None that affect this statement. The source writes `‖V‖_{L^∞(T^d × [0,T])}` for a `V` that depends on `x` only, which is the same number as `‖V‖_{L^∞(T^d)}`.

Verdict: PASS

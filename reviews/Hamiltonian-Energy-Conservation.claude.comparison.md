# Audit of Hamiltonian-Energy-Conservation (claude, claude-audit-1)

Fingerprint: 02cffcad39b22e9642f5f1f1a6970a6af69931ba0bf91310cd7e184fad81ca30

Audited at commit 7366e6e2 of `land/mfg-energy-contracts`. The note, the challenge and the source were read before the fingerprint could be computed, because the worktree's build was waiting for the machine's build slot; the fingerprint above is of that same commit.

## Premises first (from the source, before opening the Lean or the challenge)

Source: Gomes, Pimentel, Voskanyan (2016), Section 6.7, printed p. 67, Proposition 6.14.

The section: "Let `Φ : R → R` be an increasing function. We consider the time-dependent mean-field game (6.15): `-u_t + H(x, Du) = ε Δu + Φ'(m)`, `m_t - div(D_p H(x, Du) m) = ε Δm`." Proposition 6.14: let `(u, m)` solve (6.15). Then `d/dt ∫_{T^d} H m - Φ(m) + ε Du Dm = 0`.

Standing: the chapter works on `T^d × [0,T]` with C^∞ functions and `ε ≥ 0`. `H = H(x, p)` is not restricted beyond what the computation needs: smooth, periodic in `x`. Initial and terminal conditions play no part. Quantifiers: everything fixed, and the identity holds at each time.

Own check of the computation. `d/dt ∫ = ∫ (H - Φ'(m)) m_t + D_pH·D(u_t) m + ε(Du_t·Dm + Du·Dm_t)`. Integrating by parts in `x`: `∫ (H - Φ'(m) - εΔu) m_t - (div(D_pH m) + εΔm) u_t = ∫ u_t m_t - m_t u_t = 0`. Only the two equations and periodicity are used: no sign of `ε`, no monotonicity of `Φ`, no positivity of `m`.

At the end times. The integration by parts at time `t` needs `u(t,·)`, `m(t,·)`, `u_t(t,·)`, `m_t(t,·)` periodic. The first two are assumed for `t ∈ [0,T]`; the last two follow from the equations at time `t`, since `H` is periodic in `x`. Differentiating under the integral needs only joint smoothness near `t`. So the two-sided derivative at `t` is 0 for every `t ∈ [0,T]`, end points included, and also when `T = 0`.

## Note against source

The Statement has (6.15) with the source's signs, the source's energy, and the conclusion as "differentiable at `t` with derivative 0" for each `t ∈ [0,T]`. `Φ` is C^∞ on `R` and not assumed increasing; `m` is not assumed positive; `ε` and `T` are any reals. The Fidelity section lists each of these. `H` jointly C^∞ and periodic in `x` is the source's implicit setting. Page and number are right.

As for the sibling notes, `u`, `m` are jointly C^∞ on `R × R^d` and the equations are asked on `[0,T]` only; the Statement says so, and by the paragraph above the two-sided derivative at the end times is still the right one.

## Note against Lean

`MFG.Potential.hamiltonian_energy_conservation` matches the Statement: `H x p` with `p = (∂_i (u t) x)_i`; `partialDeriv i (H y) p` is `∂_{p_i} H(y, p)`; the second equation is `deriv m - Σ_i ∂_i (y ↦ ∂_{p_i}H(y, Du(t,y)) * m t y) = ε Σ_i ∂_i∂_i m`; the conclusion is `HasDerivAt (fun s => ∫ x in euclideanCell d, (H x (Du s x) * m s x - Φ (m s x) + ε * Σ_i ∂_i (u s) x * ∂_i (m s) x)) 0 t` for all `t ∈ Icc 0 T`.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | source | Dimension. |
| T : ℝ | standing | The chapter's time interval `[0,T]`; `T > 0` is not needed. |
| ε : ℝ | source | The viscosity of (6.15); its sign is not used. |
| H | source | The Hamiltonian `H(x, p)`. |
| Φ : ℝ → ℝ | source | The potential of the coupling. |
| u m | source | The solution, as periodic lifts, time first. |
| hH_smooth : ContDiff ℝ ∞ (uncurry H) | standing | "All functions are C^∞." |
| hH_per | typing | `H(·, p)` is a function on the torus. |
| hΦ_smooth : ContDiff ℝ ∞ Φ | standing | C^∞; `Φ'` appears in (6.15). |
| hu_smooth, hm_smooth | standing | Solutions are C^∞. |
| hu_per, hm_per on Icc 0 T | typing | Functions on the torus. |
| hhj | source | First equation of (6.15). |
| hfp | source | Second equation of (6.15). |
| t ∈ Icc 0 T | source | The time at which the derivative is taken. |

No `excess` row.

## Checks

- Vacuity: `H = 0, Φ = 0, u = 0, m = 0` satisfies everything. A non-constant example: `H(x,p) = |p|²/2 + c`, `Φ = 0`, `u(t,x) = c t`, `m = 1`, for any `ε`. For `T < 0` the statement is empty, which is harmless.
- Junk values: `HasDerivAt` asserts differentiability, so the conclusion cannot hold through `deriv`'s junk value. The integrand is continuous in `x` on the bounded cell for every `s`, so the integral is a true integral for every `s ∈ R`. `deriv Φ` and all `partialDeriv` are of C^∞ functions.
- Definitions: `partialDeriv i (H y)` differentiates in the second variable with the first frozen, which is `D_p H`. `WithLp.toLp 2 fun i => partialDeriv i (u t) x` is the vector `Du(t,x)`.
- Theorem constants: none.
- Weak target: no. The source's `d/dt (...) = 0` is stated at every `t ∈ [0,T]` with differentiability.
- Known traps: the sign of `Φ(m)` and of the `ε Du·Dm` term; `D_pH` inside the divergence multiplied by `m`; the two-sided derivative at `t = 0` and `t = T`, treated above.
- `d = 0`: sums are empty, the energy is `H m - Φ(m)` at a point, and the equations give `m' = 0` and `u' = H - Φ'(m)`, so the derivative is 0. True.
- Mechanical warnings from `mfg.py coherence` for this statement: none. Run in the worktree after its export was rebuilt, `coherence` prints no warning about this note or its declaration; its one problem is that the branch's ledger is out of date, which recording this audit refreshes.

## Misprints

None. In the proof on p. 67 the second line has already used the second equation of (6.15) to replace `div(D_pH m) + εΔm` by `m_t`, which is why only `m_t` multiplies the bracket.

Verdict: PASS

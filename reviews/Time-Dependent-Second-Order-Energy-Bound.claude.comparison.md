# Audit of Time-Dependent-Second-Order-Energy-Bound (claude, claude-audit-1)

Fingerprint: 9fbfe3e1af6bf63b059423d3871b353580ec52013fde5e463e242e57fb2d1775

Audited at commit 7366e6e2 of `land/mfg-energy-contracts`. The note, the challenge and the source were read before the fingerprint could be computed, because the worktree's build was waiting for the machine's build slot; the fingerprint above is of that same commit.

## Premises first (from the source, before opening the Lean or the challenge)

Source: Gomes, Pimentel, Voskanyan (2016), Chapter 6, printed pp. 61 and 65, Proposition 6.10 (Section 6.4.2).

Standing assumptions (p. 61): system (6.2) with `T > 0`, conditions (6.3), `m_0 > 0`, `∫ m_0 = 1`, `V`, `u_T`, `m_0`, `u`, `m` C^∞, `m > 0`, `F` local and C^∞ on `m > 0`, `ε ≥ 0`. Section 6.4 says the second-order estimates also hold for first-order games.

Proposition 6.10: let `(u, m)` be a classical solution of (6.2) with `m_0, u_T, V ∈ C²`, `F` local. Then there is `C > 0`, independent of the solution, with `∫_0^T ∫_{T^d} |D²u|² m + F'(m)|Dm|² dx dt ≤ C + C ‖u(·,0)‖_{L¹(T^d)}`. The proof uses `u(T) = u_T` and `m(0) = m_0`, so (6.3) is assumed.

Own derivation, to see what `C` depends on. Apply `Δ` to the first equation, multiply by `m`, integrate in `x` and `t`, and use the second equation: the `ε` terms cancel whatever the sign of `ε`, the transport terms cancel, and `∫∫ |D²u|² m + F'(m)|Dm|² = -∫∫ ΔV m + ∫ m(T) Δu_T - ∫ Δm_0 u(0)`. With `m > 0` and `∫ m(t) = 1` (from the second equation and `∫ m_0 = 1`), the right side is at most `T ‖ΔV‖_∞ + ‖Δu_T‖_∞ + ‖Δm_0‖_∞ ∫ |u(0)|`. So `C` depends on `T, V, u_T, m_0` only: not on `ε`, `F` or the solution, and neither `ε ≥ 0` nor `F' ≥ 0` is used.

## Note against source

The Statement has both equations, both conditions of (6.3), `∫ m_0 = 1`, `T > 0`, `m > 0`, and the source's two terms and right-hand side, with `u(0,·)`. It puts `C` before `ε`, `F`, `u`, `m`, which is stronger than the source's "independent of the solution" and true by the derivation above; the Fidelity section says this. It drops `ε ≥ 0` and `m_0 > 0` (the latter follows from `m(0) = m_0` and `m > 0`), and says so for `ε`. `F` is C^∞ on `(0,∞)`, as in the source. The data are C^∞ where the proposition says C²: under the chapter's standing assumption and for a C^∞ solution, `u_T = u(T,·)` and `m_0 = m(0,·)` are C^∞ anyway, and so is `V`, by the first equation. Page and number are right.

As for the sibling notes, the extension of `u`, `m` to all `t ∈ R` is in the Statement and not in the list of differences; it loses nothing.

## Note against Lean

`MFG.TimeDependentExistence.timeDependent_second_order_energy_bound` matches the Statement: `hT`, the data, `hm0_mass`, then `∃ C > 0, ∀ ε F u m`, `ContDiffOn ℝ ∞ F (Ioi 0)`, smoothness, periodicity and positivity on `Icc 0 T`, the two equations, the two conditions, and `∫ t in 0..T, ∫ x in euclideanCell d, ((Σ_i Σ_j (∂_i ∂_j (u t) x)^2) * m t x + deriv F (m t x) * Σ_i (∂_i (m t) x)^2) ≤ C + C * ∫ x in euclideanCell d, |u 0 x|`.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | source | Dimension. |
| T : ℝ, hT : 0 < T | source | The horizon, `T > 0`. |
| V uT m0 : SmoothPeriodic d | source | The data of (6.2)–(6.3). |
| SmoothPeriodic.toFun | typing | Lift of a torus function. |
| SmoothPeriodic.smooth | standing | "All functions are C^∞"; see the remark on C². |
| SmoothPeriodic.periodic | typing | A function on `T^d`. |
| hm0_mass | source | `∫ m_0 = 1`. |
| C, C > 0 | source | The constant, independent of the solution; here also of `ε` and `F`, which is true. |
| ε : ℝ | source | The viscosity; its sign is not used. |
| F : ℝ → ℝ | typing | `F` on `R^+`, made total. |
| u m | source | The solution, as periodic lifts. |
| ContDiffOn ℝ ∞ F (Ioi 0) | standing | "`F(m)` is C^∞ in the set `m > 0`." |
| ContDiff ℝ ∞ (uncurry u), (uncurry m) | standing | Classical solutions are C^∞. |
| periodicity of u t, m t on Icc 0 T | typing | Functions on the torus. |
| ∀ t ∈ Icc 0 T, ∀ x, 0 < m t x | standing | `m > 0`. |
| Hamilton–Jacobi equation | source | First equation of (6.2). |
| Fokker–Planck equation | source | Second equation of (6.2). |
| ∀ x, u T x = uT x | source | (6.3). |
| ∀ x, m 0 x = m0 x | source | (6.3). |

No `excess` row.

## Checks

- Vacuity: `V = 0, u_T = 0, m_0 = 1, F = 0, u = 0, m = 1`.
- Junk values: `Ioi 0` is open and `F` is C^∞ on it, so `deriv F (m t x)` is the true derivative at every `m t x > 0`, and is continuous there. All `partialDeriv` are of C^∞ functions. The integrand on the left is continuous on the compact `[0,T] × [0,1]^d`, and `|u 0 ·|` is continuous, so all three integrals are true integrals.
- `d = 0`: both sums are empty, the left side is 0, the right side is `C + C|u(0)| > 0`. True.
- Theorem constants: `C` depends on `d, T, V, u_T, m_0` only. Stronger than the source and true (see the derivation).
- Weak target: no; the two terms and the `L¹` norm of `u(·,0)` are the source's.
- Known traps: the term `F'(m)|Dm|²` has no sign and is not replaced by its absolute value, as in the source; `u` at time 0, not `T`; `|D²u|²` is the full double sum.
- Mechanical warnings from `mfg.py coherence` for this statement: none. Run in the worktree after its export was rebuilt, `coherence` prints no warning about this note or its declaration; its one problem is that the branch's ledger is out of date, which recording this audit refreshes.

## Misprints

p. 65, proof of Proposition 6.9: the domain is printed `T t^d` in one integral. Not in the statement audited here.

Verdict: PASS

# Audit of Time-Dependent-First-Order-Energy-Bound (claude, claude-audit-1)

Fingerprint: 6479a25d1a9f76b2d065a5aa06787b890510ecfed8511e8ca1cf611cd7fd75da

Audited at commit 7366e6e2 of `land/mfg-energy-contracts`. The note, the challenge and the source were read before the fingerprint could be computed, because the worktree's build was waiting for the machine's build slot; the fingerprint above is of that same commit.

## Premises first (from the source, before opening the Lean or the challenge)

Source: Gomes, Pimentel, Voskanyan (2016), Chapter 6, printed pp. 61 and 63–64, Proposition 6.6.

Standing assumptions (p. 61): the system (6.2), `-u_t - εΔu + |Du|²/2 + V = F(m)`, `m_t - εΔm - div(mDu) = 0`, with `T > 0`; (6.3), `u(x,T) = u_T(x)`, `m(x,0) = m_0(x)`; `m_0 > 0`, `∫ m_0 = 1`; `V`, `u_T`, `m_0` C^∞; `F : R^+ → R` C^∞ on `m > 0`; "for some of the estimates, we require that `F` satisfies" (6.4): `∫_{T^d} F(m) ≤ C + (1/2) ∫_{T^d} m F(m)`; a classical solution is C^∞ with `m > 0`; `ε ≥ 0`.

Proposition 6.6: there exists a constant `C > 0` such that for any classical solution `(u, m)` of (6.2), `∫_{T^d} ∫_0^T (m + m_0) |Du|²/2 + m F(m) dt dx ≤ C`. Quantifiers: the data `d, ε, T, V, u_T, m_0, F` and the constant of (6.4) are fixed first; then `C`; then all solutions. `C` may depend on all the data and not on `(u, m)`. The proof uses (6.3), mass conservation, and at its last step (6.4).

How (6.4) is quantified. The source states it as a property of `F`, written with the letter `m`. The last step of the proof needs `∫∫ m_0 F(m) ≤ C + (1/2) ∫∫ m F(m)`, which is not (6.4) for the one density `m(·,t)` (the weight is `m_0`, not 1). Read as a property of `F` over all smooth positive densities of mass one, (6.4) does give it. Own sketch: testing (6.4) on smooth approximations of two-valued densities `a` on a set of measure `λ` and `b` elsewhere, `λa + (1-λ)b = 1`, gives with `b = 2` that `F ≤ 2C` on `(0,1)`, and with `a = 1/2`, `b → ∞` that `F` is bounded below near infinity. With `F` continuous on `(0,∞)`, `F` is bounded above on `(0, 2 max m_0]` and below on `[2 min m_0, ∞)`. Then `∫ F(m)(m_0 - m/2)` is at most `max m_0 · sup_{(0, 2 max m_0]} F^+` on `{m < 2m_0}` plus `(1/2) sup_{[2 min m_0,∞)} F^- · ∫ m` on `{m > 2 m_0}`, a constant since `∫ m = 1`. So the universal reading is the source's assumption, and it is what the proof needs.

## Note against source

The Statement has the source's two equations, both conditions of (6.3), `m_0 > 0`, `∫ m_0 = 1`, `T > 0`, `ε ≥ 0`, and the source's integrand `(m + m_0)|Du|²/2 + m F(m)`. `C > 0` is chosen before `(u, m)`, as in the source. (6.4) is stated for every smooth periodic `ρ > 0` of mass one, with its constant named `C_F`, and the Fidelity section says so and why. `F` is asked to be continuous on `(0,∞)`, weaker than the source's C^∞, which only widens the theorem. The order of integration (time outside) is said. Page and number are right.

Not listed in "Differences from the source", as for the sibling note: `u`, `m` are jointly C^∞ on `R × R^d`, not only on `[0,T]`. The Statement says it; it loses nothing, by smooth extension in `t` of functions C^∞ up to the boundary. Not a reason to fail.

## Note against Lean

`MFG.TimeDependentExistence.timeDependent_first_order_energy_bound` matches the Statement: the hypotheses on the data come first, then `∃ C > 0, ∀ u m`, then smoothness, periodicity on `Icc 0 T`, positivity, the two conditions of (6.3), the two equations with the source's signs (`deriv m - ε Σ ∂_i∂_i m - Σ ∂_i (m ∂_i u) = 0`), and `∫ t in 0..T, ∫ x in euclideanCell d, ((m + m0) * (Σ (∂_i u)^2 / 2) + m * F m) ≤ C`.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | source | Dimension. |
| V uT m0 : SmoothPeriodic d | source | The C^∞ potential, terminal datum and initial density. |
| SmoothPeriodic.toFun | typing | Lift of a torus function. |
| SmoothPeriodic.smooth | standing | "All functions are C^∞." |
| SmoothPeriodic.periodic | typing | A function on `T^d`. |
| F : ℝ → ℝ | typing | `F : R^+ → R` made total; only values on `(0,∞)` enter, since `ρ > 0`, `m > 0`. |
| CF : ℝ | source | The constant `C` of (6.4). |
| ε : ℝ | source | The viscosity. |
| T : ℝ | source | The horizon. |
| hε : 0 ≤ ε | standing | "Any value of `ε ≥ 0`." |
| hT : 0 < T | source | `T > 0`. |
| hm0_pos : ∀ x, 0 < m0 x | source | `m_0 > 0`. |
| hm0_mass : ∫ x in euclideanCell d, m0 x = 1 | source | `∫ m_0 = 1`, the torus integral as the integral over the unit cell. |
| hF_cont : ContinuousOn F (Ioi 0) | standing | Weaker than the source's "`F` is C^∞ in `m > 0`"; needed for the integrals to be defined. |
| hF_cond | source | (6.4), as a property of `F` over all smooth positive densities of mass one; see "How (6.4) is quantified". |
| C, C > 0 | source | The constant of the proposition, before the solution. |
| u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ | source | The solution, as periodic lifts, time first. |
| ContDiff ℝ ∞ (uncurry u), ContDiff ℝ ∞ (uncurry m) | standing | Classical solutions are C^∞; on `R × R^d`, see the remark on extension. |
| ∀ t ∈ Icc 0 T, IsPeriodic (u t); same for m | typing | Functions on the torus. |
| ∀ t ∈ Icc 0 T, ∀ x, 0 < m t x | standing | `m > 0` for a classical solution. |
| ∀ x, u T x = uT x | source | (6.3). |
| ∀ x, m 0 x = m0 x | source | (6.3). |
| Hamilton–Jacobi equation on Icc 0 T | source | First equation of (6.2). |
| Fokker–Planck equation on Icc 0 T | source | Second equation of (6.2). |

No `excess` row.

## Checks

- Vacuity: `V = 0, u_T = 0, m_0 = 1, F = 0, C_F = 0, u = 0, m = 1` satisfies everything. `hF_cond` is satisfiable by the couplings the book uses: `F(m) = m^α`, since `s^α ≤ c + s^{α+1}/2`, and `F = ln`, since `∫ ln ρ ≤ 0` by Jensen and `ρ ln ρ ≥ -1/e`.
- Junk values: every `deriv` and `partialDeriv` is of a C^∞ function. In `hF_cond`, `F ∘ ρ` and `ρ · F ∘ ρ` are continuous and periodic (ρ is bounded below by a positive constant), so both integrals over the bounded cell are true integrals. In the conclusion, `m ≥ c > 0` on the compact `[0,T] × [0,1]^d`, so the integrand is continuous there; the inner integral is a true integral and is continuous in `t`, and the interval integral with `0 < T` is a true integral. Nothing defaults to 0.
- `d = 0`: the cell is a point, `ρ = 1` is the only density, `m = m_0 = 1` by the Fokker–Planck equation, and the conclusion reads `T · F(1) ≤ C`. True.
- Definitions: `euclideanCell d = {x | ∀ i, x i ∈ Ioc 0 1}` with Lebesgue measure has measure one and is a fundamental domain, so its integral is the torus integral of the source.
- Theorem constants: `C` may depend on `d, V, u_T, m_0, F, C_F, ε, T`, and not on `(u, m)`. That is the source's claim.
- Weak target: the bound is the source's, with the factor 1/2 of the statement (the proof in the source reaches 1/4 first, which only changes `C`).
- Known traps: order of quantifiers (`C` before `u, m`); the weight `m + m_0`; signs in the Fokker–Planck equation; time-outside integral equals the source's by Fubini for a continuous integrand. All correct.
- Mechanical warnings from `mfg.py coherence` for this statement: none. Run in the worktree after its export was rebuilt, `coherence` prints no warning about this note or its declaration; its one problem is that the branch's ledger is out of date, which recording this audit refreshes.

## Misprints and gaps in the source

- p. 64, proof of Proposition 6.6: "estimates in (6.12)" presumably means the estimates just displayed after (6.7); (6.12) is in Section 6.6, later in the book. It does not affect the statement.
- p. 64, last line of the proof: "(6.4)" is applied to `∫∫ m_0 F(m)`, which needs the argument sketched above. The note's universal reading of (6.4) covers it and says so.

Verdict: PASS

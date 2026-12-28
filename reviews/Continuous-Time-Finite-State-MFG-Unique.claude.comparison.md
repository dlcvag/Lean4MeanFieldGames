# Continuous-Time-Finite-State-MFG-Unique: Claude's comparison

Verdict: PASS

The statement is a true Lasry–Lions uniqueness theorem for the continuous-time finite-state MFG, in the setting of Gomes–Mohr–Souza (2013) with a separated Hamiltonian. The note says plainly that it is a variant of Theorem 2 of the preprint and not that theorem itself, and names the separated form in its Statement. I checked the proof sketch below.

## Premises from the sources, written before reading the Lean

**Gomes–Mohr–Souza, arXiv:1203.3173v1** (`literature/papers/GomesMohrSouza2013/arXiv-1203.3173.pdf`).
- Standing: finite state set `I_d = {1,…,d}`; `θ : [0,T] → S^d` (probability simplex); `h(z, θ, i) = min_α c(i,θ,α) + α·(z − z_i 1)`, which depends only on `Δ_i z` (p. 5, "h(Δ_i z,θ,i) = h(z,θ,i)").
- Proposition 1(a), eq. (7), p. 6: for all `z, v`, `h(z+v,θ,i) − h(z,θ,i) ≤ Σ_j α*_j(z,θ,i) v_j`, with `α*_j ≥ 0` for `j ≠ i`; writing `α*_i = −Σ_{j≠i} α*_j`, the rates form a Markov generator.
- System (12)–(13), p. 8: `dθ^i/dt = Σ_j θ^j α*_i(Δ_j u, θ, j)`, `−du^i/dt = h(Δ_i u, θ, i)`, `θ(0) = θ_0`, `u^i(T) = ψ^i(θ(T))`.
- Assumption 1 (17), p. 9: `Σ_i (θ^i − θ̃^i)(ψ^i(θ) − ψ^i(θ̃)) ≥ 0` on `S^d`.
- Assumption 2 (18), p. 10: uniform concavity of `h` in the non-degenerate directions.
- Assumption 3 (19), p. 10: joint strong monotonicity of `h` in `θ`; the paper notes all three hold when `h(Δ_i z,θ,i) = h̃(Δ_i z,i) + f^i(θ)` with `h̃` uniformly concave and `f` strongly monotone, `(f(θ) − f(θ̃))·(θ − θ̃) ≥ γ|θ − θ̃|²`.
- Theorem 2, p. 12: under Assumptions 1–3, (12)–(13) has a unique solution `(θ, u)`. Quantifiers: `T > 0` fixed; both solutions take values in `S^d` for `θ`.

**Gomes–Pimentel–Voskanyan (2016), §1.1.5, Theorem 1.3, printed p. 13**: with `F` strictly Lasry–Lions monotone (1.22), classical solutions of (1.1)–(1.2) are unique; the HJ equation is `−u_t + H(x, Du, m) = 0` and the transport is `m_t − div(D_pH m) = 0` (1.18).

Dictionary: `H₀ = −h̃` (convex), `F = f`, `Q_{ji}(p) = α*_i(p, j)` with the diagonal set to minus the off-diagonal row sum, `uT = ψ`, `m = θ`. Then `−u' = h` becomes `u' = H₀ − F`, and (7) becomes `H₀(p₂) − H₀(p₁) + Σ_i Q_{ji}(p₁)(p₂ − p₁)_i ≥ 0` for all `p₁, p₂`, because `h` is invariant under adding a multiple of `1`.

## Comparison

**Source against note.** The note keeps the source's monotone terminal cost (Assumption 1) and the Markov structure of the rates, assumes the separated form that the source names as its main example, replaces strong monotonicity of `f` by strict Lasry–Lions monotonicity (as in GPV Theorem 1.3), drops uniform concavity (Assumption 2), and allows `H₀`, `F` and `Q` to depend on `t`. Its Fidelity section says what Theorem 2 assumes and that the note is "a restricted/variant form … and not Theorem 2 itself". The Statement says "for the separated Hamiltonian". The Fidelity section's discussion of `hConvex` is accurate: for a Hamiltonian written in differences (as the source's `h` is) the full-row inequality is exactly (7) with `Q_jj = −Σ_{i≠j} Q_ji`; it fails only if one writes `H_j` as a function of `p` that ignores `p_j`.

**Note against Lean.** `IsFiniteStateMFGSolution (fun t i p m => H₀ t i p − F t m i) (fun t i p x => Q t i p) m₀ uT T u m` unfolds to `m 0 = m₀`, `u T = uT (m T)`, `u_i' = H₀(t,i,Δ_i u) − F_i(t,m)` and `m_i' = Σ_j m_j Q_{ji}(t, Δ_j u)`, all as `HasDerivWithinAt` on `Icc 0 T`. With `stateDiff u i j = u j − u i` this is (12)–(13) under the dictionary. The remaining hypotheses match the note's bullets one for one, and the conclusion is equality of both components on `[0, T]`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `ι`, `[Fintype ι]` | standing | The finite state set `I_d`. |
| `H₀ : ℝ → ι → (ι → ℝ) → ℝ` | ruled (plan.md section 14; plan.md section 7, restricted statements, 22 November 2026) | The convex part `−h̃` of the source's separated `h`; time dependence is a generalization, checked by the sketch below, and the separated form is named in the Statement and Fidelity. |
| `Q : ℝ → ι → (ι → ℝ) → ι → ℝ` | source | The optimal rates `α*` of (12), depending on `Δ_j u` only, as in the separated case. |
| `F : ℝ → (ι → ℝ) → ι → ℝ` | ruled (plan.md section 14; plan.md section 7, restricted statements, 22 November 2026) | The coupling `f` of the separated form; time dependence is a generalization covered by the sketch. |
| `m₀ : ι → ℝ` | source | `θ_0` in (13). |
| `uT : (ι → ℝ) → ι → ℝ` | source | `ψ` in (13). |
| `T : ℝ`, `hT : 0 ≤ T` | source | The horizon; `T = 0` is a harmless trivial endpoint (see vacuity). |
| `u₁ m₁ u₂ m₂ : ℝ → ι → ℝ` | source | The two solutions `(θ, u)`, `(θ̃, ũ)`. |
| `hSol₁`, `hSol₂` | source | (12)–(13) under the dictionary. |
| `hm₁`, `hm₂` | standing | `θ : [0,T] → S^d` throughout the source. |
| `hMarkov` | source | `α* ≥ 0` off the diagonal, diagonal minus the row sum (Proposition 1, p. 6; generator (9)). |
| `hConvex` | source | Eq. (7) of Proposition 1(a), for `h = −H₀`, with the diagonal convention above. |
| `hMonoF` (strict Lasry–Lions monotone on the simplex) | ruled (plan.md section 14) | Weaker than the source's strong monotonicity (Assumption 3 in separated form), and the GPV Theorem 1.3 condition (1.22); the sketch shows it suffices. |
| `hMonoT` | source | Assumption 1, (17). |

**Proof sketch, which I checked.** Write `p_{k,j} = Δ_j u_k(t)`, `w = u₁ − u₂`, `g(t) = Σ_i w_i (m₁ − m₂)_i`. Using zero row sums, `Σ_i w_i Σ_j m_{k,j} Q_{ji}(p_{k,j}) = Σ_j m_{k,j} Q_j(p_{k,j})·(p_{1,j} − p_{2,j})`. Hence
`g' = −Σ_i (F_i(m₁) − F_i(m₂))(m₁ − m₂)_i − Σ_j m_{1,j} B(p_{2,j}, p_{1,j}) − Σ_j m_{2,j} B(p_{1,j}, p_{2,j})`, with `B(q,p) = H₀(q) − H₀(p) + Q(p)·(q − p) ≥ 0` by `hConvex`. With `m_k ≥ 0` (`hm`) and Lasry–Lions monotonicity, `g' ≤ 0`. `g(0) = 0` and `g(T) ≥ 0` by `hMonoT`, so `g` is constant, `g' ≡ 0`, the coupling pairing vanishes, and strict monotonicity gives `m₁ = m₂`. Then `w_i' = H₀(Δ_i u₁) − H₀(Δ_i u₂) ≥ −Σ_k Q_{ik}(Δ_i u₂)(w_k − w_i)`; at an index maximizing `w(t)` the right side is `≥ 0` (off-diagonal `Q ≥ 0`, diagonal term zero). With the barrier `w − ε(T − t)` and `w(T) = 0`, `w ≤ εT` for all `ε > 0`, so `w ≤ 0`; symmetry gives `u₁ = u₂`. No Lipschitz bound or strict convexity is needed.

**Vacuity and junk values.** No `fderiv`, integral or division. `HasDerivWithinAt` on `Icc 0 T` determines the derivative for `T > 0`; for `T = 0` the derivative clauses are trivial but the conclusion is then `m₁ 0 = m₀ = m₂ 0` and `u₁ 0 = uT(m₀) = u₂ 0`, which is correct. Hypotheses are jointly satisfiable (e.g. `H₀ = 0`, `Q = 0`, `F t m = m`, `uT = 0`, constant `m = m₀ ∈ Δ`, `u` solving `u' = −m₀`).

**Definitions.** `ProbSimplex`, `stateDiff`, `IsMarkovRateMatrix`, `IsLasryLionsMonotoneOn`, `IsStrictlyLasryLionsMonotoneOn` and `IsFiniteStateMFGSolution` are concrete predicates with no choice or junk values, and characterize the source's notions under the sign dictionary above.

**Constants and witnesses.** None; the conclusion is an equality.

**Coherence warnings.** `mfg.py coherence` prints none for this note.

**Weak target.** Not a stand-in for Theorem 2, and the note does not claim to be.

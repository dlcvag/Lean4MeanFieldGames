# Stationary-Ergodic-Finite-State-Duality-Identity: Claude's comparison

Verdict: PASS

A project lemma, tagged `project-lemma`, whose Fidelity section says that Gomes–Mohr–Souza (2013) does not print it and names the nearest printed computation. I checked that claim and the identity itself (sketch below); the statement is true and needs only zero row sums.

## Premises from the sources, written before reading the Lean

**Gomes–Mohr–Souza, arXiv:1203.3173v1** (`literature/papers/GomesMohrSouza2013/arXiv-1203.3173.pdf`).
- Definition 3 (Section 2.12, printed p. 15): `(θ̄, ū, κ) ∈ S^d × R^d × R` is a stationary solution if `Σ_j θ̄^j α*_i(Δ_j ū, θ̄, j) = 0` and `h(Δ_i ū, θ̄, i) = κ` for every `i`. Standing: `θ̄ ∈ S^d`; `α*` has zero row sums once the diagonal is set to minus the off-diagonal sum.
- Lemma 1 proof (Section 2.9, printed pp. 10–11) is the time-dependent cross-testing computation `d/dt (θ − θ̃)·(u − ũ) = …`, using `(ũ^i − u^i) Σ_j α*_j(Δ_i u, θ, i) = 0`, i.e. zero row sums.
- The paper prints no stationary ergodic identity of this form.

**Gomes–Pimentel–Voskanyan (2016)**, §1.1.4 (1.21), printed p. 12: stationary system `H(x, Du, m) = H̄`, `−div(D_pH m) = 0`, `m` a probability measure; §1.1.5 (1.23)–(1.24), printed p. 13: the time-dependent cross-testing identity with the quadratic Bregman term `−((m₁ + m₂)/2)|Du₁ − Du₂|²`.

## Comparison

**Source against note.** The note's identity is the stationary, finite-state analogue of GPV (1.23)–(1.24) with a general Bregman-type term in place of the quadratic one, and of the computation in GMS's Lemma 1 proof. The Fidelity section says the identity is not printed and is a project lemma, and that only zero row sums are needed. All accurate.

**Note against Lean.** `IsStationaryErgodicMFGSolution H Q F u m Hbar` unfolds to `m ∈ ProbSimplex ι`, `H_i(Δ_i u) = F_i(m) + Hbar` and `Σ_j m_j Q_{ji}(Δ_j u) = 0`. Under `H ↔ −h̃`, `F ↔ f`, `Hbar ↔ −κ` this is GMS Definition 3 in the separated case and GPV (1.21) in finite-state form. The Lean conclusion is the note's displayed identity term for term, with `Δ_j u = stateDiff u j`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `ι`, `[Fintype ι]` | standing | GMS's finite state set. |
| `H : ι → (ι → ℝ) → ℝ` | source | The state-wise Hamiltonian, `−h̃` in GMS's separated form; no convexity is assumed or needed. |
| `Q : ι → (ι → ℝ) → ι → ℝ` | source | GMS's rates `α*`. |
| `F : (ι → ℝ) → ι → ℝ` | source | The coupling `f`. |
| `u₁ m₁ u₂ m₂ : ι → ℝ` | source | The two stationary solutions `(θ̄, ū)`. |
| `Hbar₁ Hbar₂ : ℝ` | source | The constants `κ` (up to sign), GPV's `H̄`. |
| `hSol₁`, `hSol₂` | source | GMS Definition 3 / GPV (1.21), with `m ∈ Δ(ι)`. |
| `hRow` | source | Zero row sums of the generator, used in GMS's Lemma 1 proof. |

**Proof sketch, which I checked.** Let `p_{k,j} = Δ_j u_k`. For `k = 1`: `Σ_j m_{1,j} Q_j(p_{1,j})·(p_{2,j} − p_{1,j}) = Σ_i (u₂ − u₁)_i Σ_j m_{1,j} Q_{ji}(p_{1,j}) − Σ_j m_{1,j}(u₂ − u₁)_j Σ_i Q_{ji}(p_{1,j}) = 0 − 0`, by the Kolmogorov equation and `hRow`; likewise for `k = 2`. From the HJ equations, `Σ_j (m₁ − m₂)_j (H_j(p_{1,j}) − H_j(p_{2,j})) = Σ_j (F_j(m₁) − F_j(m₂))(m₁ − m₂)_j + (Hbar₁ − Hbar₂)·Σ_j (m₁ − m₂)_j`, and the last sum is `1 − 1 = 0`. The left side of the identity is therefore `CF − Σ_j (m₁ − m₂)_j (H_j(p_{1,j}) − H_j(p_{2,j})) + 0 + 0 = CF − CF = 0`.

**Vacuity and junk values.** No derivative, integral or division; hypotheses are satisfiable (e.g. `H = Q = F = 0`, `Hbar = 0`, any `m ∈ Δ`, any `u`). Nothing vacuous.

**Definitions.** `IsStationaryErgodicMFGSolution`, `stateDiff`, `ProbSimplex`: concrete, no choice or junk values.

**Constants and witnesses.** None: an exact identity.

**Coherence warnings.** `mfg.py coherence` prints none for this note.

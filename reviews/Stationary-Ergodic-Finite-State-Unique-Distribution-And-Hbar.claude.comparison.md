# Stationary-Ergodic-Finite-State-Unique-Distribution-And-Hbar: Claude's comparison

Verdict: PASS

A project lemma, tagged `project-lemma`. Its Fidelity section says accurately that Gomes–Mohr–Souza's Theorem 3(b) has different hypotheses and a different conclusion, and that the note is the finite-state counterpart of GPV §1.1.4–1.1.5. I checked the proof sketch below; the statement is true, and it does not claim uniqueness of `u`.

## Premises from the sources, written before reading the Lean

**Gomes–Mohr–Souza, arXiv:1203.3173v1** (`literature/papers/GomesMohrSouza2013/arXiv-1203.3173.pdf`).
- Definition 3 (p. 15): `(θ̄, ū, κ) ∈ S^d × R^d × R` with `Σ_j θ̄^j α*_i(Δ_j ū, θ̄, j) = 0` and `h(Δ_i ū, θ̄, i) = κ`.
- Proposition 1(a), (7), p. 6: `h(z + v) − h(z) ≤ Σ_j α*_j(z) v_j`, `α*_j ≥ 0` for `j ≠ i`.
- Theorem 3(b) (p. 15): under Assumptions 2, 3 (uniform concavity of `h`, strong joint monotonicity in `θ`) and contractivity (Definition 2), the stationary solution is unique up to adding a constant to `ū`.
- Separated case (p. 10): `h = h̃(Δ_i z, i) + f^i(θ)` with `f` monotone.

**Gomes–Pimentel–Voskanyan (2016)**: stationary system (1.21), p. 12, with unknown `(u, m, H̄)`, `m` a probability measure; Lasry–Lions condition (1.22) and Theorem 1.3, p. 13 (strict monotonicity gives `m₁ = m₂`).

## Comparison

**Source against note.** The note keeps the separated finite-state stationary system, assumes the subgradient form of (7) and strict Lasry–Lions monotonicity (GPV (1.22)) instead of GMS's uniform concavity, strong monotonicity and contractivity, and concludes uniqueness of `m` and of the constant only. The Fidelity section says this is not Theorem 3(b) and is a project lemma; accurate.

**Note against Lean.** The solution predicate unfolds as in the duality-identity note: `m ∈ Δ(ι)`, `H_i(Δ_i u) = F_i(m) + Hbar`, `Σ_j m_j Q_{ji}(Δ_j u) = 0`. `hRow`, `hConvex`, `hMono` are the note's three bullets verbatim, and the conclusion `m₁ = m₂ ∧ Hbar₁ = Hbar₂` is the note's.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `ι`, `[Fintype ι]` | standing | GMS's finite state set. |
| `H : ι → (ι → ℝ) → ℝ` | source | `−h̃` in GMS's separated form. |
| `Q : ι → (ι → ℝ) → ι → ℝ` | source | GMS's rates `α*`. |
| `F : (ι → ℝ) → ι → ℝ` | source | The coupling `f`. |
| `u₁ m₁ u₂ m₂ : ι → ℝ` | source | Two stationary solutions. |
| `Hbar₁ Hbar₂ : ℝ` | source | `κ` (up to sign) / GPV's `H̄`. |
| `hSol₁`, `hSol₂` | source | GMS Definition 3 / GPV (1.21). |
| `hRow` | source | Zero row sums of the generator. |
| `hConvex` | source | GMS (7) for `h = −H`, with `Q_jj = −Σ_{i≠j} Q_ji`. |
| `hMono` | source | GPV (1.22), strict Lasry–Lions monotonicity on the simplex. |

**Proof sketch, which I checked.** By the duality identity (proved from `hSol` and `hRow` alone), `CF + Σ_j m_{1,j} B(p_{2,j}, p_{1,j}) + Σ_j m_{2,j} B(p_{1,j}, p_{2,j}) = 0` with `B(q,p) = H(q) − H(p) + Q(p)·(q − p) ≥ 0` by `hConvex` and `m_k ≥ 0`. So `CF ≤ 0`, and strict monotonicity on `Δ(ι)` gives `m₁ = m₂ =: m`. Then `H_j(p_{1,j}) − H_j(p_{2,j}) = Hbar₁ − Hbar₂` for every `j`. Averaging against `m` (total mass 1) and using `hConvex` at `p_{2,j}`: `Hbar₁ − Hbar₂ ≥ −Σ_j m_j Q_j(p_{2,j})·(p_{1,j} − p_{2,j}) = 0`, the last sum vanishing by the Kolmogorov equation for `(u₂, m)` and `hRow`. Symmetrically `Hbar₂ − Hbar₁ ≥ 0`. Off-diagonal nonnegativity of `Q` is not used, and none is assumed.

**Vacuity and junk values.** No derivative, integral or division. The note's example (`H = Q = 0`, `F = id`, `m` uniform, `Hbar = −1/|ι|`) satisfies every hypothesis, so nothing is vacuous.

**Definitions.** Concrete predicates from `lean/MFG/Spec/FiniteState/Basic.lean`; no choice or junk values.

**Constants and witnesses.** None.

**Coherence warnings.** `mfg.py coherence` prints none for this note.

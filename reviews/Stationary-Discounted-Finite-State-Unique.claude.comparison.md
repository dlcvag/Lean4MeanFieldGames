# Stationary-Discounted-Finite-State-Unique: Claude's comparison

Verdict: PASS

A project lemma, tagged `project-lemma`, whose Fidelity section says plainly that neither cited paper prints it: Gomes–Mohr–Souza (2013) has no discounted problem and Ferreira–Gomes–Üçer treat existence only. I checked that both statements about the sources are accurate and wrote the proof sketch below; the statement is true.

## Premises from the sources, written before reading the Lean

**Gomes–Mohr–Souza, arXiv:1203.3173v1** (`literature/papers/GomesMohrSouza2013/arXiv-1203.3173.pdf`). The finite-state setting: states `I_d`, distributions in `S^d`, `h(Δ_i z, θ, i)` concave with the superdifferential inequality (7) (Proposition 1(a), p. 6) and rates `α* ≥ 0` off the diagonal; Kolmogorov `dθ^i/dt = Σ_j θ^j α*_i(Δ_j u, θ, j)`. Stationary solutions are of ergodic type only (Definition 3, p. 15); no discount appears. Uniqueness: Theorem 2 (p. 12) and Theorem 3(b) (p. 15), under Assumptions 1–3 and contractivity.

**Ferreira–Gomes–Üçer** (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Problem `prob.smfg`: `−u − H(x,Du,m) + V(x) = 0`, `m − div(m D_pH) − 1 = 0` on `T^d`; the `−u` term is "a strictly positive discount rate". The Lasry–Lions monotonicity is a standing assumption. The paper states: "our Banach-space methods are used only to establish existence; uniqueness requires a separate analysis and is not pursued here."

So no source prints this theorem. The setting it combines is: the finite-state Hamiltonian and Markov rates of GMS, and the discounted stationary system of FGU with discount `β` and inflow distribution `m₀` (in FGU `β = 1`, `m₀ = 1`).

## Comparison

**Source against note.** The note says what each source does and does not contain, accurately, and calls itself a project lemma; the front matter has the tag.

**Note against Lean.** `IsStationaryDiscountedMFGSolution β H Q F m₀ u m` unfolds to `m ∈ ProbSimplex ι`, `β u_i + H_i(Δ_i u) = F_i(m)` and `β (m_i − m₀_i) = Σ_j m_j Q_{ji}(Δ_j u)`. Under the dictionary `H ↔ −h̃` (convex), `Q ↔ α*`, `F ↔ V`/`f`, this is the finite-state counterpart of FGU's system: `u + H = V` and `m − 1 = div(m D_pH) ↔ m Q` with `Q = −D_pH`, as `hConvex` makes `−Q_j(p)` a subgradient of `H_j`. The signs are coherent with the Lasry–Lions argument (checked in the sketch). The Lean hypotheses and conclusion match the note's bullets one for one.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `ι`, `[Fintype ι]` | standing | GMS's finite state set. |
| `β : ℝ`, `hβ : 0 < β` | source | FGU's strictly positive discount rate (there `β = 1`); `β > 0` is used for uniqueness of `u`. |
| `H : ι → (ι → ℝ) → ℝ` | source | The finite-state Hamiltonian `−h̃` of GMS's separated form. |
| `Q : ι → (ι → ℝ) → ι → ℝ` | source | GMS's rates `α*`. |
| `F : (ι → ℝ) → ι → ℝ` | source | The coupling (`f` in GMS, `V` with `m`-dependence in FGU). |
| `m₀ : ι → ℝ` | source | The inflow distribution (the `1` in FGU's `m − div(·) − 1 = 0`). |
| `u₁ m₁ u₂ m₂ : ι → ℝ` | source | The two solutions compared. |
| `hSol₁`, `hSol₂` | source | The discounted system above, with `m ∈ Δ(ι)`. |
| `hMarkov` | source | GMS: `α* ≥ 0` off the diagonal, rows summing to zero (generator (9)). |
| `hConvex` | source | GMS (7) for `h = −H`, with `Q_jj = −Σ_{i≠j} Q_ji`. |
| `hMono` | source | Strict Lasry–Lions monotonicity, FGU's standing assumption (from Lasry–Lions) and GPV (1.22). |

**Proof sketch, which I checked.** Put `w = u₁ − u₂`, `p_{k,j} = Δ_j u_k`, `B(q,p) = H(q) − H(p) + Q(p)·(q − p) ≥ 0`. Zero row sums give `Σ_i w_i Σ_j m_{k,j} Q_{ji}(p_{k,j}) = Σ_j m_{k,j} Q_j(p_{k,j})·(p_{1,j} − p_{2,j})`. Pairing the difference of the Kolmogorov equations with `w` (the `m₀` terms cancel) and the difference of the HJ equations with `m₁ − m₂`, and equating the two expressions for `β Σ_i w_i(m₁ − m₂)_i`, gives
`Σ_i (F_i(m₁) − F_i(m₂))(m₁ − m₂)_i = −Σ_j m_{1,j} B(p_{2,j}, p_{1,j}) − Σ_j m_{2,j} B(p_{1,j}, p_{2,j}) ≤ 0`,
using `m_k ≥ 0`. Strict monotonicity on the simplex gives `m₁ = m₂`. Then `β w_i = −(H_i(Δ_i u₁) − H_i(Δ_i u₂)) ≤ Q_i(Δ_i u₂)·(Δ_i w)`; at `i₀` maximizing `w`, `Δ_{i₀} w ≤ 0` and off-diagonal `Q ≥ 0` give `β w_{i₀} ≤ 0`, so `w ≤ 0`; symmetry gives `u₁ = u₂`. Off-diagonal nonnegativity is used exactly here, as the Fidelity section says.

**Vacuity and junk values.** No derivative, integral or division. The hypotheses are satisfiable (the note's example: `β = 1`, `H = 0`, `Q = 0`, `F = id`, `m = m₀ ∈ Δ`, `u = m₀`). The solution predicate forces `Σ m₀ = 1` (sum the Kolmogorov equation), which is consistent with `m₀` being a distribution.

**Definitions.** All concrete predicates from `lean/MFG/Spec/FiniteState/Basic.lean`; no choice or junk values.

**Constants and witnesses.** None.

**Coherence warnings.** `mfg.py coherence` prints none for this note.

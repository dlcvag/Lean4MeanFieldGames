# Fidelity Audit: `ABGU-Theorem-Linking-Potential-To-MFP`

Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Lemma 2.4 (`Linking Lemma`), part 1 (lines 494–507; proof lines 512–572).

- Standing setting (Problem 1, line 281): time horizon $T > 0$, open rectangle $\Omega = (0, T) \times (0, 1)$, Hamiltonian $H$ (with $D_p H$), initial and terminal densities $m_0, m_T$.
- Hypotheses:
  - Assumption 1 (`assump:H`) and Assumption 2 (`assump:positivity`);
  - $\varphi \in \mathcal{C}^2(\bar\Omega)$ a classical solution to Problem 2 (`associated problem`) with $\varphi_x > 0$ on $\bar\Omega$.
- Conclusion: the reconstructed pair $(u_\varphi, \varphi_x)$ defined by `solutions` (lines 501–504) is a classical solution to Problem 1 (`main problem`).

## Binder and hypothesis table

Declaration audited: `RankingMFPChallenge.Theorems.linking_potential_to_mfp` (challenge `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`, lines 271–275).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(T : ℝ)` | standing | Time horizon defining $\Omega = (0, T) \times (0, 1)$ (Problem 1, line 281). |
| `(hT : 0 < T)` | standing | Positivity of the time horizon $T > 0$ (Problem 1, line 281). |
| `(H : ℝ → ℝ → ℝ)` | source | Hamiltonian $H(x, p)$. |
| `(DpH : ℝ → ℝ → ℝ)` | source | Momentum derivative $D_p H(x, p)$, tied to $H$ by `hH`. |
| `(m₀ : ℝ → ℝ)` | source | Initial density $m_0$. |
| `(mT : ℝ → ℝ)` | source | Terminal density $m_T$. |
| `hH.contDiffOn_H : ContDiffOn ℝ 1 (Function.uncurry H) (Icc 0 1 ×ˢ univ)` | source | Assumption 1: $H \in \mathcal{C}^1([0, 1] \times \mathbb{R})$. |
| `hH.hasDerivAt_p : ∀ x ∈ Icc 0 1, ∀ p, HasDerivAt (fun q => H x q) (DpH x p) p` | source | Assumption 1: `DpH` is $\partial_p H$ on $[0, 1] \times \mathbb{R}$. |
| `hH.contDiffOn_DpH : ContDiffOn ℝ 1 (Function.uncurry DpH) (Icc 0 1 ×ˢ univ)` | source | Assumption 1: $D_p H \in \mathcal{C}^1([0, 1] \times \mathbb{R})$. |
| `hH.superlinear : ∀ x ∈ Icc 0 1, Tendsto (fun p => H x p / abs p) (cocompact ℝ) atTop` | source | Assumption 1: pointwise superlinearity of $H(x, \cdot)$. |
| `hH.DppH_pos : ∀ x ∈ Icc 0 1, ∀ p, 0 < deriv (fun q => DpH x q) p` | source | Assumption 1: $D_{pp} H(x, p) > 0$. |
| `hdata.contDiffOn_initial : ContDiffOn ℝ 1 m₀ (Icc 0 1)` | source | Assumption 2: $m_0 \in \mathcal{C}^1([0, 1])$. |
| `hdata.contDiffOn_terminal : ContDiffOn ℝ 1 mT (Icc 0 1)` | source | Assumption 2: $m_T \in \mathcal{C}^1([0, 1])$. |
| `hdata.initial_pos : ∀ x ∈ Icc 0 1, 0 < m₀ x` | source | Assumption 2: $m_0 > 0$ on $[0, 1]$. |
| `hdata.terminal_pos : ∀ x ∈ Icc 0 1, 0 < mT x` | source | Assumption 2: $m_T > 0$ on $[0, 1]$. |
| `hdata.initial_mass : ∫ x in 0..1, m₀ x = 1` | source | Assumption 2: $\int_0^1 m_0 = 1$. |
| `hdata.terminal_mass : ∫ x in 0..1, mT x = 1` | source | Assumption 2: $\int_0^1 m_T = 1$. |
| `(φ : SpaceTime → ℝ)` | source | Classical solution potential $\varphi$ of Problem 2. |
| `hφ.contDiffOn : ContDiffOn ℝ 2 φ (closedRect T)` | source | Lemma 2.4(i): $\varphi \in \mathcal{C}^2(\bar\Omega)$. |
| `hφ.partialX_pos : ∀ z ∈ closedRect T, 0 < partialX T φ z` | source | Lemma 2.4(i): $\varphi_x > 0$ on $\bar\Omega$ (used at $x = 0$ in line 503). |
| `hφ.equation` | source | Problem 2: associated PDE $(F_j)_t - (F_m)_x - \varphi_x = 0$ in $\Omega$ with derivative witnesses. |
| `hφ.boundary : ∀ z ∈ boundaryRect T, φ z = phi0 T m₀ mT z` | source | Problem 2: Dirichlet boundary condition $\varphi = \varphi^0$ on $\partial\Omega$. |

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Constants and witnesses:** None (explicitly constructs `(reconstructU T H φ, partialX T φ)` and asserts `IsClassicalMFP`).
- **Vacuity and junk values:** Non-vacuous: the stationary example (`T = 1`, `exampleH`, `DpH x p = p`, `exampleDensity`, `φ(t, x) = (8 - 3x)x/5`) satisfies all hypotheses. Under `0 < T`, `hH`, `hdata`, and `hφ`, all derivatives, divisions, and integrals in `reconstructU`, `partialX`, and `IsClassicalMFP` are honest.
- **Target strength:** States the full forward direction of the Linking Lemma (Lemma 2.4(i)) without weakening.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Linking-Potential-To-MFP.md` matches the Lean signature in `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean` verbatim.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Theorem-Linking-Potential-To-MFP`.

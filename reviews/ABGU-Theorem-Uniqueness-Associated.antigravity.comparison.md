# Fidelity Audit: `ABGU-Theorem-Uniqueness-Associated`

Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Theorem 1.2 (`uniq. assoc. prob.`, lines 358–360; proof lines 631–659).

- Standing setting (Problem 1, line 281): time horizon $T > 0$, open rectangle $\Omega = (0, T) \times (0, 1)$, Hamiltonian $H$ (with $D_p H$), initial and terminal densities $m_0, m_T$.
- Hypotheses:
  - Assumption 1 (`assump:H`) and Assumption 2 (`assump:positivity`);
  - Two classical solutions $\varphi_1, \varphi_2$ of Problem 2 (`associated problem`) with $(\varphi_i)_x > 0$ on $\bar\Omega$.
- Conclusion: $\varphi_1 = \varphi_2$ on $\bar\Omega$.

## Binder and hypothesis table

Declaration audited: `RankingMFPChallenge.Theorems.uniqueness_associated` (challenge `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`, lines 250–255).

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
| `(φ₁ φ₂ : SpaceTime → ℝ)` | source | Two candidate classical solutions of Problem 2. |
| `h₁.contDiffOn`, `h₂.contDiffOn` | source | $\varphi_1, \varphi_2 \in \mathcal{C}^2(\bar\Omega)$. |
| `h₁.partialX_pos`, `h₂.partialX_pos` | source | Theorem 1.2: $(\varphi_1)_x > 0$ and $(\varphi_2)_x > 0$ on $\bar\Omega$. |
| `h₁.equation`, `h₂.equation` | source | Problem 2: associated PDE in $\Omega$ with explicit derivative witnesses. |
| `h₁.boundary`, `h₂.boundary` | source | Problem 2: Dirichlet boundary condition $\varphi_i = \varphi^0$ on $\partial\Omega$. |

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Constants and witnesses:** None (pure uniqueness assertion `Set.EqOn φ₁ φ₂ (closedRect T)`).
- **Vacuity and junk values:** Non-vacuous: the stationary example (`T = 1`, `exampleH`, `DpH x p = p`, `exampleDensity`, `φ₁ = φ₂ = (8 - 3x)x/5`) satisfies all hypotheses. Under `0 < T`, `hH`, `hdata`, `h₁`, `h₂`, all derivatives, divisions, and integrals are honest.
- **Target strength:** States the full uniqueness theorem (Theorem 1.2) without weakening.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Uniqueness-Associated.md` matches the Lean signature in `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean` verbatim.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Theorem-Uniqueness-Associated`.

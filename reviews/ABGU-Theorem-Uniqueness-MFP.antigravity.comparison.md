# Fidelity Audit: `ABGU-Theorem-Uniqueness-MFP`

Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Corollary 1.3 (`uniq. main prob.`, lines 362–364; proof lines 661–663).

- Standing setting (Problem 1, line 281): time horizon $T > 0$, open rectangle $\Omega = (0, T) \times (0, 1)$, Hamiltonian $H$ (with $D_p H$), initial and terminal densities $m_0, m_T$.
- Hypotheses:
  - Assumption 1 (`assump:H`) and Assumption 2 (`assump:positivity`);
  - Two classical solutions $(u_1, m_1)$ and $(u_2, m_2)$ of Problem 1 (`main problem`);
  - Strict positivity $m_1 > 0$ and $m_2 > 0$ on $\bar\Omega$ (as used in the proof reducing to Lemma 2.4(ii) and Theorem 1.2).
- Conclusion: $m_1 = m_2$ on $\bar\Omega$, and there exists a single constant $c \in \mathbb{R}$ (independent of $z \in \bar\Omega$, depending on $u_1, u_2$) such that $u_1(z) = u_2(z) + c$ for all $z \in \bar\Omega$.

## Binder and hypothesis table

Declaration audited: `RankingMFPChallenge.Theorems.uniqueness_mfp` (challenge `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`, lines 260–266).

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
| `(u₁ m₁ u₂ m₂ : SpaceTime → ℝ)` | source | Two candidate classical solution pairs of Problem 1. |
| `h₁.contDiffOn_u`, `h₂.contDiffOn_u` | source | $u_1, u_2 \in \mathcal{C}^2(\bar\Omega)$. |
| `h₁.contDiffOn_m`, `h₂.contDiffOn_m` | source | $m_1, m_2 \in \mathcal{C}^1(\bar\Omega)$. |
| `h₁.nonneg`, `h₂.nonneg` | source | $m_1, m_2 \ge 0$ on $\bar\Omega$. |
| `h₁.hamilton_jacobi`, `h₂.hamilton_jacobi` | source | Hamilton–Jacobi equation in $\Omega$. |
| `h₁.transport`, `h₂.transport` | source | Transport equation in $\Omega$ with explicit flux-derivative witness. |
| `h₁.initial`, `h₁.terminal`, `h₂.initial`, `h₂.terminal` | source | Initial and terminal planning conditions on $[0, 1]$. |
| `h₁.zero_flux`, `h₂.zero_flux` | source | Zero-flux lateral boundary conditions on $(0, T) \times \{0, 1\}$. |
| `(hpos₁ : ∀ z ∈ closedRect T, 0 < m₁ z)` | source | Corollary 1.3: strict positivity $m_1 > 0$ on $\bar\Omega$ (line 363). |
| `(hpos₂ : ∀ z ∈ closedRect T, 0 < m₂ z)` | source | Corollary 1.3: strict positivity $m_2 > 0$ on $\bar\Omega$ (line 363). |

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Constant dependence:** The additive constant `c : ℝ` is quantified outside `∀ z ∈ closedRect T`, so it is independent of `z` and depends only on the two solutions `u₁, u₂` (in fact `c = u₁ (0, 0) - u₂ (0, 0)`), matching Corollary 1.3 ("up to an additive constant in $u$").
- **Vacuity and junk values:** Non-vacuous: the stationary example (`T = 1`, `exampleH`, `DpH x p = p`, `exampleDensity`, `u₁ = u₂ = 0`, `m₁ = m₂ = exampleDensity`) satisfies all hypotheses. Under `0 < T`, `hH`, `hdata`, `h₁`, `h₂`, `hpos₁`, `hpos₂`, all derivatives, divisions, and integrals are honest.
- **Target strength:** States the full uniqueness corollary (Corollary 1.3) without weakening.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Uniqueness-MFP.md` matches the Lean signature in `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean` verbatim.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Theorem-Uniqueness-MFP`.

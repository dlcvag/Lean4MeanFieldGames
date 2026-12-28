# Fidelity Audit: `ABGU-Theorem-Linking-MFP-To-Potential`

Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Lemma 2.4 (`Linking Lemma`), part 2 (lines 494–496, 509; proof lines 574–626).

- Standing setting (Problem 1, line 281): time horizon $T > 0$, open rectangle $\Omega = (0, T) \times (0, 1)$, Hamiltonian $H$ (with $D_p H$), initial and terminal densities $m_0, m_T$.
- Hypotheses:
  - Assumption 1 (`assump:H`) and Assumption 2 (`assump:positivity`);
  - $(u, m) \in \mathcal{C}^2(\bar\Omega) \times \mathcal{C}^1(\bar\Omega)$ a classical solution to Problem 1 (`main problem`);
  - $m > 0$ on $\bar\Omega$ (used in line 600 where $F_m(0, -\varphi_t(s, 0), \varphi_x(s, 0))$ is evaluated at $x = 0$ with $\varphi_x = m$);
  - Normalization $u(0, 0) = 0$.
- Conclusion: there exists a potential $\varphi$ (depending on $T, H, m_0, m_T, u, m$) that is a classical solution to Problem 2 (`associated problem`, with $\varphi_x > 0$ on $\bar\Omega$) and satisfies the reconstruction relations (`solutions`, lines 501–504): $m = \varphi_x$ and $u = u_\varphi$ on $\bar\Omega$.

## Binder and hypothesis table

Declaration audited: `RankingMFPChallenge.Theorems.linking_mfp_to_potential` (challenge `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`, lines 280–287).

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
| `(u m : SpaceTime → ℝ)` | source | Classical solution pair $(u, m)$ of Problem 1. |
| `h.contDiffOn_u : ContDiffOn ℝ 2 u (closedRect T)` | source | Lemma 2.4(ii): $u \in \mathcal{C}^2(\bar\Omega)$. |
| `h.contDiffOn_m : ContDiffOn ℝ 1 m (closedRect T)` | source | Lemma 2.4(ii): $m \in \mathcal{C}^1(\bar\Omega)$. |
| `h.nonneg : ∀ z ∈ closedRect T, 0 ≤ m z` | source | Problem 1: $m \ge 0$ on $\bar\Omega$. |
| `h.hamilton_jacobi` | source | Problem 1: Hamilton–Jacobi equation in $\Omega$. |
| `h.transport` | source | Problem 1: transport equation in $\Omega$ with explicit flux-derivative witness. |
| `h.initial`, `h.terminal` | source | Problem 1: initial and terminal planning conditions on $[0, 1]$. |
| `h.zero_flux` | source | Problem 1: zero-flux lateral boundary conditions on $(0, T) \times \{0, 1\}$. |
| `(hpos : ∀ z ∈ closedRect T, 0 < m z)` | source | Lemma 2.4(ii): strict positivity $m > 0$ on $\bar\Omega$ (line 509, used at $x = 0$ in line 600). |
| `(hnorm : u (0, 0) = 0)` | source | Lemma 2.4(ii): normalization $u(0, 0) = 0$ (line 509). |

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Witness dependence:** The existential witness `φ : SpaceTime → ℝ` may depend on `T, H, m₀, mT, u, m`, matching Lemma 2.4(ii).
- **Vacuity and junk values:** Non-vacuous: the stationary example (`T = 1`, `exampleH`, `DpH x p = p`, `exampleDensity`, `u = 0`, `m(t, x) = exampleDensity x`) satisfies all hypotheses with witness `φ(t, x) = (8 - 3x)x / 5`. Under `0 < T`, `hH`, `hdata`, and `hpos`, all derivatives, divisions, and integrals are honest.
- **Target strength:** States the full converse direction of the Linking Lemma (Lemma 2.4(ii)) without weakening.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Linking-MFP-To-Potential.md` matches the Lean signature in `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean` verbatim.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Theorem-Linking-MFP-To-Potential`.

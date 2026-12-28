# Fidelity Audit: `ABGU-Theorem-Existence-Weak`

Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Theorem 1.6 (`Existence theorem`, lines 400–402).

- Standing setting (Problem 1, line 281): time horizon $T > 0$, open rectangle $\Omega = (0, T) \times (0, 1)$, autonomous Hamiltonian $H : [0, 1] \times \mathbb{R} \to \mathbb{R}$ with momentum derivative $D_p H$, initial and terminal densities $m_0, m_T : [0, 1] \to \mathbb{R}^+$.
- Hypotheses:
  - Assumption 1 (`assump:H`, lines 412–421): $H, D_p H \in \mathcal{C}^1([0, 1] \times \mathbb{R})$, pointwise superlinearity $\lim_{|p| \to \infty} H(x, p)/|p| = +\infty$, and $D_{pp} H(x, p) > 0$.
  - Assumption 2 (`assump:positivity`, lines 465–467): $m_0, m_T \in \mathcal{C}^1([0, 1])$, strictly positive on $[0, 1]$, with integral $1$.
  - Assumption 3 (`assump:L-growth`, lines 959–965): $\exists c > 0, l > 1$, $|D_v L(x, v)| \le c |v|^{l - 1} + c$ on $[0, 1] \times \mathbb{R}$.
  - Assumption 4 (`assump:low_bnd_L`, lines 972–978): $\exists c > 0, \kappa > 1$, $L(x, v) \ge |v|^\kappa / c - c$ on $[0, 1] \times \mathbb{R}$.
- Conclusion: there exists $\varphi$ (depending on $T, H, m_0, m_T$) that is a weak solution to Problem 2 in the sense of Definition 1.4 (`def:weak_solution`).

## Binder and hypothesis table

Declaration audited: `RankingMFPChallenge.Theorems.existence_weak` (challenge `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`, lines 301–305).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(T : ℝ)` | standing | Time horizon defining $\Omega = (0, T) \times (0, 1)$ (Problem 1, line 281). |
| `(hT : 0 < T)` | standing | Positivity of the time horizon $T > 0$ (Problem 1, line 281). |
| `(H : ℝ → ℝ → ℝ)` | source | Hamiltonian $H(x, p)$ of Problem 1 / Theorem 1.6. |
| `(DpH : ℝ → ℝ → ℝ)` | source | Momentum partial derivative $D_p H(x, p)$ tied to $H$ by `hH`. |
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
| `hgrowth.c : ℝ`, `hgrowth.l : ℝ` | source | Assumption 3: growth constants $c, l$. |
| `hgrowth.c_pos : 0 < hgrowth.c` | source | Assumption 3: $c > 0$. |
| `hgrowth.one_lt_l : 1 < hgrowth.l` | source | Assumption 3: $l > 1$. |
| `hgrowth.bound : ∀ x ∈ Icc 0 1, ∀ v, abs (DvL H x v) ≤ c * (abs v) ^ (l - 1) + c` | source | Assumption 3: polynomial growth bound on $D_v L$. |
| `hlower.c : ℝ`, `hlower.κ : ℝ` | source | Assumption 4: lower-bound constants $c, \kappa$. |
| `hlower.c_pos : 0 < hlower.c` | source | Assumption 4: $c > 0$. |
| `hlower.one_lt_κ : 1 < hlower.κ` | source | Assumption 4: $\kappa > 1$. |
| `hlower.bound : ∀ x ∈ Icc 0 1, ∀ v, (abs v) ^ κ / c - c ≤ lagrangian H x v` | source | Assumption 4: coercivity lower bound on $L$. |

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Witness dependence:** The existential witness `φ : SpaceTime → ℝ` may depend on `T, H, m₀, mT` (and the assumption data), matching Theorem 1.6.
- **Vacuity and junk values:** Non-vacuous: `T = 1`, `exampleH`, `DpH x p = p`, and `exampleDensity` satisfy all four assumptions (`HypothesisLGrowth` with `c = 1, l = 2`; `HypothesisLLowerBound` with `c = 2, κ = 2`). Under `0 < T`, `hH`, and `hdata`, all integrals, divisions, and derivatives in `IsWeakSolution` are honest (no junk values).
- **Target strength:** States the full main existence theorem (Theorem 1.6) without weakening.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Existence-Weak.md` matches the Lean signature in `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean` verbatim.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Theorem-Existence-Weak`.

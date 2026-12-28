# Fidelity Audit: `ABGU-Classical-Solution`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Problem 1 (`main problem`, lines 281–300), together with the classical regularity $(u, m) \in \mathcal{C}^2(\bar\Omega) \times \mathcal{C}^1(\bar\Omega)$ specified in Lemma 2.4 (`Linking Lemma`, lines 509, 551, 574).

- Standing setting (lines 281–283): time horizon $T > 0$, domain $\Omega := (0, T) \times (0, 1)$ with closure $\bar\Omega = [0, T] \times [0, 1]$, Hamiltonian $H : [0, 1] \times \mathbb{R} \to \mathbb{R}$ and its momentum derivative $D_p H : [0, 1] \times \mathbb{R} \to \mathbb{R}$, initial and terminal densities $m_0, m_T : [0, 1] \to \mathbb{R}^+$.
- Regularity: $(u, m) \in \mathcal{C}^2(\bar\Omega) \times \mathcal{C}^1(\bar\Omega)$ (Lemma 2.4, lines 509, 551, 574).
- Nonnegativity: $m \ge 0$ on $\bar\Omega$ (line 292).
- PDE system (`prob MFP`, lines 287–290) in $\Omega = (0, T) \times (0, 1)$:
  - Hamilton–Jacobi equation: $-u_t(t, x) + H(x, u_x(t, x)) = \int_0^x m(t, y)\,dy$.
  - Transport equation: $m_t(t, x) - (m D_p H(x, u_x))_x(t, x) = 0$, with the spatial derivative of the flux existing.
- Boundary conditions (`boundary MFP`, lines 294–298):
  - $m(0, x) = m_0(x)$ and $m(T, x) = m_T(x)$ for all $x \in [0, 1]$.
  - Zero flux: $-m(t, x) D_p H(x, u_x(t, x)) = 0$ (equivalently $m(t, x) D_p H(x, u_x(t, x)) = 0$) on $(0, T) \times \{0, 1\}$.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.IsClassicalMFP`, `RankingMFPChallenge.IsClassicalMFP.mk` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `T : ℝ` | standing | Time horizon defining $\Omega = (0, T) \times (0, 1)$ from Problem 1 (theorems supply $0 < T$). |
| `H : ℝ → ℝ → ℝ` | source | Hamiltonian $H(x, p)$ from Problem 1. |
| `DpH : ℝ → ℝ → ℝ` | source | Momentum derivative $D_p H(x, p)$ appearing in the transport equation and zero-flux condition (tied to $H$ by Assumption 1 in theorems). |
| `m₀ : ℝ → ℝ` | source | Initial density $m_0$ from Problem 1. |
| `mT : ℝ → ℝ` | source | Terminal density $m_T$ from Problem 1. |
| `u : SpaceTime → ℝ` | source | Value function $u(t, x)$ from Problem 1 (`SpaceTime := ℝ × ℝ`). |
| `m : SpaceTime → ℝ` | source | Population density $m(t, x)$ from Problem 1. |
| `contDiffOn_u : ContDiffOn ℝ 2 u (closedRect T)` | source | Classical regularity $u \in \mathcal{C}^2(\bar\Omega)$ from Lemma 2.4 (lines 509, 551). |
| `contDiffOn_m : ContDiffOn ℝ 1 m (closedRect T)` | source | Classical regularity $m \in \mathcal{C}^1(\bar\Omega)$ from Lemma 2.4 (lines 509, 551). |
| `nonneg : ∀ z ∈ closedRect T, 0 ≤ m z` | source | Nonnegativity $m \ge 0$ from Problem 1 (line 292). |
| `hamilton_jacobi : ∀ z ∈ openRect T, -(partialT T u z) + H z.2 (partialX T u z) = ∫ y in (0 : ℝ)..z.2, m (z.1, y)` | source | Hamilton–Jacobi equation in $\Omega$ (`prob MFP`, line 287). |
| `transport : ∀ z ∈ openRect T, ∃ b : ℝ, HasDerivAt (fun y => m (z.1, y) * DpH y (partialX T u (z.1, y))) b z.2 ∧ partialT T m z - b = 0` | source | Transport equation in $\Omega$ (`prob MFP`, line 288), with explicit `HasDerivAt` witness `b` preventing junk `deriv = 0`. |
| `initial : ∀ x ∈ Icc (0 : ℝ) 1, m (0, x) = m₀ x` | source | Initial planning condition $m(0, x) = m_0(x)$ on $[0, 1]$ (`boundary MFP`, line 295). |
| `terminal : ∀ x ∈ Icc (0 : ℝ) 1, m (T, x) = mT x` | source | Terminal planning condition $m(T, x) = m_T(x)$ on $[0, 1]$ (`boundary MFP`, line 296). |
| `zero_flux : ∀ t ∈ Ioo (0 : ℝ) T, m (t, 0) * DpH 0 (partialX T u (t, 0)) = 0 ∧ m (t, 1) * DpH 1 (partialX T u (t, 1)) = 0` | source | Lateral zero-flux condition on $(0, T) \times \{0, 1\}$ (`boundary MFP`, line 297; sign dropped as $-a = 0 \iff a = 0$). |

## Definition verdicts

- **Body:** PASS. All eight fields match Problem 1 (`main problem`, lines 282–299) with the classical regularity of Lemma 2.4 (`C²(Ω̄) × C¹(Ω̄)`). The transport equation explicitly witnesses the $x$-derivative of the flux via `HasDerivAt`, and the zero-flux condition matches `boundary MFP` on $(0, T) \times \{0, 1\}$.
- **Carrier / type:** PASS. `u, m : ℝ × ℝ → ℝ` on `closedRect T = Icc 0 T ×ˢ Icc 0 1` is standard. Passing `DpH` as a parameter avoids taking `deriv` inside the definition (it is constrained to be $\partial_p H$ by `HypothesisH` in every theorem).
- **Well-definedness / independence of representatives:** PASS. Every clause accesses `u` and `m` only on `closedRect T` (for `z ∈ openRect T`, nearby `(z.1, y)` stays in `openRect T ⊆ closedRect T`; for `zero_flux`, `(t, 0)` and `(t, 1)` lie in `closedRect T`), `m₀` and `mT` only on `[0, 1]`, `H` only on `(0, 1) × ℝ`, and `DpH` only on `[0, 1] × ℝ`.
- **Characterization vs. consistency:** PASS. The structure exactly characterizes classical solutions of Problem 1 as defined in `main.tex`. Positivity $m > 0$ is kept out of the definition (matching Problem 1's $m \ge 0$) and added by theorems that require it.
- **Vacuity, junk values, and arbitrary choices:** PASS. Because `m` is `ContDiffOn ℝ 1` on `closedRect T`, `y ↦ m (z.1, y)` is continuous on `[0, z.2]`, so the integral in `hamilton_jacobi` is honest and cannot fall back to junk `0`. Requiring `HasDerivAt` in `transport` prevents junk `deriv = 0`. Non-vacuous: for $H(x, p) = p^2/2 + x$, $D_p H(x, p) = p$, $m_0 = m_T = 1$, the pair $u(t, x) = 0, m(t, x) = 1$ satisfies all eight fields for any $T > 0$. No `Classical.choose` or arbitrary choice is used.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Classical-Solution.md` accurately matches both Problem 1 in `main.tex` and `RankingMFPChallenge.IsClassicalMFP`.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Classical-Solution`.

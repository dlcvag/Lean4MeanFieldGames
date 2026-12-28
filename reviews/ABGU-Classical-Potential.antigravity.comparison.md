# Fidelity Audit: `ABGU-Classical-Potential`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Problem 2 (`associated problem`, lines 334–343), together with the classical regularity and strict positivity $\varphi_x > 0$ used in Theorem 1.2 (`uniq. assoc. prob.`, lines 358–360) and Lemma 2.4 (`Linking Lemma`, lines 494–511).

- Standing setting (Problem 1, lines 281–283): time horizon $T > 0$, open rectangle $\Omega = (0, T) \times (0, 1)$ with closure $\bar\Omega = [0, T] \times [0, 1]$ and boundary $\partial\Omega$, Hamiltonian $H : [0, 1] \times \mathbb{R} \to \mathbb{R}$, boundary densities $m_0, m_T : [0, 1] \to \mathbb{R}^+$, reference potential $\varphi^0$ (line 320), and perspective derivatives $F_j, F_m$ (Remark 2.1, line 442).
- Regularity: $\varphi \in \mathcal{C}^2(\bar\Omega)$ (Lemma 2.4 part 1, line 497, and derived in part 2, line 586).
- Positivity: Problem 2 states $\varphi_x \ge 0$, while Theorem 1.2 (line 359) and Lemma 2.4 (line 497) specifically treat classical solutions with $\varphi_x > 0$. Because Lemma 2.4 evaluates $F_m(0, -\varphi_t(s, 0), \varphi_x(s, 0))$ on the boundary $x = 0$ (line 503) and Remark 2.1 requires $m > 0$ for $F_j, F_m \in C^1([0, 1] \times \mathbb{R} \times \mathbb{R}^+)$, $\varphi_x > 0$ holds on $\bar\Omega$.
- PDE (`assoc prob`, line 337; restated at line 634): $(F_j(x, -\varphi_t, \varphi_x))_t - (F_m(x, -\varphi_t, \varphi_x))_x - \varphi_x = 0$ at every $(t, x) \in \Omega$, with the relevant partial derivatives existing.
- Boundary condition (`boundary assoc`, line 341): $\varphi = \varphi^0$ on $\partial\Omega$.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.IsClassicalPotential`, `RankingMFPChallenge.IsClassicalPotential.mk` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `T : ℝ` | standing | Time horizon defining $\Omega = (0, T) \times (0, 1)$ from Problem 1 (theorems supply $0 < T$). |
| `H : ℝ → ℝ → ℝ` | source | Hamiltonian $H(x, p)$ from Problem 1 / Problem 2 (total function on $\mathbb{R} \times \mathbb{R}$). |
| `m₀ : ℝ → ℝ` | source | Initial density $m_0$ entering $\varphi^0$ in Problem 2. |
| `mT : ℝ → ℝ` | source | Terminal density $m_T$ entering $\varphi^0$ in Problem 2. |
| `φ : SpaceTime → ℝ` | source | Unknown potential function $\varphi(t, x)$ of Problem 2 (`SpaceTime := ℝ × ℝ`). |
| `contDiffOn : ContDiffOn ℝ 2 φ (closedRect T)` | source | Classical regularity $\varphi \in \mathcal{C}^2(\bar\Omega)$ from Lemma 2.4 (line 497). |
| `partialX_pos : ∀ z ∈ closedRect T, 0 < partialX T φ z` | source | Strict positivity $\varphi_x > 0$ on $\bar\Omega$ from Theorem 1.2 (line 359) and Lemma 2.4 (lines 497, 503). |
| `equation : ∀ z ∈ openRect T, ∃ a b : ℝ, HasDerivAt (fun s => FjAlong T H φ (s, z.2)) a z.1 ∧ HasDerivAt (fun y => FmAlong T H φ (z.1, y)) b z.2 ∧ a - b - partialX T φ z = 0` | source | PDE $(F_j(x, -\varphi_t, \varphi_x))_t - (F_m(x, -\varphi_t, \varphi_x))_x - \varphi_x = 0$ in $\Omega$ (`assoc prob`, line 337), with explicit derivative witnesses $a, b$ preventing junk `deriv = 0`. |
| `boundary : ∀ z ∈ boundaryRect T, φ z = phi0 T m₀ mT z` | source | Dirichlet boundary condition $\varphi = \varphi^0$ on $\partial\Omega$ (`boundary assoc`, line 341). |

## Definition verdicts

- **Body:** PASS. All four fields faithfully encode the classical solution concept of Problem 2 with $\varphi_x > 0$: $\mathcal{C}^2(\bar\Omega)$ regularity, $\varphi_x > 0$ on $\bar\Omega$, the PDE $(F_j)_t - (F_m)_x - \varphi_x = 0$ on $\Omega$ with explicit `HasDerivAt` witnesses, and $\varphi = \varphi^0$ on $\partial\Omega$. The signs in `FjAlong` (`-partialT T φ z`, `partialX T φ z`), `FmAlong`, and `a - b - partialX T φ z = 0` match equation `assoc prob` (line 337) and line 634.
- **Carrier / type:** PASS. `φ : ℝ × ℝ → ℝ` with `SpaceTime := ℝ × ℝ` and `closedRect T = Icc 0 T ×ˢ Icc 0 1` is standard. `T : ℝ` is unconstrained in the structure itself (intended to be used with `0 < T`, supplied by downstream theorems).
- **Well-definedness / independence of representatives:** PASS. Every clause queries `φ` only on `closedRect T` (for `z ∈ openRect T`, small perturbations `(s, z.2)` and `(z.1, y)` remain inside `openRect T ⊆ closedRect T`), `m₀` and `mT` only on `[0, 1]` via `phi0`, and `H` only on `(0, 1) × ℝ`. Two functions agreeing on these respective domains have identical truth values.
- **Characterization vs. consistency:** PASS. The structure characterizes classical solutions of Problem 2 with $\varphi_x > 0$ on $\bar\Omega$ as used in Theorem 1.2 and Lemma 2.4. Note that Problem 2 itself writes $\varphi_x \ge 0$, while the note and docstring explicitly scope this predicate to the $\varphi_x > 0$ classical regime (and flag for the author whether $\varphi_x > 0$ on the closed rectangle matches intent).
- **Vacuity, junk values, and arbitrary choices:** PASS. Requiring `HasDerivAt` witnesses `a` and `b` prevents `deriv` from returning `0` on non-differentiable compositions; requiring `0 < partialX T φ z` on `closedRect T` prevents division by `0` in `Fj` and `Fm`. Non-vacuous: for $H(x, p) = p^2/2 + x$ and $m_0 = m_T = 1$, $\varphi(t, x) = x$ satisfies all four fields for any $T > 0$. No `Classical.choose` is introduced directly by this structure (the underlying `DvL` and `lagrangian` are audited under `ABGU-Perspective-Function`).

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Classical-Potential.md` accurately states every field of `RankingMFPChallenge.IsClassicalPotential`, explains the inclusion of $\varphi_x > 0$ on $\bar\Omega$ and the explicit derivative witnesses, and transparently flags the closed-rectangle positivity question for the author.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Classical-Potential`.

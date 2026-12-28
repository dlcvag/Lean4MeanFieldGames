# Fidelity Comparison: `Antitone-Convex-Of-Coupled-Monotone`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@gomesExistenceStructureFirstOrder2026` (`literature/papers/GomesUcer2026/main.tex`, Assumption `onH.monotone`, lines 539–549, and Remark `rmk:cxty`, lines 555–559):

- **Quantifiers and Variables:**
  - Spatial/momentum dimension $d \in \mathbb{N}$.
  - Pointwise Hamiltonian $H : \mathbb{R}^d \times [0, \infty) \to \mathbb{R}$ and momentum gradient $G = D_p H : \mathbb{R}^d \times [0, \infty) \to \mathbb{R}^d$ (at a fixed space-time point $(t,x)$).
- **Hypotheses:**
  - For every $m \ge 0$ and $p \in \mathbb{R}^d$, $q \mapsto H(q,m)$ is differentiable at $p$ with gradient $G(p,m) = D_p H(p,m)$.
  - For every $p \in \mathbb{R}^d$, $m \mapsto H(p,m)$ is continuous on $[0, \infty)$ (Remark `rmk:cxty`, line 558: "The case $m=0$ follows by continuity in $m$").
  - Coupled Lasry–Lions monotonicity (Assumption `onH.monotone`, equation `hmon`, lines 543–548): for all $p_1, p_2 \in \mathbb{R}^d$ and $m_1, m_2 \ge 0$,
    $$\bigl(-H(p_1,m_1) + H(p_2,m_2)\bigr)(m_1 - m_2) + \bigl(m_1 G(p_1,m_1) - m_2 G(p_2,m_2)\bigr) \cdot (p_1 - p_2) \ge 0.$$
- **Conclusions:**
  1. For every $p \in \mathbb{R}^d$, the density map $m \mapsto H(p,m)$ is non-increasing (`AntitoneOn`) on $[0, \infty)$.
  2. For every $m \ge 0$, the momentum map $p \mapsto H(p,m)$ is convex (`ConvexOn ℝ Set.univ`) on $\mathbb{R}^d$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial/momentum dimension $d \in \mathbb{N}$. |
| `(H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)` | `source` | Pointwise Hamiltonian $H(p,m)$ at a fixed space-time point $(t,x)$. |
| `(G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))` | `source` | Explicit momentum gradient $G(p,m) = D_p H(p,m)$, avoiding `gradient` junk values. |
| `(hgrad : ∀ p m, 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p)` | `source` | Differentiability of $p \mapsto H(p,m)$ with gradient $G(p,m)$ for all $m \ge 0$. |
| `(hcont : ∀ p, ContinuousOn (H p) (Set.Ici 0))` | `source` | Continuity of $m \mapsto H(p,m)$ on $[0, \infty)$ (Remark `rmk:cxty`, line 558). |
| `(hmono : ∀ p₁ p₂ m₁ m₂, 0 ≤ m₁ → 0 ≤ m₂ → 0 ≤ (-H p₁ m₁ + H p₂ m₂) * (m₁ - m₂) + inner ℝ (m₁ • G p₁ m₁ - m₂ • G p₂ m₂) (p₁ - p₂))` | `source` | Coupled monotonicity assumption (Assumption `onH.monotone`, equation `hmon`, lines 543–548). |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note accurately states Remark `rmk:cxty` of `@gomesExistenceStructureFirstOrder2026` (`main.tex`, lines 555–559) as a pointwise consequence of Assumption `onH.monotone` (lines 539–549), including the $m = 0$ boundary case via `ContinuousOn (H p) (Set.Ici 0)`.
- **Note vs. Lean / Challenge:** The theorem `MFG.Systems.antitone_convex_of_coupled_monotone` in `Challenges/MFG/Systems/HamiltonianBounds.lean` matches the mathematical statement in the note.
- **Constants and Witnesses:** There are no existential constants or witnesses.
- **Vacuity, Junk Values, and Definitions:**
  - Passing `G` explicitly via `HasGradientAt` avoids any `fderiv` or `gradient` junk value.
  - Although `H` and `G` take `m : ℝ`, every hypothesis (`hgrad`, `hcont`, `hmono`) and both conclusions (`AntitoneOn (H p) (Set.Ici 0)` and `∀ m, 0 ≤ m → ConvexOn ℝ Set.univ (fun p => H p m)`) restrict $m$ to $[0, \infty)$, so values of $H$ and $G$ at negative densities are never used or constrained.
  - Quadratic-in-$p$ and decreasing-in-$m$ Hamiltonians such as $H(p,m) = \frac{1}{2}\|p\|^2 - m$ satisfy all hypotheses, so the statement is non-vacuous.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `antitone_convex_of_coupled_monotone`.

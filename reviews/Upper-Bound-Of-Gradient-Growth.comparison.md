# Fidelity Comparison: `Upper-Bound-Of-Gradient-Growth`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@gomesExistenceStructureFirstOrder2026` (`literature/papers/GomesUcer2026/main.tex`, lines 605–630, equations `eq:alpha.beta`, `eq:assH.upper.simple`, `eq:assH.DpH.upper.simple`, and `res:H.upper.simple`):

- **Quantifiers and Variables:**
  - Spatial/momentum dimension $d \in \mathbb{N}$, growth exponents $\alpha > 1$ and $\beta > 1$, and constant $C > 0$.
  - There exists a positive constant $C' > 0$, depending only on $(\alpha, \beta, C)$, such that for any pointwise Hamiltonian $H : \mathbb{R}^d \times [0, \infty) \to \mathbb{R}$, momentum gradient $G = D_p H : \mathbb{R}^d \times [0, \infty) \to \mathbb{R}^d$, and potential value $V \ge 0$:
- **Hypotheses:**
  - Differentiability: for every $p \in \mathbb{R}^d$ and $m \ge 0$, $q \mapsto H(q,m)$ has gradient $G(p,m)$ at $p$.
  - Zero-momentum upper bound (`eq:assH.upper.simple`, line 614): for all $m \ge 0$,
    $$H(0,m) \le -\frac{m^{\beta-1}}{C} + C V.$$
  - Momentum-gradient growth (`eq:assH.DpH.upper.simple`, line 615): for all $p \in \mathbb{R}^d$ and $m \ge 0$,
    $$\|G(p,m)\| \le C\Bigl(\|p\|^{\alpha-1} + m^{\frac{\alpha-1}{\alpha}(\beta-1)} + V^{\frac{\alpha-1}{\alpha}}\Bigr).$$
- **Conclusion:**
  For all $p \in \mathbb{R}^d$ and $m \ge 0$, the Hamiltonian satisfies (`res:H.upper.simple`, line 628):
  $$H(p,m) \le C'(\|p\|^\alpha + V) - \frac{m^{\beta-1}}{C'}.$$

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial/momentum dimension $d \in \mathbb{N}$. |
| `{α : ℝ}` | `source` | Momentum growth exponent $\alpha$ (`eq:alpha.beta`, line 606). |
| `{β : ℝ}` | `source` | Density growth exponent $\beta$ (`eq:alpha.beta`, line 606). |
| `{C : ℝ}` | `source` | Input structural constant $C > 0$ (Assumption `onH.powergrowth`, line 611). |
| `(hα : 1 < α)` | `source` | Strict superlinear momentum growth $\alpha > 1$ (`eq:alpha.beta`, line 606). |
| `(hβ : 1 < β)` | `source` | Strict superlinear density growth $\beta > 1$ (`eq:alpha.beta`, line 606). |
| `(hC : 0 < C)` | `source` | Positivity of the input constant $C$ (line 527 and line 611). |
| `(H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)` | `source` | Pointwise Hamiltonian $H(p,m)$ at a fixed space-time point $(t,x)$. |
| `(G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))` | `source` | Explicit momentum gradient $G(p,m) = D_p H(p,m)$. |
| `(V : ℝ)` | `source` | Pointwise value $V(t,x)$ of the nonnegative potential. |
| `0 ≤ V` | `source` | Nonnegativity of $V(t,x) \in \mathbb{R}^+_0$ (Assumption `onH.powergrowth`, line 611). |
| `(∀ p m, 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p)` | `source` | Differentiability of $p \mapsto H(p,m)$ with gradient $G(p,m)$ for $m \ge 0$. |
| `(∀ m, 0 ≤ m → H 0 m ≤ -m ^ (β - 1) / C + C * V)` | `source` | Zero-momentum upper bound (`eq:assH.upper.simple`, line 614). |
| `(∀ p m, 0 ≤ m → ‖G p m‖ ≤ C * (‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) + V ^ ((α - 1) / α)))` | `source` | Momentum-gradient growth bound (`eq:assH.DpH.upper.simple`, line 615). |
| `(p : EuclideanSpace ℝ (Fin d))` | `source` | Momentum vector $p \in \mathbb{R}^d$. |
| `(m : ℝ)` | `source` | Density value $m \in \mathbb{R}$. |
| `0 ≤ m` | `source` | Nonnegativity of the density $m \in \mathbb{R}^+_0$ (line 612). |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note accurately states the derived upper bound (`res:H.upper.simple`, lines 626–630 of `literature/papers/GomesUcer2026/main.tex`), with the output constant $C' > 0$ quantified uniformly before $H, G, V, p, m$.
- **Note vs. Lean / Challenge:** The theorem `MFG.Systems.upper_bound_of_gradient_growth` in `Challenges/MFG/Systems/HamiltonianBounds.lean` matches the mathematical statement in the note.
- **Constants and Witnesses:** The existential constant `C' : ℝ` is quantified before `H, G, V, p, m`, so $C'$ depends only on $(d, \alpha, \beta, C)$ and is independent of $(t,x), p, m, H, G, V$, matching the standing constant convention of the source (lines 527–529).
- **Vacuity, Junk Values, and Definitions:**
  - Passing `G` via `HasGradientAt` avoids any `gradient` junk value.
  - Because `0 < C` and `0 < C'` hold, divisions by `C` and `C'` never divide by zero.
  - Because `‖p‖ ≥ 0`, `m ≥ 0`, `V ≥ 0`, `α > 1`, and `β > 1`, all real powers (`‖p‖ ^ (α - 1)`, `m ^ (((α - 1) / α) * (β - 1))`, `V ^ ((α - 1) / α)`, `‖p‖ ^ α`, `m ^ (β - 1)`) have nonnegative bases and strictly positive exponents, avoiding real-power junk.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `upper_bound_of_gradient_growth`.

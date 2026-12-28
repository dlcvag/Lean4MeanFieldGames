Verdict: PASS

Note: `Geodesic-Derivative-Energy-Convexity` (`vault/PDEBase/FokkerPlanck/Geodesic-Derivative-Energy-Convexity.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states it).
Challenge: `Challenges/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean` (`PDEBase.FokkerPlanck.geodesic_iteratedDeriv_sq_convexOn`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states it, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/PDEBase/FokkerPlanck/Geodesic-Derivative-Energy-Convexity.md`:
  - $k \in \mathbb{N}$;
  - $X_0, X_1 : \mathbb{R} \to \mathbb{R}$ are of class $C^k$;
  - $E_k(\tau) = \int_0^1 (\partial_a^k X_\tau(a))^2 \, da$ where $X_\tau = (1 - \tau) X_0 + \tau X_1$.
- Conclusions:
  - $E_k''(\tau) = 2 \int_0^1 (\partial_a^k X_1(a) - \partial_a^k X_0(a))^2 \, da$ for every $\tau \in \mathbb{R}$;
  - $E_k$ is convex on $\mathbb{R}$.
- **Proof sketch:** Since $X_0, X_1 \in C^k(\mathbb{R})$, linearity of `iteratedDeriv k` on $\mathbb{R}$ gives $\partial_a^k X_\tau(a) = (1 - \tau) X_0^{(k)}(a) + \tau X_1^{(k)}(a) = X_0^{(k)}(a) + \tau (X_1^{(k)}(a) - X_0^{(k)}(a))$, where $X_0^{(k)}, X_1^{(k)}$ are continuous on $[0, 1]$. Expanding the square and integrating over $[0, 1]$ shows $E_k(\tau) = A + B \tau + C \tau^2$ where $C = \int_0^1 (X_1^{(k)}(a) - X_0^{(k)}(a))^2 \, da \ge 0$. Hence $E_k$ is a polynomial of degree $\le 2$ on $\mathbb{R}$ with $E_k''(\tau) = 2 C \ge 0$ everywhere and `ConvexOn ℝ Set.univ Ek`.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{k : ℕ}` | ruled (plan.md, section 7, project lemma) | Derivative order $k \in \mathbb{N}$ in `## Statement` |
| `{X₀ X₁ : ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Endpoints $X_0, X_1$ of the linear interpolation |
| `(hX₀ : ContDiff ℝ k X₀)` | ruled (plan.md, section 7, project lemma) | Matches $X_0 \in C^k(\mathbb{R})$ |
| `(hX₁ : ContDiff ℝ k X₁)` | ruled (plan.md, section 7, project lemma) | Matches $X_1 \in C^k(\mathbb{R})$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** States `(∀ τ : ℝ, deriv (deriv Ek) τ = 2 * ∫ a in 0..1, (iteratedDeriv k X₁ a - iteratedDeriv k X₀ a) ^ 2) ∧ ConvexOn ℝ Set.univ Ek`, matching `## Statement` identically.
- **Junk values:** `hX₀` and `hX₁` ensure `iteratedDeriv k` is continuous and genuine on $\mathbb{R}$ (with `k = 0` being the function itself), so all interval integrals over `[0, 1]` are genuine Bochner integrals of continuous functions; `Ek` is quadratic on $\mathbb{R}$, so `deriv (deriv Ek) τ` is genuine everywhere.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $k = 1$, $X_0(a) = 0$, $X_1(a) = a$ gives $E_1(\tau) = \tau^2$ and $E_1''(\tau) = 2$).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Geodesic-Derivative-Energy-Convexity`.

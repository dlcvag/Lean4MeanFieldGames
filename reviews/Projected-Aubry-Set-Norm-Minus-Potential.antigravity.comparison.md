# Fidelity audit: `Projected-Aubry-Set-Norm-Minus-Potential`

- **Note:** `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set-Norm-Minus-Potential.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.projectedAubrySet_norm_sub`
- **Challenge module:** `Challenges/PDEBase/HamiltonJacobi/AubrySet.lean` (lines 91–96)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Example 7.36 (`literature/books/Tran2021/chapter-weakkam.tex`, lines 1619–1635), with owner decisions 1 and 2 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884).

## Source statement

Example 7.36 (`chapter-weakkam.tex`, lines 1619–1635) considers
$$H(x, p) = |p| - V(x) \qquad \text{for all } (x, p) \in \mathbb{T}^n \times \mathbb{R}^n,$$
where $V \in C(\mathbb{T}^n)$ satisfies $\min_{\mathbb{T}^n} V = 0$. Observing that $p \mapsto H(x, p)$ is convex and coercive uniformly in $x \in \mathbb{T}^n$, the example states that $\overline{H}(0) = 0$ and
$$\mathcal{A} = \left\{ y \in \mathbb{T}^n : V(y) = \min_{\mathbb{T}^n} V = 0 \right\}.$$

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{V : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Potential $V(x)$ lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$. |
| `hV_cont : Continuous V` | `source` | Continuity from $V \in C(\mathbb{T}^n)$. |
| `hV_per : IsPeriodic V` | `source` | $\mathbb{Z}^n$-periodicity representing $V \in C(\mathbb{T}^n)$ in the lift (`chapter-weakkam.tex`, lines 1622–1624; owner decision 1 in `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 883). |
| `hV_nonneg : ∀ x, 0 ≤ V x` | `source` | Lower bound part of $\min_{\mathbb{T}^n} V = 0$. |
| `hV_zero : ∃ x, V x = 0` | `source` | Attainment part of $\min_{\mathbb{T}^n} V = 0$. |

## Conclusion audit

The Lean conclusion is a two-part conjunction:
1. `IsCellConstant (fun x p => ‖p‖ - V x) 0 0`: captures $\overline{H}(0) = 0$ cleanly (since $H(x, p) = \|p\| - V(x)$ satisfies `IsPeriodicCoerciveHamiltonian`, uniqueness of the cell constant forces $\overline{H}(0) = 0$, matching owner decision 2 in `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 884).
2. `projectedAubrySet (fun x p => ‖p‖ - V x) 0 = {y | V y = 0}`: matches $\mathcal{A} = \{y \in \mathbb{T}^n : V(y) = \min_{\mathbb{T}^n} V = 0\}$ in the lift. Since `IsPeriodic V`, $\{y : V(y) = 0\}$ is $\mathbb{Z}^n$-invariant, matching the saturation of `projectedAubrySet`.

No existential constants appear in the conclusion.

## Mathematical truth, edge cases, and vacuity

- **Mathematical verification:**
  1. First check that $H(x, p) = \|p\| - V(x)$ satisfies `IsPeriodicCoerciveHamiltonian` and is convex in $p$: $V$ is continuous and $\mathbb{Z}^n$-periodic, hence bounded above on $[0, 1]^n$ and thus globally bounded (`∀ x, V x ≤ M₀`), so $H(x, p) \ge \|p\| - M_0 \to +\infty$ uniformly in $x$, and $\|p\| - V(x)$ is convex in $p$.
  2. **Part 1 (`IsCellConstant H 0 0`):** Since $H(x, p) = \|p\| - V(x)$ is periodic, continuous, and coercive, there exists a cell constant $c$ and a continuous periodic viscosity solution $u$ of $\|Du\| - V(x) = c$. At a minimum point of $u$ on $[0, 1]^n$, $0 \in D^- u(x_{\min})$ gives $0 \le \|0\| - V(x_{\min}) - c = -V(x_{\min}) - c \le -c$, so $c \le 0$. Conversely, near $x_0$ where $V(x_0) = 0$, continuity gives $V(x) \le \varepsilon$ on a ball $B(x_0, r)$; testing a Lipschitz cell solution $u$ at differentiability points in $B(x_0, r)$ (or $v = 0$ subsolution vs $u$ via comparison / inf-sup) gives $c \ge -\varepsilon$ for all $\varepsilon > 0$, hence $c \ge 0$. Thus $c = 0$, so `IsCellConstant H 0 0` holds.
  3. **Part 2 (`projectedAubrySet H 0 = {y | V y = 0}`):** If $V(y) > 0$, then $w \equiv 0$ lies in `periodicLipschitzSubsolutions H 0` (since $\|0\| - V(x) = -V(x) \le 0$), so $S(x, y) \ge 0 = S(y, y)$ for all $x$. Thus $0 \in D^- S(\cdot, y)(y)$ with $H(y, 0) - 0 = -V(y) < 0$, so $S(\cdot, y)$ fails the supersolution test at $y$, hence $y \notin \mathcal{A}$. Conversely, if $V(y) = 0$, then `periodicMetricSubsolution_properties` guarantees $S(\cdot, y)$ is a static viscosity subsolution on $\mathbb{R}^n$ and a viscosity solution on $\mathbb{R}^n \setminus (y + \mathbb{Z}^n)$; at every translate $y + k$ ($k \in \mathbb{Z}^n$), $V(y + k) = V(y) = 0$, so for every $p$, $H(y + k, p) - 0 = \|p\| \ge 0$, meaning the supersolution inequality holds unconditionally for every $p \in D^- S(\cdot, y)(y + k)$. Hence $y \in \mathcal{A}$.
- **Edge cases ($n = 0$):** $\mathbb{R}^0 = \{0\}$, `hV_zero` forces $V(0) = 0$, `IsCellConstant H 0 0` holds via $v = 0$, and both `projectedAubrySet H 0` and `{y | V y = 0}` equal $\{0\}$.
- **Non-vacuity:** Witnessed by $V \equiv 0$ ($\mathcal{A} = \mathbb{R}^n$), and in $n = 1$ by $V(x) = 1 - \cos(2\pi x)$ ($\mathcal{A} = \mathbb{Z}$).
- **Note consistency:** `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set-Norm-Minus-Potential.md` matches the Lean signature and source accurately, including recording finding 6 of `docs/proposals/TRAN-CH7-STATEMENTS.md` concerning Proposition 2.43.

Verdict: PASS

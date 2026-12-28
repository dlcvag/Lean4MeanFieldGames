# Fidelity Audit: Backward-Characteristic-Rate-One-Dimension

- **Note:** `Backward-Characteristic-Rate-One-Dimension` (`vault/PDEBase/HamiltonJacobi/Backward-Characteristic-Rate-One-Dimension.md`)
- **Target:** `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_one_dim`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.OptimalRate` (`Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean`)
- **Specifications:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean`
- **Fingerprint:** `4cf784f555548d9f013d4ae5a83f2848b17e654c481989bb253dd16c8ab43d37`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications* (`literature/books/Tran2021/chapter-convextorus.tex`), Lemma 6.23 (`lem: optimal upper bound 1d`, statement lines 1225–1237, proof lines 1239–1300), Section 6.4 standing assumptions (lines 923 and 1195), and `eq: H Tonelli` (lines 629–635).

Rechecked on 13 December 2026 (following commit `02dc1dc6c` on `fix/tran-objections-b`): `backwardCharacteristic_rate_one_dim` itself is unchanged; its dependency `IsBackwardCharacteristic` gained the `BddAbove` finiteness clause (which holds automatically under `IsTonelliHamiltonian H θ`), and the YAML `title`/`summary` prime typo `Hbar'(p)` in `vault/PDEBase/HamiltonJacobi/Backward-Characteristic-Rate-One-Dimension.md` has been fixed.

## Premises from the source

1. **Setting and hypotheses (`chapter-convextorus.tex`, lines 629–635, 923, 1195, 1225–1233):**
   - Dimension $n = 1$, $H$ periodic in $y$, coercive, and satisfying `eq: H Tonelli` ($H \in C^2(\mathbb{T} \times \mathbb{R})$ with $\theta \le H_{pp}(y, p) \le \theta^{-1}$ for some $\theta > 0$).
   - Fixed $p \in \mathbb{R}$ (note: line 1225 recalls $\overline{H} \in C^1(\mathbb{R})$ in one dimension).
   - $v$ is a viscosity solution of $H(y, p + v') = \overline{H}(p)$ in $\mathbb{T}$.
   - $\xi : (-\infty, 0] \to \mathbb{R}$ is any backward characteristic of $v$.
2. **Conclusion (`chapter-convextorus.tex`, lines 1234–1236):**
   $$\left| \frac{\xi(t) - \xi(0)}{t} - \overline{H}'(p) \right| \le \frac{1}{|t|} \qquad \text{for all } t < 0.$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `θ : ℝ` | `source` | Ellipticity constant in `eq: H Tonelli` (`chapter-convextorus.tex`, line 632). |
| `H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ` | `source` | Dimension $n = 1$ Hamiltonian (`chapter-convextorus.tex`, lines 1195, 1229–1232). |
| `hH.continuous : Continuous (Function.uncurry H)` (field of `IsPeriodicCoerciveHamiltonian H`) | `source` | Standing Chapter 4 continuity (`chapter-periodic.tex`, line 69). |
| `hH.periodic` (field of `IsPeriodicCoerciveHamiltonian H`) | `source` | $1$-periodicity in the first variable (`chapter-convextorus.tex`, line 1231). |
| `hH.coercive` (field of `IsPeriodicCoerciveHamiltonian H`) | `source` | Uniform coercivity in $p$ (`chapter-convextorus.tex`, line 21). |
| `hT.theta_pos : 0 < θ` (field of `IsTonelliHamiltonian H θ`) | `source` | $\theta > 0$ (`chapter-convextorus.tex`, line 632). |
| `hT.contDiff : ContDiff ℝ 2 (Function.uncurry H)` (field of `IsTonelliHamiltonian H θ`) | `source` | $H \in C^2(\mathbb{R} \times \mathbb{R})$ (`chapter-convextorus.tex`, line 632). |
| `hT.hessian_lower` and `hT.hessian_upper` (fields of `IsTonelliHamiltonian H θ`) | `source` | Uniform convexity $\theta \le D^2_{pp} H \le \theta^{-1}$ (`chapter-convextorus.tex`, line 633). |
| `p : EuclideanSpace ℝ (Fin 1)` | `source` | Momentum parameter $p \in \mathbb{R}$ (`chapter-convextorus.tex`, line 1229). |
| `v`, `Continuous v`, `IsPeriodic v`, `IsCellSolution H p (effectiveHamiltonian hH p) v` (subsolution and supersolution conjuncts; in conclusion) | `source` | Any continuous $1$-periodic cell solution $v$ (automatically Lipschitz by coercivity). |
| `x`, `ξ`, `IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ` (`ContDiffOn ℝ 1 ξ (Iic 0)`, `ξ 0 = x`, `BddAbove` finiteness, `IntervalIntegrable`, calibration integral; in conclusion) | `source` | Starting point $x$ and any backward characteristic $\xi$ of $v$ (`chapter-convextorus.tex`, lines 648–652, 1233). |
| `t : ℝ`, `t < 0` (in conclusion) | `source` | Negative time parameter (`chapter-convextorus.tex`, line 1235). |

## Constant and witness dependence

There are no arbitrary constants or existential witnesses: the bound carries the explicit sharp constant `1`, uniform in `p`, `v`, `x`, and `ξ`, matching Lemma 6.23 (`chapter-convextorus.tex`, line 1235).

## Source vs. note and note vs. Lean

- **Source vs. note:** The `## Statement` and `## Fidelity` sections state Lemma 6.23 accurately (`chapter-convextorus.tex`, lines 1228–1237), explicitly explaining the inclusion of `DifferentiableAt ℝ (effectiveHamiltonian hH) p` (so `gradient (effectiveHamiltonian hH) p` is genuine, matching line 1225 $\overline{H} \in C^1(\mathbb{R})$), continuous 1-periodic solutions (equivalent to Lipschitz under coercivity), and backward characteristics starting at any $x \in \mathbb{R}$.
  - **Editorial remark (outside fingerprint):** The earlier YAML frontmatter prime typo on $\overline{H}'(p)$ (lines 3–4 of `vault/PDEBase/HamiltonJacobi/Backward-Characteristic-Rate-One-Dimension.md`) has been fixed; Fidelity line 31 cites proof lines `1239–1306` whereas the proof ends at line `1300` (with Remark 6.25 at 1332–1340), which is minor and non-blocking.
- **Note vs. Lean:** The Statement matches `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_one_dim` in `Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean` verbatim across every hypothesis and conclusion.

## Mathematical truth and proof sketch

1. **Differentiability of $\overline{H}$ (`DifferentiableAt` at every $p$):** In dimension 1 under `IsTonelliHamiltonian`, $q \mapsto H(y, q)$ has a unique $C^1$ minimizer $q_0(y)$ and minimal energy $m(y) := H(y, q_0(y)) \in C^2(\mathbb{T})$. Set $c_0 := \max_{y \in \mathbb{T}} m(y)$. For $c > c_0$, inverting $H(y, q) = c$ gives continuous 1-periodic branches $q_\pm(y, c)$ with $\partial_c \int_0^1 q_\pm(y, c)\,dy = \pm \int_0^1 |H_q(y, q_\pm(y, c))|^{-1}\,dy$. At any global maximizer $y_*$ of $m$, $m'(y_*) = 0$ and $c_0 - m(y) \le K (y - y_*)^2$, so by `theta_pos` and `hessian_upper`, $|H_q(y, q_\pm(y, c))| \le C\sqrt{(c - c_0) + K(y - y_*)^2}$ near $y_*$; hence $\int_0^1 |H_q(y, q_\pm(y, c))|^{-1}\,dy \to \infty$ as $c \to c_0^+$, which forces $\overline{H}'(p) \to 0$ continuously as $\overline{H}(p) \to c_0^+$ from either side of the flat plateau $\{p : \overline{H}(p) = c_0\}$, so $\overline{H} \in C^1(\mathbb{R})$.
2. **Case 1 ($\overline{H}(p) = c_0$, so $\overline{H}'(p) = 0$):** Any $C^1$ backward characteristic $\xi$ satisfies $\xi'(t) = H_q(\xi(t), p + v'(\xi(t)))$ where $v$ is calibrated, and cannot cross a point $y_* + k$ ($k \in \mathbb{Z}$) where $m(y_* + k) = c_0$: near such a point $H_q(y, p + v'(y)) = O(|y - (y_* + k)|)$ while an equilibrium solution stays constant, so by Grönwall's inequality $\xi(t)$ cannot reach $y_* + k$ in finite time if $\xi(0) \neq y_* + k$ (and stays constant if $\xi(0) = y_* + k$). Thus $\xi((-\infty, 0])$ remains inside a single interval of length $1$ between consecutive translates of $y_*$, so $|\xi(t) - \xi(0)| \le 1$ and $\lVert t^{-1}(\xi(t) - \xi(0)) - 0\rVert \le 1/(-t)$ for all $t < 0$.
3. **Case 2 ($\overline{H}(p) > c_0$):** Then $p + v'$ takes values strictly on one branch ($q_+$ or $q_-$), so $v \in C^{1,1}(\mathbb{T})$ and $F_1(x) := H_q(x, p + v'(x))$ is continuous, 1-periodic, and nowhere zero with constant sign equal to $\operatorname{sgn}(\overline{H}'(p))$. Substituting $x = \xi(s)$ gives $|t| = \int_{\xi(t)}^{\xi(0)} |F_1(x)|^{-1}\,dx$ (or $\int_{\xi(0)}^{\xi(t)}$). Applying Lemma 6.24 (`lem:class-ineq`) to $f = |F_1|^{-1} > 0$ on an interval of length $|\xi(t) - \xi(0)|$ gives
   $$\Bigl|\,|t| - |\xi(t) - \xi(0)| \int_0^1 |F_1(x)|^{-1}\,dx\,\Bigr| \le \int_0^1 |F_1(x)|^{-1}\,dx,$$
   and dividing by $|t| \int_0^1 |F_1(x)|^{-1}\,dx$ with $\overline{H}'(p) = \operatorname{sgn}(F_1)\bigl(\int_0^1 |F_1|^{-1}\,dx\bigr)^{-1}$ yields $\lVert t^{-1}(\xi(t) - \xi(0)) - \overline{H}'(p)\rVert \le 1/(-t)$ for all $t < 0$.

## Vacuity, junk values, readability, and mechanical warnings

- **Vacuity:** Non-vacuous. Take $H(y, q) = \frac{1}{2} \|q\|^2$ ($\theta = 1$), $v = 0$, $\xi(t) = x + t p$, $\overline{H}'(p) = p$, where the left side is `0 ≤ 1 / (-t)`.
- **Junk values:** `DifferentiableAt ℝ (effectiveHamiltonian hH) p` is part of the conclusion, ensuring `gradient (effectiveHamiltonian hH) p` is never a junk zero fallback. Division by `-t` and scaling `t⁻¹` are restricted to `t < 0`, so `t ≠ 0`. `IsBackwardCharacteristic` supplies `ContDiffOn ℝ 1 ξ (Iic 0)`, `BddAbove` finiteness of the Lagrangian supremum, and interval integrability.
- **Readability:** Clear and idiomatic 1D Euclidean formulation.
- **Mechanical warnings:** `mfg.py coherence` ran cleanly with `1517 notes, 0 problems` and no warnings.

Verdict: PASS

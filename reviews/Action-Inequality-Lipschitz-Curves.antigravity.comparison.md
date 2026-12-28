# Fidelity audit: `Action-Inequality-Lipschitz-Curves`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Action-Inequality-Lipschitz-Curves.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.action_inequality_of_isStaticViscositySubsolution`, `PDEBase.HamiltonJacobi.intervalIntegrable_lagrangian_comp_lipschitz` (`Challenges/PDEBase/HamiltonJacobi/ActionInequality.lean:31-68`, proved in `lean/PDEBase/HamiltonJacobi/ActionInequality.lean:250-532`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.ActionInequality` (`Challenges/PDEBase/HamiltonJacobi/ActionInequality.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-convextorus.tex`, Lemma 6.14 (`lem: any Lip curve`, lines 741–749, proof lines 761–784) and Remark 6.15 (`rem: any Lip curve`, lines 787–790; Tonelli assumptions `\eqref{eq: H Tonelli}`, lines 630–639)
- **Fingerprint:** `ef49d5cfd827f75913adb7a16eb6ff71fd85a241484cf36bff9f271c4e28ede3`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 6 (`chapter-convextorus.tex`):
- **Tonelli standing assumptions (`\eqref{eq: H Tonelli}`, lines 630–639):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H(y, p) \le \theta^{-1} I_n$ for some $\theta > 0$ on $\mathbb{T}^n \times \mathbb{R}^n$, with Legendre transform $L(y, v) = \sup_q (q \cdot v - H(y, q))$.
- **Lemma 6.14 (`lem: any Lip curve`, lines 741–749) & Remark 6.15 (`rem: any Lip curve`, lines 787–790):** For fixed $p \in \mathbb{R}^n$, let $v \in \mathrm{Lip}(\mathbb{T}^n)$ be a viscosity solution (or merely a viscosity subsolution, Remark 6.15) of $H(y, p + Dv(y)) = \overline{H}(p)$ in $\mathbb{T}^n$. For any Lipschitz curve $\gamma : (-\infty, 0] \to \mathbb{R}^n$ and any $T > 0$,
  $$\int_{-T}^0 \bigl(L(\gamma(t), \gamma'(t)) + \overline{H}(p)\bigr)\,dt \ge p \cdot (\gamma(0) - \gamma(-T)) + v(\gamma(0)) - v(\gamma(-T)).$$

## Binder and hypothesis table

Every binder and hypothesis across `intervalIntegrable_lagrangian_comp_lipschitz` and `action_inequality_of_isStaticViscositySubsolution`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` (both) | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ (lines 632, 743–744); also valid at $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` (both) | `source` | Hamiltonian $H(y, q)$ (line 632). |
| `(hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → abs (H x q) ≤ M)` (both) | `ruled` | Strictly weaker than `\eqref{eq: H Tonelli}` (continuous periodic $H$ is bounded on every slab $\mathbb{R}^n \times B(0, R)$); generalization permitted by section 14 of `plan.md`, proof sketch below. |
| `(hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))` (both) | `ruled` | Strictly weaker than `\eqref{eq: H Tonelli}` ($C^2$ periodic $H$ is uniformly continuous on every slab $\mathbb{R}^n \times B(0, R)$); generalization permitted by section 14 of `plan.md`, proof sketch below. |
| `(hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))` (both) | `ruled` | Strictly weaker than uniform convexity $\theta I_n \le D^2_{pp} H$ of `\eqref{eq: H Tonelli}`; generalization permitted by section 14 of `plan.md`, proof sketch below. |
| `(hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q)` (both) | `ruled` | Uniform superlinearity in $q$, strictly weaker than $\theta I_n \le D^2_{pp} H$ + periodicity in `\eqref{eq: H Tonelli}`; generalization permitted by section 14 of `plan.md`, proof sketch below. |
| `action_inequality`: `(p : EuclideanSpace ℝ (Fin n))` | `source` | Fixed momentum $p \in \mathbb{R}^n$ (line 743). |
| `(c : ℝ)` (both) | `ruled` | Arbitrary real level $c$ generalizing $\overline{H}(p)$ (line 747), permitted by section 14 of `plan.md`; proof sketch below. |
| `action_inequality`: `{K : NNReal}`, `{v : EuclideanSpace ℝ (Fin n) → ℝ}`, `(hv : LipschitzWith K v)` | `ruled` | Globally Lipschitz $v$ on $\mathbb{R}^n$, dropping $\mathbb{Z}^n$-periodicity of $v \in \mathrm{Lip}(\mathbb{T}^n)$ (line 743); generalization permitted by section 14 of `plan.md`, proof sketch below. |
| `action_inequality`: `(hsub : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v)` | `source` | Viscosity subsolution property on $\mathbb{R}^n$ (Remark 6.15, lines 787–790). |
| `{T : ℝ}`, `(hT : 0 < T)` (both) | `source` | Positive time horizon $T > 0$ (line 745). |
| `{M : NNReal}`, `{γ : ℝ → EuclideanSpace ℝ (Fin n)}`, `(hγ : LipschitzOnWith M γ (Set.Icc (-T) 0))` (both) | `ruled` | Weakens globally Lipschitz $\gamma : (-\infty, 0] \to \mathbb{R}^n$ (line 744) to Lipschitz on $[-T, 0]$; generalization permitted by section 14 of `plan.md`, proof sketch below. |

## Proof sketch for the section 14 generalizations

Let $H$ satisfy `hH_bdd`, `hH_uc`, `hH_conv`, and `hH_sup`.
1. **Finiteness, regularity, and integrability of $L(\gamma(t), \gamma'(t)) + c$:** For each $x, w \in \mathbb{R}^n$, taking $q = 0$ gives $L(x, w) \ge -H(x, 0) \ge -M_1$, while taking $L_0 = \|w\| + 1$ in `hH_sup` yields $R_0$ with $q \cdot w - H(x, q) \le -\|q\| \le 0$ for $\|q\| \ge R_0$, so the supremum defining $L(x, w)$ is attained over $\|q\| \le R_0$ and bounded uniformly on slabs $\mathbb{R}^n \times \overline{B}(0, M)$. Moreover, the supremum over a compact ball in $q$ preserves continuity of $(x, w) \mapsto L(x, w)$ (by `hH_uc`). Since $\gamma$ is $M$-Lipschitz on $[-T, 0]$, $\gamma$ is continuous on $[-T, 0]$ and a.e. differentiable on $(-T, 0)$ with measurable derivative $\gamma'$ satisfying $\|\gamma'(t)\| \le M$ a.e.; hence $t \mapsto L(\gamma(t), \gamma'(t)) + c$ is measurable and essentially bounded on $[-T, 0]$, so `IntervalIntegrable` on $[-T, 0]$.
2. **Action inequality:** Because $q \mapsto H(y, p + q) - c$ is convex and continuous (`hH_uc`, `hH_conv`) and $v$ is $K$-Lipschitz, the viscosity subsolution condition `hsub` is equivalent to $H(y, p + \nabla v(y)) \le c$ for a.e. $y \in \mathbb{R}^n$ (Tran Theorem 2.32). Mollifying $v$ by a smooth compactly supported radial kernel $\eta_\varepsilon$ ($\mathrm{supp}\,\eta_\varepsilon \subset B(0, \varepsilon)$) yields smooth $K$-Lipschitz functions $v_\varepsilon = \eta_\varepsilon * v \to v$ uniformly on $\mathbb{R}^n$. For any $y \in \mathbb{R}^n$, $\nabla v_\varepsilon(y) = \int \eta_\varepsilon(z)\,\nabla v(y - z)\,dz$ with $\|\nabla v(y - z)\| \le K$ a.e.; by Jensen's inequality (`hH_conv`) and uniform continuity of $H$ on the slab $\mathbb{R}^n \times B(0, \|p\| + K + 1)$ (`hH_uc`), for every $\delta > 0$ and sufficiently small $\varepsilon > 0$ we obtain $H(y, p + \nabla v_\varepsilon(y)) \le c + \delta$ for all $y \in \mathbb{R}^n$. By Fenchel–Young (`q · w ≤ L(x, w) + H(x, q)`, valid since $L(x, w)$ is finite), for a.e. $t \in [-T, 0]$ where $\gamma'(t)$ exists,
   $$\frac{d}{dt}\bigl(p \cdot \gamma(t) + v_\varepsilon(\gamma(t))\bigr) = (p + \nabla v_\varepsilon(\gamma(t))) \cdot \gamma'(t) \le L(\gamma(t), \gamma'(t)) + H(\gamma(t), p + \nabla v_\varepsilon(\gamma(t))) \le L(\gamma(t), \gamma'(t)) + c + \delta.$$
   Integrating over $[-T, 0]$ via the fundamental theorem of calculus for the Lipschitz function $t \mapsto p \cdot \gamma(t) + v_\varepsilon(\gamma(t))$ (using integrability from part 1) gives $p \cdot (\gamma(0) - \gamma(-T)) + v_\varepsilon(\gamma(0)) - v_\varepsilon(\gamma(-T)) \le \int_{-T}^0 (L(\gamma(t), \gamma'(t)) + c)\,dt + \delta T$. Letting $\varepsilon \to 0$ (so $v_\varepsilon \to v$ pointwise) and then $\delta \to 0$ yields the inequality.

## Constants and witness dependencies

- Neither conclusion introduces existential constants or witnesses; part 1 asserts `IntervalIntegrable`, and part 2 states the exact parameter-free action inequality.

## Comparison checks

- **Source against note:** Faithful. Strictly generalizes Tran (2021) Lemma 6.14 (`lem: any Lip curve`) + Remark 6.15 (`rem: any Lip curve`, `chapter-convextorus.tex`, lines 741–790) by replacing Tonelli $C^2$/periodic/uniformly convex assumptions with slab boundedness, slab uniform continuity, convexity, and uniform superlinearity, dropping periodicity of $v$, allowing any real level $c$, and requiring $\gamma$ Lipschitz only on $[-T, 0]$. All generalizations are clearly documented in Fidelity and verified by the proof sketch above.
- **Note against Lean:** Exact match across `vault/PDEBase/HamiltonJacobi/Action-Inequality-Lipschitz-Curves.md`, `Challenges/PDEBase/HamiltonJacobi/ActionInequality.lean:31-68`, and `lean/PDEBase/HamiltonJacobi/ActionInequality.lean:250-532`.
- **Vacuity and junk values:** Non-vacuous and non-trivial: $H(x, q) = \frac{1}{2}\|q\|^2$, $p = 0$, $c = 0$, $v = 0$ satisfies all hypotheses (including at $n = 0$), while $v(y) = 2 y_0$ (not a subsolution) violates the inequality along $\gamma(t) = t e_0$ on $[-1, 0]$ ($2 \not\le 1/2$). Uniform superlinearity and slab boundedness ensure `lagrangianOfHamiltonian H` is always finite (no `.toReal` junk value from $\pm\infty$), `deriv γ t` agrees a.e. with the genuine derivative of the Lipschitz curve $\gamma$ on $(-T, 0)$, and `intervalIntegrable_lagrangian_comp_lipschitz` proves the integral is a genuine Lebesgue integral (not a non-integrable junk `0`).
- **Readability and weak targets:** Clear, strong, readable pair with explicit integrability certificate alongside the action inequality.
- **Challenge configuration:** Both `intervalIntegrable_lagrangian_comp_lipschitz` and `action_inequality_of_isStaticViscositySubsolution` are listed in `Challenges/PDEBase/HamiltonJacobi/ActionInequality.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports 0 problems across the repository (`1193 notes, 0 problems`) and no zero-argument `Prop` definitions in the statement's closure.

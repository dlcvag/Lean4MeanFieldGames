# Fidelity Audit: Almost-Periodic-Effective-Hamiltonian-Large-Time

- **Note:** `Almost-Periodic-Effective-Hamiltonian-Large-Time` (`vault/PDEBase/HamiltonJacobi/Almost-Periodic-Effective-Hamiltonian-Large-Time.md`)
- **Target:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.tendstoUniformly_almostPeriodicEffectiveHamiltonian`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties` (`Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean`)
- **Specifications:** `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicCell.lean`, `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`
- **Fingerprint:** `0bf45b08cfbc4f41f5c3e96aeff81d7e096c37bc76a80d89a3958f88542bcdd0`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications* (`literature/books/Tran2021/chapter-almostperiodic.tex`), Theorem 5.17 (`thm:AP H bar large time average`, lines 632–647; left as an exercise at lines 649–650), and standing assumptions `H AP periodic` and `H AP coercive` (lines 95–113).

## Premises from the source

1. **Standing assumptions of Chapter 5 (`chapter-almostperiodic.tex`, lines 95–113):**
   - `H AP periodic` (Definition 5.3): $H = H(y, p) \in C(\mathbb{R}^n \times \mathbb{R}^n)$ is almost periodic in $y$, meaning that for each $R > 0$, $\{H(\cdot + z, \cdot) : z \in \mathbb{R}^n\}$ is relatively compact in $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$.
   - `H AP coercive`: $\lim_{|p| \to \infty} H(y, p) = +\infty$ uniformly for $y \in \mathbb{R}^n$.
2. **Momentum (`chapter-almostperiodic.tex`, line 634):** Fixed $p \in \mathbb{R}^n$.
3. **Cauchy problem (`chapter-almostperiodic.tex`, lines 636–642):** $w$ is the unique viscosity solution of
   $$w_t + H(y, p + Dw) = 0 \quad \text{in } \mathbb{R}^n \times (0, \infty), \qquad w(y, 0) = 0 \quad \text{on } \mathbb{R}^n.$$
4. **Conclusion (`chapter-almostperiodic.tex`, lines 644–646):**
   $$\lim_{t \to \infty} \frac{w(y, t)}{t} = -\overline{H}(p) \qquad \text{uniformly for } y \in \mathbb{R}^n.$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` | `source` | Dimension of ambient Euclidean space `EuclideanSpace ℝ (Fin n)`. Covers $n \ge 0$; at $n = 0$ the space is a singleton, $w(t, 0) = -H(0, 0) t$, and $\overline{H}(0) = H(0, 0)$. |
| `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | `source` | Hamiltonian $H(y, q)$. |
| `hH.almostPeriodic : IsAlmostPeriodicInSpace H` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Definition 5.3 (`chapter-almostperiodic.tex`, lines 95–102 and line 107): bounded uniform continuity on `ℝⁿ × closedBall 0 R` for each `R > 0` and compactness of the closure of space-translates in the uniform norm. |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y q, R ≤ ‖q‖ → M ≤ H y q` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Uniform coercivity `H AP coercive` (`chapter-almostperiodic.tex`, line 111). |
| `p : EuclideanSpace ℝ (Fin n)` | `source` | Fixed momentum $p \in \mathbb{R}^n$ (`chapter-almostperiodic.tex`, line 634). |
| `w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ` | `source` | Time-first `(t, y)` ordering matching `Viscosity.lean` (`docs/TRAN2021_PLAN.md` section 8, Q3), explicitly disclosed in Statement and Fidelity. |
| `hw.1 : IsViscositySubsolution (Set.Ioi 0) (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w` | `source` | Viscosity subsolution condition on `(0, ∞) × ℝⁿ` (`chapter-almostperiodic.tex`, lines 638, 642); Riesz duality converts the spatial derivative functional `q` to the gradient vector. |
| `hw.2 : IsViscositySupersolution (Set.Ioi 0) (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w` | `source` | Symmetric viscosity supersolution condition on `(0, ∞) × ℝⁿ`. |
| `hw_cont : ∀ T, ContinuousOn w (Set.Icc 0 T ×ˢ Set.univ)` | `source` | Continuity on finite time strips `[0, T] × ℝⁿ`, weaker than Tran's $\mathrm{BUC}(\mathbb{R}^n \times [0, T))$ class (vacuous for $T < 0$ since `Set.Icc 0 T` is empty). |
| `hw_bdd : ∀ T, Bornology.IsBounded (w '' (Set.Icc 0 T ×ˢ Set.univ))` | `source` | Boundedness on finite time strips `[0, T] × ℝⁿ`, weaker than Tran's $\mathrm{BUC}$ class. |
| `hw0 : ∀ y, w (0, y) = 0` | `source` | Zero initial condition on $\mathbb{R}^n$ (`chapter-almostperiodic.tex`, line 639). |

## Constant and witness dependence

None: `TendstoUniformly` asserts that for every $\varepsilon > 0$ there is $T$ such that for all $t \ge T$ and all $y \in \mathbb{R}^n$, $|w(t, y)/t - (-\overline{H}(p))| < \varepsilon$; there are no external existential constants or unstated dependencies.

## Source vs. note and note vs. Lean

- **Source vs. note:** The note states Theorem 5.17 faithfully (`chapter-almostperiodic.tex`, lines 632–647), explicitly disclosing that the Lean takes any solution `w` satisfying continuity and boundedness on every `[0, T] × ℝⁿ` rather than asserting uniqueness (strictly strengthening the theorem for any valid solution) and uses time-first `(t, y)` coordinates with Riesz identification for test-function derivatives.
- **Note vs. Lean:** The Statement matches `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.tendstoUniformly_almostPeriodicEffectiveHamiltonian` in `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean` binder for binder.

## Mathematical truth and proof sketch

Fix $\delta > 0$. By Theorem 5.7 / Definition 5.8 (`isAlmostPeriodicCellConstant_almostPeriodicEffectiveHamiltonian`), there exists a $\delta$-approximate corrector $v \in \mathrm{BUC}(\mathbb{R}^n)$ satisfying $\overline{H}(p) - \delta \le H(y, p + Dv) \le \overline{H}(p) + \delta$ in the viscosity sense on $\mathbb{R}^n$. Let $M = \sup_{y \in \mathbb{R}^n} |v(y)| < \infty$. By uniform coercivity `hH.coercive` (Lemma 1.32), $v$ is globally Lipschitz on $\mathbb{R}^n$.

Set $G(y, q) := H(y, p + q)$. By `hH.almostPeriodic`, $G$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$. Applying `viscosity_comparison_of_static_lipschitz_supersolution` (comparison of a time-dependent subsolution with a static Lipschitz supersolution) to $w$ and $v(y) - (\overline{H}(p) - \delta) t + M$ on $[0, T)$ for any $T > t$, and symmetrically `viscosity_comparison_of_static_lipschitz_subsolution` to $w$ and $v(y) - (\overline{H}(p) + \delta) t - M$, since $v(y) - M \le 0 = w(0, y) \le v(y) + M$ on $\mathbb{R}^n$, we obtain
$$\bigl|w(t, y) + \overline{H}(p)\,t\bigr| \le \delta t + 2M \qquad \text{for all } t \ge 0,\ y \in \mathbb{R}^n.$$
For $t > 0$, dividing by $t$ yields $|w(t, y)/t + \overline{H}(p)| \le \delta + 2M/t$, uniformly in $y$. Choosing $t$ large enough that $2M/t < \delta$ makes $|w(t, y)/t + \overline{H}(p)| < 2\delta$ for all $y \in \mathbb{R}^n$. Since $\delta > 0$ was arbitrary, $w(t, y)/t \to -\overline{H}(p)$ as $t \to \infty$, uniformly in $y \in \mathbb{R}^n$.

## Vacuity, junk values, readability, and mechanical warnings

- **Vacuity:** Non-vacuous. Take $H(y, q) = \|q\|^2$ and $p = 0$; then $w \equiv 0$ satisfies all hypotheses and $\overline{H}(0) = 0$.
- **Junk values:** Division by $t$ in `w (t, y) / t` yields the junk value `0` only at $t = 0$, which `Filter.atTop` avoids (`∀ᶠ t in atTop` restricts to $t \ge T > 0$). Inside `IsViscositySolution`, test functions satisfy `ContDiff ℝ 1 φ`, so all derivatives are genuine. No integrals or suprema appear.
- **Readability:** Clear and idiomatic statement matching `Effective-Hamiltonian-Large-Time`.
- **Mechanical warnings:** `mfg.py coherence` ran cleanly with `1421 notes, 0 problems` and no warnings.

Verdict: PASS

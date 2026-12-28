# Fidelity Audit: Almost-Periodic-Effective-Hamiltonian-AE-Formula

- **Note:** `Almost-Periodic-Effective-Hamiltonian-AE-Formula` (`vault/PDEBase/HamiltonJacobi/Almost-Periodic-Effective-Hamiltonian-AE-Formula.md`)
- **Target:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_ae`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties` (`Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean`)
- **Specifications:** `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicCell.lean`, `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean`
- **Fingerprint:** `a899e98bc70bac095bcca72aa0e8f5aa54cc7b8dc30e2b0f481d9e25b112b99f`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications* (`literature/books/Tran2021/chapter-almostperiodic.tex`), Corollary 5.19 (`coro: formula AP H bar a.e.`, lines 720–728), standing assumptions `H AP periodic` and `H AP coercive` (lines 95–113), Definition 5.8 (lines 277–289), and Theorem 5.18 (lines 658–716).

## Premises from the source

1. **Standing assumptions of Chapter 5 (`chapter-almostperiodic.tex`, lines 95–113):**
   - `H AP periodic` (Definition 5.3): $H = H(y, p) \in C(\mathbb{R}^n \times \mathbb{R}^n)$ is almost periodic in $y$, meaning that for each $R > 0$, the family $\{H(\cdot + z, \cdot) : z \in \mathbb{R}^n\}$ is relatively compact in $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$.
   - `H AP coercive`: $\lim_{|p| \to \infty} H(y, p) = +\infty$ uniformly for $y \in \mathbb{R}^n$.
2. **Convexity (`chapter-almostperiodic.tex`, line 722):** $p \mapsto H(y, p)$ is convex for every $y \in \mathbb{R}^n$.
3. **Momentum (`chapter-almostperiodic.tex`, line 723):** $p \in \mathbb{R}^n$.
4. **Conclusion (`chapter-almostperiodic.tex`, lines 724–727):**
   $$\overline{H}(p) = \inf \bigl\{ c \in \mathbb{R} : \exists v \in \mathrm{Lip}(\mathbb{R}^n) \cap \mathrm{BUC}(\mathbb{R}^n) \text{ such that } H(y, p + Dv(y)) \le c \text{ a.e. in } \mathbb{R}^n \bigr\},$$
   where $\overline{H}(p)$ is the unique effective Hamiltonian constant characterized by Theorem 5.7 / Definition 5.8.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` | `source` | Dimension of ambient Euclidean space `EuclideanSpace ℝ (Fin n)`. Includes $n \ge 0$; at $n = 0$ the space is a singleton of volume 1, gradients vanish, `almostPeriodicEffectiveHamiltonian hH 0 = H 0 0`, and `{c | H 0 0 ≤ c}` has GLB `H 0 0`. |
| `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | `source` | Hamiltonian $H(y, p)$. |
| `hH.almostPeriodic : IsAlmostPeriodicInSpace H` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Definition 5.3 (`chapter-almostperiodic.tex`, lines 95–102 and line 107): for every `R > 0`, restriction to `ℝⁿ × closedBall 0 R` is bounded and uniformly continuous, and the closure of the range of space-translates in the uniform norm is compact (implying $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$). |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Uniform coercivity `H AP coercive` (`chapter-almostperiodic.tex`, line 111). |
| `hconv : ∀ y, ConvexOn ℝ Set.univ (H y)` | `source` | Convexity of $p \mapsto H(y, p)$ for every $y \in \mathbb{R}^n$ (`chapter-almostperiodic.tex`, line 722). |
| `p : EuclideanSpace ℝ (Fin n)` | `source` | Momentum variable $p \in \mathbb{R}^n$ (`chapter-almostperiodic.tex`, line 723). |

## Constant and witness dependence

There are no existential constants or arbitrary witnesses in the conclusion: `almostPeriodicEffectiveHamiltonian hH p` is uniquely determined under `hH` (since `Classical.epsilon (IsAlmostPeriodicCellConstant H p)` selects the unique constant of Theorem 5.7), and `IsGLB` characterizes it uniquely for each `p`.

## Source vs. note and note vs. Lean

- **Source vs. note:** The note accurately captures Corollary 5.19 (`chapter-almostperiodic.tex`, lines 720–728), explains that `Lip(ℝⁿ) ∩ BUC(ℝⁿ)` is equivalent to "bounded and Lipschitz" (every Lipschitz map is uniformly continuous), explains the use of `IsGLB` for the infimum, and notes the reused LaTeX equation label `a.e representation`.
- **Note vs. Lean:** The Statement matches `isGLB_almostPeriodicEffectiveHamiltonian_ae` in `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean` verbatim across all hypotheses and conclusion:
  - `(∃ K : ℝ≥0, LipschitzWith K v) ∧ Bornology.IsBounded (Set.range v)` matches bounded Lipschitz $v \in \mathrm{Lip}(\mathbb{R}^n) \cap \mathrm{BUC}(\mathbb{R}^n)$;
  - `∀ᵐ y ∂MeasureTheory.volume, H y (p + gradient v y) ≤ c` matches the almost-everywhere differential inequality;
  - `IsGLB ... (almostPeriodicEffectiveHamiltonian hH p)` ensures nonemptiness, boundedness below, and `sInf = Hbar(p)` with no junk infimum.

## Mathematical truth and proof sketch

- **Upper bound (`almostPeriodicEffectiveHamiltonian hH p` is a lower bound or infimum limit from above):** For every $\delta > 0$, Definition 5.8 gives a $\delta$-approximate corrector $w \in \mathrm{BUC}(\mathbb{R}^n)$ solving $H(y, p + Dw) \le \overline{H}(p) + \delta$ in the viscosity sense on $\mathbb{R}^n$. By coercivity `hH.coercive` (Lemma 1.32), $w$ is globally Lipschitz (`LipschitzWith K w`), hence differentiable almost everywhere by Rademacher's theorem. At points of differentiability, consistency gives $H(y, p + \operatorname{gradient} w\,y) \le \overline{H}(p) + \delta$, so $\overline{H}(p) + \delta$ belongs to the level set for every $\delta > 0$.
- **Lower bound:** Conversely, suppose $v$ is bounded and $K$-Lipschitz with $H(y, p + \operatorname{gradient} v\,y) \le c$ almost everywhere. Since $v$ is $K$-Lipschitz, $\operatorname{gradient} v = \nabla v$ almost everywhere with $\|\nabla v\| \le K$ almost everywhere. Let $\eta_\varepsilon$ be the standard smooth radial mollifier supported in $B(0, \varepsilon)$ and set $v^\varepsilon = \eta_\varepsilon * v \in C^\infty(\mathbb{R}^n) \cap \mathrm{BUC}(\mathbb{R}^n)$ with $D v^\varepsilon(x) = \int_{B(0,\varepsilon)} \eta_\varepsilon(z) \nabla v(x - z)\,dz$. Using uniform continuity of $H$ on $\mathbb{R}^n \times \overline{B}(0, \|p\| + K + 1)$ from `hH.almostPeriodic` and Jensen's inequality from convexity `hconv`, we get $H(x, p + D v^\varepsilon(x)) \le c + \omega(\varepsilon)$ for all $x \in \mathbb{R}^n$, with $\omega(\varepsilon) \to 0$ as $\varepsilon \to 0^+$. Testing $v^\varepsilon$ in the inf-sup characterization (Theorem 5.18 / Theorem 5.13) gives $\overline{H}(p) \le c + \omega(\varepsilon)$, and letting $\varepsilon \to 0^+$ yields $\overline{H}(p) \le c$. Thus $\overline{H}(p)$ is the greatest lower bound of the level set.

## Vacuity, junk values, readability, and mechanical warnings

- **Vacuity:** Non-vacuous. Take $H(y, p) = \|p\|^2$, which satisfies `IsAlmostPeriodicCoerciveHamiltonian` and `hconv`; then $v \equiv 0$ satisfies $H(y, p + 0) = \|p\|^2$ everywhere and $\overline{H}(p) = \|p\|^2$. Moreover `IsGLB` in `ℝ` implies the level set is nonempty for every admissible `H` and `p`.
- **Junk values:** By Rademacher's theorem, every Lipschitz function $v : \mathbb{R}^n \to \mathbb{R}$ is differentiable almost everywhere, so the zero fallback of `gradient v y` at non-differentiable points occurs only on a volume-null set ignored by `∀ᵐ y ∂MeasureTheory.volume`. Using `IsGLB` rather than raw `sInf` guarantees nonemptiness and boundedness below of the level set.
- **Readability:** Standard Euclidean formulation.
- **Mechanical warnings:** `mfg.py coherence` ran cleanly with `1421 notes, 0 problems` and no warnings.

Verdict: PASS

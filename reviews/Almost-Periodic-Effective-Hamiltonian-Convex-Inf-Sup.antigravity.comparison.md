# Fidelity Audit: Almost-Periodic-Effective-Hamiltonian-Convex-Inf-Sup

- **Note:** `Almost-Periodic-Effective-Hamiltonian-Convex-Inf-Sup` (`vault/PDEBase/HamiltonJacobi/Almost-Periodic-Effective-Hamiltonian-Convex-Inf-Sup.md`)
- **Target:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_contDiff`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties` (`Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean`)
- **Specifications:** `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicCell.lean`, `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean`
- **Fingerprint:** `575b13595fffa331a9c3c023bd27dbb414956722065689483c0d5625c12885f4`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications* (`literature/books/Tran2021/chapter-almostperiodic.tex`), Theorem 5.18 (`thm: AP inf-sup formula`, statement lines 658–665, proof lines 669–716) and standing assumptions `H AP periodic` and `H AP coercive` (lines 95–113).

## Premises from the source

1. **Standing assumptions of Chapter 5 (`chapter-almostperiodic.tex`, lines 95–113):**
   - `H AP periodic` (Definition 5.3): $H = H(y, p) \in C(\mathbb{R}^n \times \mathbb{R}^n)$ is almost periodic in $y$, meaning that for each $R > 0$, $\{H(\cdot + z, \cdot) : z \in \mathbb{R}^n\}$ is relatively compact in $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$.
   - `H AP coercive`: $\lim_{|p| \to \infty} H(y, p) = +\infty$ uniformly for $y \in \mathbb{R}^n$.
2. **Convexity (`chapter-almostperiodic.tex`, line 660):** $p \mapsto H(y, p)$ is convex for every $y \in \mathbb{R}^n$.
3. **Momentum (`chapter-almostperiodic.tex`, line 661):** Fixed $p \in \mathbb{R}^n$.
4. **Conclusion (`chapter-almostperiodic.tex`, lines 662–664):**
   $$\overline{H}(p) = \inf_{\phi \in C^1(\mathbb{R}^n) \cap \mathrm{BUC}(\mathbb{R}^n)} \sup_{y \in \mathbb{R}^n} H(y, p + D\phi(y)).$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` | `source` | Spatial dimension `EuclideanSpace ℝ (Fin n)`. Includes $n \ge 0$; at $n = 0$ the space is a singleton, `Dφ = 0`, and both sides equal `H 0 0`. |
| `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | `source` | Hamiltonian $H(y, p)$. |
| `hH.almostPeriodic : IsAlmostPeriodicInSpace H` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Definition 5.3 (`chapter-almostperiodic.tex`, lines 95–102 and line 107): bounded uniform continuity on `ℝⁿ × closedBall 0 R` for each `R > 0` and compactness of the closure of space-translates in the uniform norm. |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Uniform coercivity `H AP coercive` (`chapter-almostperiodic.tex`, line 111). |
| `hconv : ∀ y, ConvexOn ℝ Set.univ (H y)` | `source` | Convexity of $p \mapsto H(y, p)$ for every $y \in \mathbb{R}^n$ (`chapter-almostperiodic.tex`, line 660). |
| `p : EuclideanSpace ℝ (Fin n)` | `source` | Fixed momentum $p \in \mathbb{R}^n$ (`chapter-almostperiodic.tex`, line 661). |

## Constant and witness dependence

None: `IsGLB` characterizes the uniquely determined value `almostPeriodicEffectiveHamiltonian hH p` for each `p`, without existential witnesses or unstated dependencies.

## Source vs. note and note vs. Lean

- **Source vs. note:** The note states Theorem 5.18 faithfully (`chapter-almostperiodic.tex`, lines 658–665) and notes the reused LaTeX label `sup-inf equation` from Chapter 4. It accurately explains why stating the inf-sup formula as `IsGLB {c | ∃ φ ∈ C¹ ∩ BUC, ∀ y, H(y, p + Dφ(y)) ≤ c} (Hbar p)` avoids junk `sSup = 0` values on $C^1 \cap \mathrm{BUC}$ functions with unbounded gradient (whose supremum over $y$ is $+\infty$, so no finite $c$ satisfies `∀ y, H ≤ c`) and junk `sInf` values.
- **Note vs. Lean:** The Statement matches `isGLB_almostPeriodicEffectiveHamiltonian_contDiff` in `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean` binder for binder: `ContDiff ℝ 1 φ`, `Bornology.IsBounded (Set.range φ)`, `UniformContinuous φ`, `∀ y, H y (p + gradient φ y) ≤ c`, and `IsGLB ... (almostPeriodicEffectiveHamiltonian hH p)`.

## Mathematical truth and proof sketch

- **Lower bound (`Hbar(p) ≤ c` for every `c` in the set):** Any `φ ∈ C¹(ℝⁿ) ∩ BUC(ℝⁿ)` with `H(y, p + Dφ(y)) ≤ c` everywhere is a classical (hence viscosity) bounded uniformly continuous subsolution of `H(y, p + Dφ) ≤ c` on `ℝⁿ`, so Theorem 5.13 (`thm: AP formula H bar 1`) yields `Hbar(p) ≤ c`.
- **Upper bound (`Hbar(p) + θ` is an upper bound of the GLB for every `θ > 0`):** Take a `(θ/2)`-approximate corrector `v ∈ BUC(ℝⁿ)` for `H(y, p + Dv) ≤ Hbar(p) + θ/2`. By coercivity `hH.coercive` (Lemma 1.32), `v` is Lipschitz (`‖Dv‖_∞ ≤ K`) and hence solves the inequality almost everywhere by Rademacher's theorem. Mollifying `v^ε = η_ε * v ∈ C^∞(ℝⁿ) ∩ BUC(ℝⁿ)`, using uniform continuity of `H` on `ℝⁿ × closedBall 0 (‖p‖ + K + 1)` (from `hH.almostPeriodic`) and Jensen's inequality (from `hconv`) gives `sup_x H(x, p + Dv^ε(x)) ≤ Hbar(p) + θ/2 + ω(ε)` with `ω(ε) → 0`. Choosing `ε > 0` so `ω(ε) < θ/2` places `Hbar(p) + θ` in the set.

## Vacuity, junk values, readability, and mechanical warnings

- **Vacuity:** Non-vacuous. Take $H(y, p) = \|p\|^2$, which satisfies `hH` and `hconv`; $\varphi \equiv 0$ witnesses $c = \|p\|^2 = \overline{H}(p)$.
- **Junk values:** Test functions satisfy `ContDiff ℝ 1 φ`, so `gradient φ y` is everywhere the genuine gradient without fallback; `IsGLB` avoids junk `sSup` and `sInf`; `Classical.epsilon` in `almostPeriodicEffectiveHamiltonian` selects the unique cell constant under `hH`.
- **Readability:** Clear and idiomatic statement.
- **Mechanical warnings:** `mfg.py coherence` reported `1421 notes, 0 problems` with no warnings.

Verdict: PASS

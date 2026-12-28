# Fidelity Audit: Almost-Periodic-Effective-Hamiltonian-Even

- **Note:** `Almost-Periodic-Effective-Hamiltonian-Even` (`vault/PDEBase/HamiltonJacobi/Almost-Periodic-Effective-Hamiltonian-Even.md`)
- **Target:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_neg`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties` (`Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean`)
- **Specifications:** `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicCell.lean`, `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean`
- **Fingerprint:** `bfeaa04c733d35fce20522a37f1b1165b3bde260554b1b75ac1aeace821488a5`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications* (`literature/books/Tran2021/chapter-almostperiodic.tex`), Corollary 5.21 (`coro: AP H bar even`, lines 741–745) and standing assumptions `H AP periodic` and `H AP coercive` (lines 95–113).

## Premises from the source

1. **Standing assumptions of Chapter 5 (`chapter-almostperiodic.tex`, lines 95–113):**
   - `H AP periodic` (Definition 5.3): $H = H(y, p) \in C(\mathbb{R}^n \times \mathbb{R}^n)$ is almost periodic in $y$, meaning that for each $R > 0$, $\{H(\cdot + z, \cdot) : z \in \mathbb{R}^n\}$ is relatively compact in $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$.
   - `H AP coercive`: $\lim_{|p| \to \infty} H(y, p) = +\infty$ uniformly for $y \in \mathbb{R}^n$.
2. **Convexity and evenness (`chapter-almostperiodic.tex`, line 743):** For every $y \in \mathbb{R}^n$, $p \mapsto H(y, p)$ is convex and even ($H(y, -p) = H(y, p)$).
3. **Conclusion (`chapter-almostperiodic.tex`, line 744):** For every $p \in \mathbb{R}^n$, $\overline{H}(-p) = \overline{H}(p)$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` | `source` | Dimension of ambient Euclidean space `EuclideanSpace ℝ (Fin n)`. Covers $n \ge 0$; at $n = 0$ `-0 = 0` so equality holds trivially. |
| `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | `source` | Hamiltonian $H(y, p)$. |
| `hH.almostPeriodic : IsAlmostPeriodicInSpace H` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Definition 5.3 (`chapter-almostperiodic.tex`, lines 95–102 and line 107): bounded uniform continuity on `ℝⁿ × closedBall 0 R` for each `R > 0` and compactness of the closure of space-translates in the uniform norm. |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Uniform coercivity `H AP coercive` (`chapter-almostperiodic.tex`, line 111). |
| `hconv : ∀ y, ConvexOn ℝ Set.univ (H y)` | `source` | Convexity of $p \mapsto H(y, p)$ for every $y \in \mathbb{R}^n$ (`chapter-almostperiodic.tex`, line 743). |
| `heven : ∀ y p, H y (-p) = H y p` | `source` | Evenness of $p \mapsto H(y, p)$ for every $y \in \mathbb{R}^n$ (`chapter-almostperiodic.tex`, line 743). |
| `p : EuclideanSpace ℝ (Fin n)` | `source` | Momentum variable $p \in \mathbb{R}^n$ (`chapter-almostperiodic.tex`, line 744). |

## Constant and witness dependence

None: there are no existential constants or witnesses in the conclusion; it is an identity of values of the uniquely determined map `almostPeriodicEffectiveHamiltonian hH` at `-p` and `p`.

## Source vs. note and note vs. Lean

- **Source vs. note:** The note states Corollary 5.21 faithfully (`chapter-almostperiodic.tex`, lines 741–745), including convexity and evenness in $p$ and the inf-sup proof idea.
- **Note vs. Lean:** The Statement matches `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_neg` in `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean` verbatim across every binder, hypothesis, and the equality conclusion.

## Mathematical truth and proof sketch

Fix $p \in \mathbb{R}^n$. Under the involution $\varphi \mapsto -\varphi$, a function $\varphi : \mathbb{R}^n \to \mathbb{R}$ belongs to $C^1(\mathbb{R}^n) \cap \mathrm{BUC}(\mathbb{R}^n)$ if and only if $-\varphi$ does, and $D(-\varphi)(y) = -D\varphi(y)$. By `heven`,
$$H\bigl(y, -p + D(-\varphi)(y)\bigr) = H\bigl(y, -(p + D\varphi(y))\bigr) = H\bigl(y, p + D\varphi(y)\bigr)$$
for all $y \in \mathbb{R}^n$. Hence the level sets `{c : ℝ | ∃ φ ∈ C¹ ∩ BUC, ∀ y, H y (-p + gradient φ y) ≤ c}` and `{c : ℝ | ∃ φ ∈ C¹ ∩ BUC, ∀ y, H y (p + gradient φ y) ≤ c}` are identical. Applying Theorem 5.18 (`isGLB_almostPeriodicEffectiveHamiltonian_contDiff`) to `-p` and `p` and using uniqueness of the greatest lower bound yields $\overline{H}(-p) = \overline{H}(p)$.

## Vacuity, junk values, readability, and mechanical warnings

- **Vacuity:** Non-vacuous. Take $H(y, p) = \|p\|^2$, which satisfies `IsAlmostPeriodicCoerciveHamiltonian H`, `hconv`, and `heven`; then $\overline{H}(-p) = \|-p\|^2 = \|p\|^2 = \overline{H}(p)$.
- **Junk values:** No derivatives, integrals, suprema, infima, or divisions appear in the statement, and `almostPeriodicEffectiveHamiltonian hH` selects the unique cell constant under `hH`.
- **Readability:** Clear and idiomatic.
- **Mechanical warnings:** `mfg.py coherence` ran cleanly with `1421 notes, 0 problems` and no warnings.

Verdict: PASS

# Fidelity Audit: Almost-Periodic-Effective-Hamiltonian-Convex

- **Note:** `Almost-Periodic-Effective-Hamiltonian-Convex` (`vault/PDEBase/HamiltonJacobi/Almost-Periodic-Effective-Hamiltonian-Convex.md`)
- **Target:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.convexOn_almostPeriodicEffectiveHamiltonian`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties` (`Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean`)
- **Specifications:** `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicCell.lean`, `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean`
- **Fingerprint:** `09130875e820629a4cb23491b62ac7809377f8ae681e08862ee2e2d5a7bd3a8b`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications* (`literature/books/Tran2021/chapter-almostperiodic.tex`), Theorem 5.20 (`thm: AP H bar convex`, lines 733–737) and standing assumptions `H AP periodic` and `H AP coercive` (lines 95–113).

## Premises from the source

1. **Standing assumptions of Chapter 5 (`chapter-almostperiodic.tex`, lines 95–113):**
   - `H AP periodic` (Definition 5.3): $H = H(y, p) \in C(\mathbb{R}^n \times \mathbb{R}^n)$ is almost periodic in $y$, meaning that for each $R > 0$, $\{H(\cdot + z, \cdot) : z \in \mathbb{R}^n\}$ is relatively compact in $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$.
   - `H AP coercive`: $\lim_{|p| \to \infty} H(y, p) = +\infty$ uniformly for $y \in \mathbb{R}^n$.
2. **Convexity (`chapter-almostperiodic.tex`, line 735):** $p \mapsto H(y, p)$ is convex for every $y \in \mathbb{R}^n$.
3. **Conclusion (`chapter-almostperiodic.tex`, line 736):** $\overline{H}$ is convex on $\mathbb{R}^n$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` | `source` | Dimension of ambient Euclidean space `EuclideanSpace ℝ (Fin n)`. Covers $n \ge 0$; at $n = 0$ the domain is a singleton space where convexity holds trivially. |
| `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | `source` | Hamiltonian $H(y, p)$. |
| `hH.almostPeriodic : IsAlmostPeriodicInSpace H` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Definition 5.3 (`chapter-almostperiodic.tex`, lines 95–102 and line 107): bounded uniform continuity on `ℝⁿ × closedBall 0 R` for each `R > 0` and compactness of the closure of space-translates in the uniform norm. |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Uniform coercivity `H AP coercive` (`chapter-almostperiodic.tex`, line 111). |
| `hconv : ∀ y, ConvexOn ℝ Set.univ (H y)` | `source` | Convexity of $p \mapsto H(y, p)$ for every $y \in \mathbb{R}^n$ (`chapter-almostperiodic.tex`, line 735). |

## Constant and witness dependence

None: there are no existential constants or witnesses in the conclusion; `ConvexOn ℝ Set.univ (almostPeriodicEffectiveHamiltonian hH)` asserts convexity of the uniquely determined effective Hamiltonian on $\mathbb{R}^n$.

## Source vs. note and note vs. Lean

- **Source vs. note:** The note states Theorem 5.20 faithfully (`chapter-almostperiodic.tex`, lines 733–737). Note a minor internal cross-reference detail: the Proof idea cites `Almost-Periodic-Effective-Hamiltonian-AE-Formula`, which directly corresponds to Tran's one-line deduction from Corollary 5.19.
- **Note vs. Lean:** The Statement matches `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.convexOn_almostPeriodicEffectiveHamiltonian` in `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean` verbatim: `(hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y)) : ConvexOn ℝ Set.univ (almostPeriodicEffectiveHamiltonian hH)`.

## Mathematical truth and proof sketch

Let $p_1, p_2 \in \mathbb{R}^n$ and $a, b \ge 0$ with $a + b = 1$. For any $c_1, c_2 \in \mathbb{R}$ and bounded Lipschitz (or $C^1 \cap \mathrm{BUC}$) functions $v_1, v_2$ with $H(y, p_i + Dv_i(y)) \le c_i$ almost everywhere (or everywhere), set $v = a v_1 + b v_2$, which is bounded and Lipschitz (respectively $C^1 \cap \mathrm{BUC}$) with $Dv = a Dv_1 + b Dv_2$ almost everywhere. By convexity `hconv` at each $y$,
$$H\bigl(y, (a p_1 + b p_2) + Dv(y)\bigr) = H\bigl(y, a(p_1 + Dv_1(y)) + b(p_2 + Dv_2(y))\bigr) \le a H(y, p_1 + Dv_1(y)) + b H(y, p_2 + Dv_2(y)) \le a c_1 + b c_2$$
almost everywhere (respectively everywhere). By Corollary 5.19 (or Theorem 5.18), $\overline{H}(a p_1 + b p_2) \le a c_1 + b c_2$. Taking infima over $c_1, c_2$ yields $\overline{H}(a p_1 + b p_2) \le a \overline{H}(p_1) + b \overline{H}(p_2)$.

## Vacuity, junk values, readability, and mechanical warnings

- **Vacuity:** Non-vacuous. Take $H(y, p) = \|p\|^2$, which satisfies `IsAlmostPeriodicCoerciveHamiltonian H` and `hconv`; then $\overline{H}(p) = \|p\|^2$ is convex on $\mathbb{R}^n$.
- **Junk values:** No derivatives, integrals, suprema, infima, or divisions appear in the statement, and `almostPeriodicEffectiveHamiltonian hH` selects the unique cell constant under `hH`.
- **Readability:** Clear and idiomatic.
- **Mechanical warnings:** `mfg.py coherence` ran cleanly with `1421 notes, 0 problems` and no warnings.

Verdict: PASS

# Fidelity Audit: Almost-Periodic-Effective-Hamiltonian-Continuous

- **Note:** `Almost-Periodic-Effective-Hamiltonian-Continuous` (`vault/PDEBase/HamiltonJacobi/Almost-Periodic-Effective-Hamiltonian-Continuous.md`)
- **Target:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.continuous_almostPeriodicEffectiveHamiltonian`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties` (`Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean`)
- **Specifications:** `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicCell.lean`, `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean`
- **Fingerprint:** `f73dc942432a24cb67be9c7264d16a05f3274e9d78873e775e6b8900514e8a4b`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications* (`literature/books/Tran2021/chapter-almostperiodic.tex`), Theorem 5.15 (`thm: AP  H bar continuous`, statement lines 587–591, proof lines 593–612) and standing assumptions `H AP periodic` and `H AP coercive` (lines 95–113).

## Premises from the source

1. **Standing assumptions of Chapter 5 (`chapter-almostperiodic.tex`, lines 95–113):**
   - `H AP periodic` (Definition 5.3): $H = H(y, p) \in C(\mathbb{R}^n \times \mathbb{R}^n)$ is almost periodic in $y$, meaning that for each $R > 0$, $\{H(\cdot + z, \cdot) : z \in \mathbb{R}^n\}$ is relatively compact in $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$.
   - `H AP coercive`: $\lim_{|p| \to \infty} H(y, p) = +\infty$ uniformly for $y \in \mathbb{R}^n$.
2. **Conclusion (`chapter-almostperiodic.tex`, lines 589–590):** The corresponding effective Hamiltonian $\overline{H} : \mathbb{R}^n \to \mathbb{R}$ is continuous on $\mathbb{R}^n$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` | `source` | Ambient spatial dimension `EuclideanSpace ℝ (Fin n)`. Covers $n \ge 0$; at $n = 0$ the domain is a singleton space where continuity holds trivially. |
| `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | `source` | Hamiltonian $H(y, p)$. |
| `hH.almostPeriodic : IsAlmostPeriodicInSpace H` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Definition 5.3 (`chapter-almostperiodic.tex`, lines 95–102 and line 107): for every `R > 0`, restriction to `ℝⁿ × closedBall 0 R` is bounded and uniformly continuous and the closure of space-translates in the uniform norm is compact. |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` (field of `IsAlmostPeriodicCoerciveHamiltonian H`) | `source` | Uniform coercivity `H AP coercive` (`chapter-almostperiodic.tex`, line 111). |

## Constant and witness dependence

None: there are no existential constants or witnesses in the conclusion; continuity is a purely topological property of the uniquely determined map `almostPeriodicEffectiveHamiltonian hH : EuclideanSpace ℝ (Fin n) → ℝ`.

## Source vs. note and note vs. Lean

- **Source vs. note:** The note states Theorem 5.15 verbatim (`chapter-almostperiodic.tex`, lines 587–591) and explains in Fidelity that while the proof establishes a local modulus of continuity $\omega_R$ on each ball $B(0, R)$, the theorem statement itself asserts continuity on $\mathbb{R}^n$, matching the Lean target.
- **Note vs. Lean:** The Statement matches `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.continuous_almostPeriodicEffectiveHamiltonian` in `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean` exactly: `(hH : IsAlmostPeriodicCoerciveHamiltonian H) : Continuous (almostPeriodicEffectiveHamiltonian hH)`.

## Mathematical truth and proof sketch

Fix $R > 0$ and let $p, q \in B(0, R)$. By Corollary 5.14 (`cor: AP bound H bar`), $\overline{H}(p) \le \sup_y H(y, p) \le C_0(R)$, where $C_0(R)$ is bounded using `hH.almostPeriodic` on `closedBall 0 R`. For any $\delta \in (0, 1)$, let $w \in \mathrm{BUC}(\mathbb{R}^n)$ be a $\delta$-approximate corrector for $p$ satisfying $H(y, p + Dw) \le \overline{H}(p) + \delta$ in the viscosity sense. By `hH.coercive` (Lemma 1.32), $\|Dw\|_{L^\infty(\mathbb{R}^n)} \le C(R)$ independently of $p \in B(0, R)$ and $\delta \in (0, 1)$. By `hH.almostPeriodic`, $H$ is uniformly continuous on $\mathbb{R}^n \times \overline{B}(0, R + C(R) + 1)$ with some modulus $\omega_R$. Hence $H(y, q + Dw) \le \overline{H}(p) + \delta + \omega_R(\|p - q\|)$ in the viscosity sense, so by the inf-sup characterization (Theorem 5.13), $\overline{H}(q) \le \overline{H}(p) + \delta + \omega_R(\|p - q\|)$. Letting $\delta \to 0^+$ and reversing $p$ and $q$ yields $|\overline{H}(p) - \overline{H}(q)| \le \omega_R(\|p - q\|)$, establishing uniform continuity on every ball and hence continuity on $\mathbb{R}^n$.

## Vacuity, junk values, readability, and mechanical warnings

- **Vacuity:** Non-vacuous. Take $H(y, p) = \|p\|^2$, which satisfies `IsAlmostPeriodicCoerciveHamiltonian H` with $\overline{H}(p) = \|p\|^2$, continuous on $\mathbb{R}^n$.
- **Junk values:** Under `hH`, the predicate `IsAlmostPeriodicCellConstant H p` has a unique solution for every $p$, so `Classical.epsilon` selects the genuine effective Hamiltonian without fallback. No derivatives, integrals, or divisions occur in the conclusion.
- **Readability:** Direct and idiomatic statement.
- **Mechanical warnings:** `mfg.py coherence` ran cleanly with `1421 notes, 0 problems` and no warnings.

Verdict: PASS

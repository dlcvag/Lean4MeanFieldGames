# Fidelity audit: `Effective-Hamiltonian-Large-Time-Periodic`

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Large-Time-Periodic.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:63-75`, proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:293-321`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.json`)
- **Sources:** none (`sources: []`; background context is Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Theorem 4.12, lines 804–819)
- **Fingerprint:** `de6135d9f567a5e0ea50cd68454a39a8be1a190098a9dc19cbfebc1ceb2974d8`

Verdict: PASS
Rechecked on 13 December 2026 (following commit `97adb47c8` on `fix/tran-objections-c`): the Lean statement and challenge signature are unchanged, and both grounds of the earlier FAIL at `eb70a9e8` have been resolved. The note now sets `sources: []`, carries `"project-lemma"` in `tags`, opens `## Fidelity` with `Project lemma: no printed source.`, explicitly discloses in `## Fidelity` item 2 (with the concrete non-coercive example `H(y, q) = sin(2π y₁)`) that `hH.coercive` is unused and that both `IsPeriodicCoerciveHamiltonian` and the zero initial datum `w(0, ·) = 0` are kept as a restricted specialization matching Tran Chapter 4 and `Effective-Hamiltonian-Large-Time-Existence`, and both the challenge and Lean docstrings state plainly that it is a project lemma with no printed source and that coercivity is unused.

## Premises from the source context (reconstructed before reading Lean)

In Tran (2021), Chapter 4 (`literature/books/Tran2021/chapter-periodic.tex`, lines 32, 71–78, 804–819):
- **Standing assumptions (lines 32, 71–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous, $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`), and uniformly coercive in $p$ (`\eqref{H coercive}`).
- **Theorem 4.12 (`thm:H bar large time average`, lines 804–819):** Under `\eqref{H periodic}` and `\eqref{H coercive}`, fix $p \in \mathbb{R}^n$ and consider $w_t + H(y, p + Dw) = 0$ in $\mathbb{T}^n \times (0, \infty)$ with $w(y, 0) = 0$ on $\mathbb{T}^n$. Let $w$ be the unique viscosity solution; then $\lim_{t \to \infty} w(y, t)/t = -\overline{H}(p)$ uniformly on $\mathbb{T}^n$.
- **Project-lemma status:** Tran poses Theorem 4.12 directly on $\mathbb{T}^n$ and does not state a periodicity theorem on $\mathbb{R}^n$. This lemma is a project-level bridge proving that any space-time Lipschitz viscosity solution on $(0, \infty) \times \mathbb{R}^n$ with zero initial datum is $\mathbb{Z}^n$-periodic in $y$ for $t \ge 0$, specialized to `IsPeriodicCoerciveHamiltonian` and zero initial data for its use with Theorem 4.12. Under `plan.md` section 7 (22 November 2026 ruling on project lemmas and restricted statements), it may be approved because it carries `"project-lemma"` with `sources: []`, discloses plainly that no source prints it and that coercivity and zero initial data are restrictions kept for its single use, and is verified by an independent proof sketch below.

## Binder and hypothesis table

Every binder, hypothesis, conclusion quantifier, and field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` in `IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:63-75`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Ambient spatial dimension of $\mathbb{R}^n$ (includes $n = 0$). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | ruled (plan.md, section 7) | Project-lemma Hamiltonian on $\mathbb{R}^n \times \mathbb{R}^n$ matching Tran Chapter 4's setting (22 November 2026 ruling on project lemmas). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `continuous : Continuous (Function.uncurry H)` | ruled (plan.md, section 7) | Joint continuity of $H$, used with `periodic` for boundedness and uniform continuity on $\mathbb{R}^n \times B(0, R)$ (22 November 2026 ruling on project lemmas). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `periodic : ∀ (k : Fin n → ℤ) (y p), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | ruled (plan.md, section 7) | $\mathbb{Z}^n$-periodicity of $H$ in $y$, used for translation invariance of the PDE and compactness on $[0, 1]^n$ (22 November 2026 ruling on project lemmas). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | ruled (plan.md, section 7) | Unused by the proof once `hw_lip` is assumed; kept as a restricted specialization matching Tran Chapter 4's `IsPeriodicCoerciveHamiltonian` bundle and `Effective-Hamiltonian-Large-Time-Existence`, plainly disclosed in `## Fidelity` item 2 and the challenge/Lean docstrings (22 November 2026 ruling on restricted statements and project lemmas). |
| `(p : EuclideanSpace ℝ (Fin n))` | ruled (plan.md, section 7) | Fixed momentum shift $p \in \mathbb{R}^n$ of the cell evolution (22 November 2026 ruling on project lemmas). |
| `{w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | ruled (plan.md, section 7) | Candidate solution on $\mathbb{R} \times \mathbb{R}^n$ (22 November 2026 ruling on project lemmas). |
| `(hw_lip : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t ≥ 0, ∀ s ≥ 0, ∀ x y, abs (w (t, x) - w (s, y)) ≤ L * ‖x - y‖ + C * abs (t - s))` | ruled (plan.md, section 7) | Space-time Lipschitz regularity of $w$ on $[0, \infty) \times \mathbb{R}^n$, placing $w$ in the uniqueness class of `cauchy_unique_of_lipschitz` (22 November 2026 ruling on project lemmas). |
| `(hw_sol : IsViscositySolution (Ioi 0) (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)` | ruled (plan.md, section 7) | Viscosity solution of $w_t + H(y, p + Dw) = 0$ on $(0, \infty) \times \mathbb{R}^n$ (22 November 2026 ruling on project lemmas). |
| `(hw0 : ∀ y, w (0, y) = 0)` | ruled (plan.md, section 7) | Zero initial datum of Theorem 4.12; restricted specialization of general bounded Lipschitz $\mathbb{Z}^n$-periodic initial data, plainly disclosed in `## Fidelity` item 2 (22 November 2026 ruling on restricted statements and project lemmas). |
| `(k : Fin n → ℤ)`, `(t : ℝ)`, `(0 ≤ t)`, `(y : EuclideanSpace ℝ (Fin n))` | ruled (plan.md, section 7) | Conclusion quantifiers stating $\mathbb{Z}^n$-periodicity $w(t, y + k) = w(t, y)$ for all $t \ge 0$ and $y \in \mathbb{R}^n$ (22 November 2026 ruling on project lemmas). |

No `excess` hypotheses appear under the corrected project-lemma and restricted-statement documentation.

## Independent proof sketch (for the project lemma)

Fix $k \in \mathbb{Z}^n$, and let $s = (k_1, \dots, k_n) \in \mathbb{R}^n$. Define $v(t, y) := w(t, y + s)$. Because $H$ is $\mathbb{Z}^n$-periodic in its first argument and the spatial translation $y \mapsto y + s$ has identity Fréchet derivative, a $C^1$ test function $\varphi$ touches $v$ from above (or below) at $(t_0, y_0)$ iff $(t, y) \mapsto \varphi(t, y - s)$ touches $w$ from above (or below) at $(t_0, y_0 + s)$ with the same time derivative and spatial gradient, so $v$ is again a viscosity solution of $v_t + H(y, p + Dv) = 0$ on $(0, \infty) \times \mathbb{R}^n$. Since translation preserves Euclidean distances, $v$ satisfies the exact same space-time Lipschitz bound with constants $(L, C)$ on $[0, \infty) \times \mathbb{R}^n$, and $v(0, y) = w(0, y + s) = 0 = w(0, y)$ for all $y \in \mathbb{R}^n$. Because $H$ is jointly continuous and $\mathbb{Z}^n$-periodic in $y$, the shifted Hamiltonian $(y, q) \mapsto H(y, p + q)$ is bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$ (by compactness of $[0, 1]^n \times \overline{B}(0, R)$). By uniqueness among Lipschitz viscosity solutions (`cauchy_unique_of_lipschitz`), $v(t, y) = w(t, y)$ for every $t \ge 0$ and $y \in \mathbb{R}^n$, i.e. $w(t, y + s) = w(t, y)$.

## Constants, witnesses, vacuity, and mechanical checks

- **Constants and witness dependencies:** No existential witnesses or constants appear in the conclusion.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Large-Time-Periodic.md`, `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:63-75`, and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:293-304`.
- **Project-lemma and restricted-statement compliance (`plan.md` section 7):** `tags` includes `"project-lemma"`, `sources` is `[]`, `## Statement` explicitly names `Periodic-Coercive-Hamiltonian` and $w(0, y) = 0$ and is true as written, `## Fidelity` plainly discloses both the absence of a printed source and the unused coercivity / zero-datum specialization, and both challenge and Lean docstrings match.
- **Vacuity and junk values:** Non-vacuous ($H(y, q) = \|q\|^2$, $p = 0$, $w = 0$; more generally `Effective-Hamiltonian-Large-Time-Existence` constructs a witness for every `IsPeriodicCoerciveHamiltonian H` and `p`); conclusion holds for $t \ge 0$ only; no integrals, suprema, infima, or division appear.
- **Challenge configuration and mechanical warnings:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution` is listed in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.json` with standard `permitted_axioms`; `mfg.py coherence` reports `1462 notes, 0 problems` with zero mechanical warnings for this note.

## Verdict

Theorem verdict: **PASS**.

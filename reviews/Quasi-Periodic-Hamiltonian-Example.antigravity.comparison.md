# Fidelity audit: `Quasi-Periodic-Hamiltonian-Example`

- **Note:** `vault/PDEBase/HamiltonJacobi/Quasi-Periodic-Hamiltonian-Example.md`
- **Lean declarations:**
  - `PDEBase.HamiltonJacobi.example_quasiperiodic_isAlmostPeriodicInSpace`
  - `PDEBase.HamiltonJacobi.example_quasiperiodic_coercive`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicHamiltonian.lean` (lines 25–42) and `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicHamiltonian.json`
- **Implementation:** `lean/PDEBase/HamiltonJacobi/AlmostPeriodicHamiltonian.lean` (lines 282–323)
- **Fingerprint:** `b776578a6b4a7a76013b295b8ac0a62cbfc6225717e62be816d5e856f6be0fff`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Example 5.4 (`chapter-almostperiodic.tex`, lines 115–123), with Definition 5.3 (`def: almost periodic H`, lines 95–102) and basic assumptions `\eqref{H AP periodic}`–`\eqref{H AP coercive}` (lines 105–112).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `chapter-almostperiodic.tex` (lines 95–123):
- **Definition 5.3 (`def: almost periodic H`, lines 95–102):** For $H = H(y, p) \in C(\mathbb{R}^n \times \mathbb{R}^n)$, $H$ is almost periodic in $y$ if for each $R > 0$, the family $\{H(\cdot + z, \cdot) : z \in \mathbb{R}^n\}$ is relatively compact in $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$.
- **Basic assumptions (lines 105–112):**
  - `\eqref{H AP periodic}`: $H$ is almost periodic in $y$ in the sense of Definition 5.3.
  - `\eqref{H AP coercive}`: $\lim_{\lvert p \rvert \to \infty} H(y, p) = +\infty$ uniformly for $y \in \mathbb{R}^n$.
- **Example 5.4 (lines 115–123):** Take $n = 1$ and
  $$H(y, p) = \lvert p \rvert - \bigl(2 - \cos y - \cos(\sqrt{2}\, y)\bigr) \qquad \text{for all } (y, p) \in \mathbb{R} \times \mathbb{R}.$$
  Then $H$ is coercive in $p$, and quasi-periodic hence almost periodic in $y$, so $H$ satisfies `\eqref{H AP periodic}` and `\eqref{H AP coercive}`.

## Binder and hypothesis audit

Neither theorem takes any outer parameters or hypotheses, matching Tran's concrete $n = 1$ Example 5.4. The bound variables inside the two statements are:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `y` (in `example_quasiperiodic_isAlmostPeriodicInSpace`) | `y : EuclideanSpace ℝ (Fin 1)` | source | Spatial variable $y \in \mathbb{R}$ (with $n = 1$ fixed; coordinate accessed via `y 0`, explicit Euclidean setting per section 14). |
| `p` (in `example_quasiperiodic_isAlmostPeriodicInSpace`) | `p : EuclideanSpace ℝ (Fin 1)` | source | Momentum variable $p \in \mathbb{R}$ (with $n = 1$ fixed; `‖p‖` equals $\lvert p_0 \rvert$). |
| `p` (in `example_quasiperiodic_coercive`) | `p : EuclideanSpace ℝ (Fin 1)` | source | Momentum variable tending to $\infty$ along `Filter.comap norm Filter.atTop`, matching $\lvert p \rvert \to \infty$ in `\eqref{H AP coercive}`. |
| `y` (in `example_quasiperiodic_coercive`) | `y : EuclideanSpace ℝ (Fin 1)` | source | Spatial variable over which `⨅ y` is taken to express uniform coercivity in $y \in \mathbb{R}$ in `\eqref{H AP coercive}`. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- Neither conclusion introduces existential constants or witnesses; both are concrete statements about the fixed 1D Hamiltonian $H(y, p) = \lVert p \rVert - (2 - \cos(y_0) - \cos(\sqrt{2}\, y_0))$.
- `PDEBase.HamiltonJacobi.IsAlmostPeriodicInSpace` (`lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean:50–56`): states that for every $R > 0$, there exists $h \in C_b(\mathbb{R}^n \times \overline{B}(0, R))$ agreeing with $H$ on $\mathbb{R}^n \times \overline{B}(0, R)$ that is `UniformContinuous` and whose family of space-translates `Set.range (translateInSpace h)` has compact closure in $C_b(\mathbb{R}^n \times \overline{B}(0, R))$. Since $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$ is a closed subspace of $C_b(\mathbb{R}^n \times \overline{B}(0, R))$ and translates of a uniformly continuous function are uniformly continuous, this matches Definition 5.3 (`def: almost periodic H`) and implies global continuity $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ because the balls $\mathbb{R}^n \times B(0, R)$ cover $\mathbb{R}^n \times \mathbb{R}^n$.
- `Filter.Tendsto ... (Filter.comap norm Filter.atTop) Filter.atTop` with `⨅ y`: for every fixed $p$, since $\cos(y_0) \ge -1$ and $\cos(\sqrt{2}\, y_0) \ge -1$, we have $H(y, p) \ge \lVert p \rVert - 4$ for all $y \in \mathbb{R}$, so the family is nonempty and bounded below. Thus `⨅ y` is the genuine real infimum (never Lean's junk value `0`), and `⨅ y, H(y, p) → +∞` as `‖p‖ → +∞` is logically equivalent to $\lim_{\lvert p \rvert \to \infty} H(y, p) = +\infty$ uniformly in $y \in \mathbb{R}$.
- On `EuclideanSpace ℝ (Fin 1)`, `‖p‖ = abs (p 0)`, so `‖p‖ - (2 - Real.cos (y 0) - Real.cos (Real.sqrt 2 * y 0))` matches $\lvert p \rvert - (2 - \cos y - \cos(\sqrt{2}\, y))$ verbatim.
- Quasi-periodicity itself is used in Tran only as an informal reason why $H$ is almost periodic in $y$; proving the two standing assumptions `\eqref{H AP periodic}` and `\eqref{H AP coercive}` directly (and disclosing this in `## Fidelity`) is faithful.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Both theorems have no hypotheses. The infimum `⨅ y` in part 2 is bounded below by $\lVert p \rVert - 4$ (genuine infimum, not junk `0`), and both conclusions are non-trivial (e.g., $H(y, p) = -\lVert p \rVert$ fails part 2, and $H(y, p) = \lVert p \rVert + y_0$ fails part 1).
- **Challenge/implementation match:** `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicHamiltonian.lean:25–42` matches `lean/PDEBase/HamiltonJacobi/AlmostPeriodicHamiltonian.lean:282–314` and `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicHamiltonian.json`.
- **Vault note accuracy:** The note's statement, why-it-matters (including Theorem 5.10), proof idea (including period $\sqrt{2}\pi$ for $\cos(\sqrt{2} y)$), fidelity section (Example 5.4, lines 115–123, basic assumptions lines 105–113), and vacuity check all accurately match the Lean declarations and Tran (2021).
- **Coherence:** `mfg.py coherence` on this branch reports `1193 notes, 0 problems`.

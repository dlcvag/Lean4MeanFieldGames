# Fidelity audit: `Cauchy-Existence-Perron-Given-Constants`

- **Note:** `vault/PDEBase/HamiltonJacobi/Cauchy-Existence-Perron-Given-Constants.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_constants` (`Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:38-52`, proved in `lean/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:130-144`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData` (`Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.json`)
- **Source cited (background/setting):** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`, Theorem 1.34 (lines 1701–1714), Theorem 1.36 (lines 1814–1871), and Remark 1.37 (lines 1874–1909).
- **Fingerprint:** `49dcbee65354d3a2bc8a211d2a6031aaa63d1b8d74b5a7b76b08798a8bcb9a43`

Verdict: PASS
Rechecked on 13 December 2026 (following commit `97adb47c8` on `fix/tran-objections-c`): the Lean statement and challenge are unchanged, and both grounds of the earlier FAIL at `d997c519` have been resolved. The note now carries the `project-lemma` tag, opens `## Fidelity` with the plain disclosure that no printed source states this result, accurately describes Tran's proof of Theorem 1.36 (Steps 1–3 and Exercise `exe:step3`) in contrast with the project's Lipschitz-in-$x$ Perron construction, and the challenge and Lean docstrings match the corrected note.

## Premises from the source (reconstructed before reading Lean)

In Tran (2021), Chapter 1 (`literature/books/Tran2021/chapter1-HJ.tex`):
- **Standing assumptions for Perron's method (lines 1680–1695, repeated lines 1805–1812):**
  - `\eqref{con:H-coercive}`: $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for every $R > 0$, and $\lim_{|p| \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$.
  - `\eqref{con:u-0-Perron}`: $u_0 \in C^1(\mathbb{R}^n)$ and $\|u_0\|_{C^1(\mathbb{R}^n)} < \infty$ (both $u_0$ and $Du_0$ bounded on $\mathbb{R}^n$).
  - From these, line 1695 extracts $C_0 > 0$ with $|H(x, Du_0(x))| \le C_0$ for all $x \in \mathbb{R}^n$ and builds barriers $\varphi_1 = u_0 - C_0 t$, $\varphi_2 = u_0 + C_0 t$.
- **Theorem 1.34 (`Perron method for Cauchy problem`, lines 1701–1714):** Assumes `\eqref{con:H-coercive}` and `\eqref{con:u-0-Perron}`, defines $u$ as the supremum of continuous subsolutions between $\varphi_1$ and $\varphi_2$, and concludes $u$ is a viscosity solution (noting at lines 1722–1723 that $u$ might be discontinuous).
- **Theorem 1.36 (`priori estimate without Bernstein's method`, lines 1814–1871):** Assumes `\eqref{con:H-coercive}`, `\eqref{con:u-0-Perron}`, and `\eqref{con:H-Lip}`; concludes existence and uniqueness of a space-time Lipschitz viscosity solution. Step 1 takes the barriers $u_0 \mp C_0 t$ from Theorem 1.34 (with misprint $u_0 - C_0 t$ on the right at line 1836, row 26 of `paper_registry/misprints/Tran2021.md`); Step 2 uses the comparison principle under `\eqref{con:H-Lip}` for the time Lipschitz bound $C_0$; Step 3 omits the spatial Lipschitz proof as Exercise `exe:step3` (lines 1922–1924).
- **Remark 1.37 (lines 1874–1909):** Drops `\eqref{con:H-Lip}` via a truncation $\tilde H$ for $|p| \ge 2C$.
- **Project-lemma status:** No printed source states a theorem taking caller-supplied constants $(C_0, L)$, merely continuous $H$, unbounded $u_0 \in C^1$, and coercivity only at level $C_0$ ($\|p\| \ge L \implies H(x, p) \ge C_0$) to produce a viscosity solution with explicit joint Lipschitz bound $L\|x - y\| + C_0|t - s|$. Under `plan.md` section 7 (22 November 2026 ruling on project lemmas), this may be approved because the note carries `"project-lemma"` in `tags`, states plainly in `## Fidelity` that no printed source states this result, and an independent proof sketch is given below.

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_constants` (`Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:38-52`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | standing | Ambient spatial dimension of $\mathbb{R}^d$ (includes $d = 0$). |
| `{H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$ with momentum as a continuous linear functional. |
| `(hH_cont : Continuous (Function.uncurry H))` | ruled (plan.md, section 7) | Continuity of $H$ (project lemma weakening Tran's `con:H-coercive` BUC requirement; 22 November 2026 ruling on project lemmas). |
| `{u₀ : EuclideanSpace ℝ (Fin d) → ℝ}` | source | Initial datum $u_0$ at $t = 0$. |
| `(hu₀ : ContDiff ℝ 1 u₀)` | source | Regularity $u_0 \in C^1(\mathbb{R}^d)$ (`con:u-0-Perron`, line 1690; boundedness of $u_0$ is dropped). |
| `{C₀ L : ℝ}` | ruled (plan.md, section 7) | Caller-supplied time-barrier constant $C_0$ and spatial Lipschitz/coercivity threshold $L$ (22 November 2026 ruling on project lemmas). |
| `(hC₀ : 0 ≤ C₀)` | ruled (plan.md, section 7) | Nonnegativity of $C_0$ (automatically entailed by `hH_u₀` evaluated at $x = 0$; 22 November 2026 ruling on project lemmas). |
| `(hL : 0 ≤ L)` | ruled (plan.md, section 7) | Nonnegativity of $L$ (entailed by `hLip` for $d \ge 1$; standard convention at $d = 0$; 22 November 2026 ruling on project lemmas). |
| `(hH_u₀ : ∀ x, abs (H x (fderiv ℝ u₀ x)) ≤ C₀)` | source | Barrier bound `abs (H x (Du₀ x)) ≤ C₀` from `chapter1-HJ.tex:1695` (`fderiv` is genuine by `hu₀`). |
| `(hLip : ∀ x y, abs (u₀ x - u₀ y) ≤ L * ‖x - y‖)` | ruled (plan.md, section 7) | Explicit $L$-Lipschitz bound on $u_0$ (replacing qualitative bounded gradient; 22 November 2026 ruling on project lemmas). |
| `(hLcoer : ∀ x p, L ≤ ‖p‖ → C₀ ≤ H x p)` | ruled (plan.md, section 7) | Coercivity of $H$ at level $C_0$ beyond radius $L$ (strictly weaker than Tran's global coercivity `con:H-coercive`; 22 November 2026 ruling on project lemmas). |

No `excess` hypotheses appear in the statement.

## Independent proof sketch (for the project lemma)

Set $\varphi_1(t, x) = u_0(x) - C_0 t$ and $\varphi_2(t, x) = u_0(x) + C_0 t$. Since $u_0 \in C^1$ and $|H(x, Du_0(x))| \le C_0$, $\varphi_1$ is a classical viscosity subsolution and $\varphi_2$ is a classical viscosity supersolution of $\partial_t U + H(x, D_x U) = 0$ on $(0, \infty) \times \mathbb{R}^d$, and both are $L$-Lipschitz in $x$. Let $\mathcal{F}$ be the set of continuous viscosity subsolutions $v$ on $(0, \infty) \times \mathbb{R}^d$ satisfying $\varphi_1 \le v \le \varphi_2$ and $|v(t, x) - v(t, y)| \le L\|x - y\|$ for all $t > 0$. Since $\varphi_1 \in \mathcal{F}$ and $\mathcal{F}$ is bounded above pointwise by $\varphi_2$, the pointwise supremum $U(t, x) = \sup_{v \in \mathcal{F}} v(t, x)$ for $t > 0$, extended by $U(0, x) = u_0(x)$, is finite, $L$-Lipschitz in $x$, and satisfies $\varphi_1 \le U \le \varphi_2$. Time-translation closure of $\mathcal{F}$ — for $h > 0$, both $\max(\varphi_1(t, x), v(t + h, x) - C_0 h)$ and the glued function equal to $\varphi_1(t, x)$ on $(0, h]$ and $\max(\varphi_1(t, x), v(t - h, x) - C_0 h)$ on $(h, \infty)$ lie in $\mathcal{F}$ (the latter is continuous at $t = h$ since $v(t - h, x) - C_0 h \le u_0(x) + C_0(t - h) - C_0 h \to \varphi_1(h, x)$, and any test function touching it from above at $t = h$ touches $\varphi_1$ from above) — gives $|U(t, x) - U(s, x)| \le C_0 |t - s|$ for $t, s > 0$, and the barriers extend this to $t, s \ge 0$, yielding the joint Lipschitz bound $L\|x - y\| + C_0|t - s|$ and continuity on $[0, \infty) \times \mathbb{R}^d$. By stability of viscosity subsolutions under suprema, $U$ is a viscosity subsolution on $(0, \infty) \times \mathbb{R}^d$. For the supersolution property, if $\psi \in C^1$ touches $U$ from below at $(t_0, x_0)$ ($t_0 > 0$) with $\psi_t(t_0, x_0) + H(x_0, D_x \psi(t_0, x_0)) < 0$, then $U(t_0, x_0) < \varphi_2(t_0, x_0)$ (otherwise $\psi$ touches the supersolution $\varphi_2$ from below); the $C_0$-time-Lipschitz bound of $U$ implies $\psi_t(t_0, x_0) \ge -C_0$, so $H(x_0, D_x \psi(t_0, x_0)) < C_0$, whence $\|D_x \psi(t_0, x_0)\| < L$ by `hLcoer` (already impossible if $L = 0$, and for $L > 0$ ensuring $\|D_x \psi\| \le L$ on a small neighborhood of $(t_0, x_0)$). A standard small Perron bump $\max(U, \psi + \varepsilon)$ supported in that neighborhood belongs to $\mathcal{F}$ and strictly exceeds $U$ at $(t_0, x_0)$, contradiction.

## Constants, witnesses, vacuity, and mechanical checks

- **Constants and witnesses:** The conclusion existentially yields a solution `U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` whose space and time Lipschitz constants are explicitly the caller-supplied `L` and `C₀` (no hidden constants).
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Cauchy-Existence-Perron-Given-Constants.md`, `Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:38-52`, and `lean/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:130-144`.
- **Project-lemma compliance (`plan.md` section 7):** Front matter `tags` includes `"project-lemma"`; `## Fidelity` opens plainly with `No printed source states this result; it is a project lemma.` and accurately accounts for Tran's Theorem 1.36 (Steps 1–3, Exercise `exe:step3`, misprint row 26) and the project's Lipschitz-in-$x$ Perron proof.
- **Vacuity and junk values:** Non-vacuous: $H(x, p) = \|p\|$, $u_0(x) = \langle a, x \rangle$ with $\|a\| = 1$, $C_0 = 1$, $L = 1$ gives $U(t, x) = \langle a, x \rangle - t$ (also valid at $d = 0$, $L = 0$, $C_0 = 0$). Since `hu₀ : ContDiff ℝ 1 u₀`, `fderiv ℝ u₀ x` is always a genuine Fréchet derivative, and `IsViscositySolution` uses globally $C^1$ test functions; no integral, supremum, or division appears in the statement.
- **Challenge configuration:** Listed in `Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `1462 notes, 0 problems`, and there is no zero-argument `Prop` in the statement's closure.

## Verdict

Theorem verdict: **PASS**.

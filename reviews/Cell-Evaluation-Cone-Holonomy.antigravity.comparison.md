# Fidelity audit: `Cell-Evaluation-Cone-Holonomy`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Cell-Evaluation-Cone-Holonomy.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.isPeriodicContinuousOnBall_grad_inner`, `PDEBase.HamiltonJacobi.grad_inner_mem_evalConeZero`, `PDEBase.HamiltonJacobi.linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero` (`Challenges/PDEBase/HamiltonJacobi/EvaluationCones.lean:61-93`, proved in `lean/PDEBase/HamiltonJacobi/EvaluationCones.lean:630-691`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EvaluationCones` (`Challenges/PDEBase/HamiltonJacobi/EvaluationCones.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-convextorus.tex`, Proposition 6.7 (`prop: further on dual of G0`, statement lines 408–413, proof lines 416–425; setup lines 105–109, 315–333)
- **Fingerprint:** `cf2eade28051309ad7cf18389e5062fa839791481a9dc920735033a6720e59c2`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 6 (`chapter-convextorus.tex`):
- **Setup (lines 105–109, 315–333):** Fix $h > 0$. Let $\mathcal{G}_0 = \{\phi \in C(\mathbb{T}^n \times \overline{B}_h) : \exists u \in C(\mathbb{T}^n),\, H_\phi(y, Du) \le 0 \text{ in } \mathbb{T}^n\}$ and $\mathcal{G}_0' = \{\mu \in \mathcal{R} : \langle \mu, f \rangle \ge 0 \text{ for all } f \in \mathcal{G}_0\}$, where $\mathcal{R}$ is the space of Radon measures on $\mathbb{T}^n \times \overline{B}_h$.
- **Proposition 6.7 (`prop: further on dual of G0`, lines 408–425):** For every $\mu \in \mathcal{G}_0'$ and every $\psi \in C^2(\mathbb{T}^n)$,
  $$\int_{\mathbb{T}^n \times \overline{B}_h} v \cdot D\psi(y)\,d\mu(y, v) = 0.$$
  In the proof (lines 416–425), Tran sets $\phi(y, v) = v \cdot D\psi(y) \in C(\mathbb{T}^n \times \overline{B}_h)$, observes $(\pm\phi, \pm\psi) \in \mathcal{F}_0$ so $\pm\phi \in \mathcal{G}_0$, and concludes $\langle \mu, \pm\phi \rangle \ge 0$, hence $\langle \mu, \phi \rangle = 0$.

## Binder and hypothesis table

Every binder and hypothesis across `isPeriodicContinuousOnBall_grad_inner`, `grad_inner_mem_evalConeZero`, and `linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` (all three) | `standing` | Ambient dimension $n$ of $\mathbb{T}^n$ and $\mathbb{R}^n$ (lines 17, 105, 411); also valid at $n = 0$. |
| `isPeriodicContinuousOnBall_grad_inner`: `(h : ℝ)` | `ruled` | Any real radius $h$ (generalizing $h > 0$ of line 105 since $(y, v) \mapsto \langle v, \nabla\psi(y)\rangle$ is continuous on all of $\mathbb{R}^n \times \mathbb{R}^n$); permitted by section 14 of `plan.md`, proof sketch below. |
| `grad_inner_mem_evalConeZero` & `linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero`: `{h : ℝ}`, `(hh : 0 < h)` | `source` | Positive control-ball radius $h > 0$ (line 105), ensuring `closedBall 0 h` is nonempty and compact so `evalHamiltonian` is a genuine maximum. |
| `{ψ : EuclideanSpace ℝ (Fin n) → ℝ}`, `(hψ : ContDiff ℝ 2 ψ)`, `(hψ_per : AnalysisBase.Domains.IsPeriodic ψ)` (all three) | `source` | Periodic $C^2$ test function $\psi \in C^2(\mathbb{T}^n)$ (lines 411, 417). |
| `linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero`: `(Λ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ)` | `ruled` | Generalizes integration against a Radon measure $\mu \in \mathcal{R}$ (lines 130–138, 409) to an arbitrary real-linear functional on $\mathcal{C}_h$ without requiring continuity or Riesz–Markov; permitted by section 14 of `plan.md`, proof sketch below. |
| `linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero`: `(hΛ : ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalConeZero h → 0 ≤ Λ f)` | `source` | Dual-cone nonnegativity $\Lambda(f) \ge 0$ on $\mathcal{G}_0$ ($\mu \in \mathcal{G}_0'$, lines 332, 409). |

## Proof sketch for the section 14 generalizations

1. **`isPeriodicContinuousOnBall_grad_inner` for all $h \in \mathbb{R}$:** Since $\psi \in C^2(\mathbb{R}^n)$, $\nabla\psi : \mathbb{R}^n \to \mathbb{R}^n$ is continuous and $\mathbb{Z}^n$-periodic (as differentiating $\psi(y + k) = \psi(y)$ gives $\nabla\psi(y + k) = \nabla\psi(y)$). Thus $f_\psi(y, v) = \langle v, \nabla\psi(y)\rangle$ is continuous on $\mathbb{R}^n \times \mathbb{R}^n$ (hence on $\mathbb{R}^n \times \overline{B}_h$ for every $h \in \mathbb{R}$) and $\mathbb{Z}^n$-periodic in $y$.
2. **`linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero` for any $\mathbb{R}$-linear $\Lambda : \mathcal{C}_h \to \mathbb{R}$:** Given $h > 0$, $\overline{B}_h$ is nonempty and compact, and for every $y \in \mathbb{R}^n$, $H_{f_\psi}(y, \nabla\psi(y)) = \max_{\|v\| \le h} (\langle \nabla\psi(y), v\rangle - \langle v, \nabla\psi(y)\rangle) = 0$. Since $\psi \in C^1(\mathbb{R}^n)$ is continuous and $\mathbb{Z}^n$-periodic, $\psi$ is a static viscosity subsolution of $H_{f_\psi}(y, D\psi) \le 0$ on $\mathbb{R}^n$, so $(f_\psi, \psi) \in \mathcal{F}_0$ and $f_\psi \in \mathcal{G}_0$. Replacing $\psi$ by $-\psi$ yields $-f_\psi = f_{-\psi} \in \mathcal{G}_0$. By `hΛ` and $\mathbb{R}$-linearity of $\Lambda$, $\Lambda(f_\psi) \ge 0$ and $-\Lambda(f_\psi) = \Lambda(-f_\psi) \ge 0$, whence $\Lambda(f_\psi) = 0$. Any Radon measure $\mu \in \mathcal{G}_0'$ induces such an $\mathbb{R}$-linear functional $f \mapsto \int_{\mathbb{T}^n \times \overline{B}_h} f\,d\mu$ on $\mathcal{C}_h$, recovering Tran Proposition 6.7 directly.

## Constants and witness dependencies

- None of the three conclusions introduces existential constants or witnesses.

## Comparison checks

- **Source against note:** Faithful. Directly formalizes Tran (2021) Proposition 6.7 (`prop: further on dual of G0`, `chapter-convextorus.tex`, lines 408–425), transparently generalizing from Radon measures to arbitrary $\mathbb{R}$-linear functionals nonnegative on $\mathcal{G}_0$ (strictly stronger and independent of Riesz–Markov) and exposing both the membership $\pm f_\psi \in \mathcal{G}_0$ from the proof and the subspace membership `isPeriodicContinuousOnBall_grad_inner`.
- **Note against Lean:** Exact match across `vault/PDEBase/HamiltonJacobi/Cell-Evaluation-Cone-Holonomy.md`, `Challenges/PDEBase/HamiltonJacobi/EvaluationCones.lean:61-93`, and `lean/PDEBase/HamiltonJacobi/EvaluationCones.lean:630-691`.
- **Vacuity and junk values:** Non-vacuous and non-trivial: for $h = 1$, $\Lambda(f) = f(0, 0)$ (or $\int_{[0, 1]^n} f(y, 0)\,dy$) is a nonzero $\mathbb{R}$-linear functional on $\mathcal{C}_h$ nonnegative on $\mathcal{G}_0$ (since for $(\varphi, u) \in \mathcal{F}_0$, $u$ is Lipschitz and at a.e. $y$ taking $v = 0 \in \overline{B}_h$ in $H_\varphi(y, \nabla u(y)) \le 0$ gives $\varphi(y, 0) \ge 0$, hence everywhere by continuity), while $f \mapsto f(0, e_0)$ is not nonnegative on $\mathcal{G}_0$ and fails to annihilate $f_\psi$ for $\psi(y) = \sin(2\pi y_0)$. Because `hψ : ContDiff ℝ 2 ψ`, `gradient ψ` is everywhere the genuine classical gradient, and with `0 < h`, `sSup` in `evalHamiltonian` is a genuine maximum.
- **Readability and weak targets:** Clear, faithful, and well-factored statements.
- **Challenge configuration:** All three declarations are listed in `Challenges/PDEBase/HamiltonJacobi/EvaluationCones.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports 0 problems across the repository (`1193 notes, 0 problems`) and no zero-argument `Prop` definitions in the statement's closure.

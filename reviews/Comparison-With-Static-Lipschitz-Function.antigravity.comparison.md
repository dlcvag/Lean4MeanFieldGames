# Fidelity audit: `Comparison-With-Static-Lipschitz-Function`

Verdict: PASS

Rechecked on 15 December 2026; the statement is unchanged. The Lean declarations, challenge file, `## Statement`, and fingerprint (`2771fa5000f585d952fc4daceb02834efdb496d2d0c0e96bb3083a7f8644c419`) are unchanged since commit `1a16a220`; `vault/PDEBase/HamiltonJacobi/Comparison-With-Static-Lipschitz-Function.md` added the `project-lemma` tag, explicitly marked `## Fidelity` item 1 as a project lemma (explaining `sources: []`), and corrected `## Why it matters` to explain that coercivity does not imply uniform continuity on slabs whereas $\mathbb{Z}^n$-periodicity plus continuity does (via compactness of $[-1, 2]^n \times \overline{B}(0, R)$). All binder classifications and verdicts hold; `mfg.py coherence` reports `1561 notes, 0 problems`.

- **Note:** `vault/PDEBase/HamiltonJacobi/Comparison-With-Static-Lipschitz-Function.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_supersolution` and `PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_subsolution` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean:41-77`, proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean:81-94, 514-527`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex` lines 821–845 (first proof of Theorem 4.12, `thm:H bar large time average`), modelled on `literature/books/Tran2021/chapter1-HJ.tex` Remark 1.21 item 3 (lines 999–1017) and Theorem 1.23 (`Comparison principle for Cauchy equation`, lines 1088–1093)
- **Fingerprint:** `2771fa5000f585d952fc4daceb02834efdb496d2d0c0e96bb3083a7f8644c419`

## Premises from the source (before reading Lean)

In Tran (2021):
- **First proof of Theorem 4.12 (`chapter-periodic.tex`, lines 827–838):** Given a Lipschitz solution $v \in \mathrm{Lip}(\mathbb{T}^n)$ of the cell problem $H(y, p + Dv) = \overline{H}(p)$ and $C = \|v\|_{L^\infty(\mathbb{T}^n)}$, the separated functions $\varphi(x, t) \pm C := v(x) - \overline{H}(p) t \pm C$ are supersolution and subsolution of $w_t + H(y, p + Dw) = 0$ on $\mathbb{T}^n \times (0, \infty)$ ordering the initial data $w(x, 0) = 0$, and the Cauchy comparison principle yields $\varphi(x, t) - C \le w(x, t) \le \varphi(x, t) + C$ on $\mathbb{T}^n \times (0, \infty)$.
- **Cauchy comparison & relaxed slab assumption (`chapter1-HJ.tex`, Remark 1.21 item 3, lines 999–1017; Theorem 1.23, lines 1088–1093):** Theorem 1.23 compares $u, v \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$ solving $u_t + H(x, Du) = 0$ on $\mathbb{R}^n \times (0, T)$, yielding $u \le v$ on $\mathbb{R}^n \times [0, T]$. Remark 1.21 item 3 notes that when one side is already known to be Lipschitz on $\mathbb{R}^n$, global Lipschitz continuity of $H$ can be relaxed to `\eqref{con:H-BUC-relax}` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for every $R > 0$).

## Binder and hypothesis table

Every binder and hypothesis of `viscosity_comparison_of_static_lipschitz_supersolution` and `viscosity_comparison_of_static_lipschitz_subsolution`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient spatial dimension $n$ of $\mathbb{R}^n$ (lines 806, 1089); the comparison also holds when $n = 0$. |
| `{L : ℝ≥0}` | `source` | Lipschitz constant of the static function $\psi$ (Theorem 4.12 line 827; Remark 1.21(3) line 999). |
| `{T c C : ℝ}` | `source` | Finite horizon $T$ (Theorem 1.23 line 1090), static level $c$ (corresponding to $\overline{H}(p)$ at line 830), and initial shift $C$ (line 833). |
| `(hT : 0 < T)` | `source` | Positivity of horizon $T > 0$ (Theorem 1.23 line 1090). |
| `{G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Autonomous spatial Hamiltonian $G(y, q)$ (corresponding to $H(y, p + q)$ in Theorem 4.12 line 810). |
| `(hG_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry G) (univ ×ˢ ball 0 R))` | `source` | Uniform continuity on slabs $\mathbb{R}^n \times B(0, R)$ (`\eqref{con:H-BUC-relax}`, line 1014, omitting boundedness since only the modulus of continuity enters doubling of variables). |
| `{u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Time-dependent viscosity sub-/supersolution $u(t, x)$ on $(0, T) \times \mathbb{R}^n$ (lines 814, 1091). |
| `{ψ : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Time-independent comparison function $\psi(y)$ (corresponding to cell solution $v$ at line 827). |
| `(hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))` | `source` | Continuity of $u$ on $[0, T] \times \mathbb{R}^n$ (weakening `BUC` of Theorem 1.23 line 1091). |
| `(hu_bdd : Bornology.IsBounded (u '' (Icc 0 T ×ˢ univ)))` | `source` | Boundedness of $u$ on $[0, T] \times \mathbb{R}^n$ (from `BUC` in Theorem 1.23 line 1091). |
| `(hψ_bdd : Bornology.IsBounded (range ψ))` | `source` | Boundedness of $\psi$ on $\mathbb{R}^n$ (as for bounded periodic $v$ in Theorem 4.12 line 827). |
| `(hψ_lip : LipschitzWith L ψ)` | `source` | Global $L$-Lipschitz bound on $\psi$ (Theorem 4.12 line 827; Remark 1.21(3) line 999). |
| `supersolution`: `(hu_sub : IsViscositySubsolution (Ioo 0 T) (fun _ y q => G y ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)` | `source` | $u$ is a viscosity subsolution of $u_t + G(y, D_y u) = 0$ on $(0, T) \times \mathbb{R}^n$ (lines 810, 1091). |
| `supersolution`: `(hψ_sup : IsStaticViscositySupersolution univ (fun y _ q => G y q - c) ψ)` | `source` | $\psi$ is a static viscosity supersolution of $G(y, D\psi) - c = 0$ on $\mathbb{R}^n$ (line 827), so $\psi(y) - ct + C$ is a supersolution of $w_t + G(y, Dw) = 0$. |
| `supersolution`: `(hinit : ∀ x, u (0, x) ≤ ψ x + C)` | `source` | Initial ordering $u(0, x) \le \psi(x) + C$ (lines 834–837). |
| `subsolution`: `(hu_sup : IsViscositySupersolution (Ioo 0 T) (fun _ y q => G y ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)` | `source` | Mirror supersolution assumption for $u$ (lines 810, 1091). |
| `subsolution`: `(hψ_sub : IsStaticViscositySubsolution univ (fun y _ q => G y q - c) ψ)` | `source` | Mirror subsolution assumption for $\psi$ (line 827). |
| `subsolution`: `(hinit : ∀ x, ψ x - C ≤ u (0, x))` | `source` | Mirror initial ordering $\psi(x) - C \le u(0, x)$ (lines 834–837). |

## Proof sketch (for unnumbered auxiliary comparison)

Suppose $\sup_{t \in [0, T),\, x \in \mathbb{R}^n} (u(t, x) - (\psi(x) - c t + C)) > 0$. For small $\eta, \kappa, \varepsilon > 0$, maximize
$$u(t, x) - \psi(y) + c t - C - \frac{\|x - y\|^2}{\varepsilon^2} - \varepsilon(\|x\|^2 + \|y\|^2) - \eta t - \frac{\kappa}{T - t}$$
over $[0, T) \times \mathbb{R}^n \times \mathbb{R}^n$. Boundedness of $u$ and $\psi$ together with the $\varepsilon$ and $\kappa/(T - t)$ barriers guarantees attainment at some $(t_\varepsilon, x_\varepsilon, y_\varepsilon) \in [0, T) \times \mathbb{R}^n \times \mathbb{R}^n$, and for small $\eta, \kappa, \varepsilon$ the initial inequality excludes $t_\varepsilon = 0$, so $t_\varepsilon \in (0, T)$. Fixing $y_\varepsilon$, $(t_\varepsilon, x_\varepsilon)$ is a local maximum of $u(t, x) - \varphi(t, x)$ in the open set $(0, T) \times \mathbb{R}^n$, giving a subsolution test inequality for $u$ with time derivative $-c + \eta + \kappa/(T - t_\varepsilon)^2 \ge -c + \eta$ and gradient $p_\varepsilon := \frac{2}{\varepsilon^2}(x_\varepsilon - y_\varepsilon) + 2\varepsilon x_\varepsilon$. Fixing $(t_\varepsilon, x_\varepsilon)$, $y \mapsto \psi(y) + \dots$ has a local minimum at $y_\varepsilon$, putting $q_\varepsilon := \frac{2}{\varepsilon^2}(x_\varepsilon - y_\varepsilon) - 2\varepsilon y_\varepsilon \in D^-\psi(y_\varepsilon)$ with $G(y_\varepsilon, q_\varepsilon) \ge c$. Comparing maximum values against $(t_\varepsilon, x_\varepsilon, x_\varepsilon)$ and using that $\psi$ is $L$-Lipschitz bounds $\frac{2}{\varepsilon^2}\|x_\varepsilon - y_\varepsilon\|$ and $\|p_\varepsilon\|, \|q_\varepsilon\|$ within a radius $R(L)$ independent of $\varepsilon$ (with $\varepsilon\|x_\varepsilon\|, \varepsilon\|y_\varepsilon\| \to 0$ and $\|x_\varepsilon - y_\varepsilon\| \to 0$ as $\varepsilon \to 0$). Subtracting the viscosity inequalities and using uniform continuity of $G$ on $\mathbb{R}^n \times B(0, R)$ produces $\eta \le G(y_\varepsilon, q_\varepsilon) - G(x_\varepsilon, p_\varepsilon) \to 0$, a contradiction. Part 2 follows immediately by applying part 1 to $-u$, $-\psi$, and $\widetilde{G}(y, q) = -G(y, -q)$.

## Constants and witness dependencies

- Both conclusions (`∀ t ∈ Ico 0 T, ∀ x, u (t, x) ≤ ψ x - c * t + C` and `∀ t ∈ Ico 0 T, ∀ x, ψ x - c * t - C ≤ u (t, x)`) are pure pointwise inequalities with no existential constants or witnesses.

## Comparison checks

- **Source against note:** Faithful. As documented transparently in the note's Statement and Fidelity sections, this is an unnumbered step behind Tran's first proof of Theorem 4.12 (`chapter-periodic.tex`, lines 821–845) combined with Remark 1.21(3) (`chapter1-HJ.tex`, lines 999–1017). The note explicitly notes both the separated form $\psi(y) - c t \pm C$, the weakened continuity on $u$ (`ContinuousOn` instead of `BUC`), the slab uniform continuity on $G$ without boundedness, and the open right endpoint `[0, T)` (whereas Theorem 4.12 applies it with arbitrary $T > t$). The note is tagged `project-lemma` with `sources: []`, matching its status as an unprinted auxiliary lemma.
- **Note against Lean:** Exact match across `vault/PDEBase/HamiltonJacobi/Comparison-With-Static-Lipschitz-Function.md`, `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean:41-77`, and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean:81-94, 514-527`. In `hu_sub`/`hu_sup`, `(Ioo 0 T)` is open, so `IsLocalMaxOn`/`IsLocalMinOn` on `(Ioo 0 T) ×ˢ univ` equals the ambient interior test of Evans §10.2, and `(InnerProductSpace.toDual ℝ ...).symm q` converts the covector gradient in `IsViscositySubsolution`/`IsViscositySupersolution` to the gradient vector in `EuclideanSpace ℝ (Fin n)`.
- **Vacuity and junk values:** Non-vacuous: take $n = 1$, $L = 0$, $T = 1$, $c = 0$, $C = 0$, $G(y, q) = \|q\|^2$, $u = 0$, and $\psi = 0$ (also valid at $n = 0$). No junk derivatives, integrals, infima, suprema, or divisions appear (`fderiv` in `IsViscositySubsolution`/`IsViscositySupersolution` is applied only to globally $C^1$ test functions, and static differentials are set-defined).
- **Readability and weak targets:** Clear, faithful comparison principle capturing the exact hypothesis structure needed for Theorem 4.12 and reusing the Remark 1.21(3) slab assumption.
- **Challenge configuration:** Both `PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_supersolution` and `PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_subsolution` are listed in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** Zero warnings or problems for `Comparison-With-Static-Lipschitz-Function`, and no zero-argument `Prop` definitions in its closure.

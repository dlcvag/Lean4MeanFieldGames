# Fidelity audit: `Lipschitz-Subsolution-Characterization`

- **Note:** `vault/PDEBase/HamiltonJacobi/Lipschitz-Subsolution-Characterization.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_tfae_action_inequality`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/ActionInequality.lean` (lines 79–95) and `Challenges/PDEBase/HamiltonJacobi/ActionInequality.json`
- **Implementation:** `lean/PDEBase/HamiltonJacobi/ActionInequality.lean` (lines 575–703)
- **Fingerprint:** `b7de7c807860fa33899b9a16c1a4d05b766c7922df09800cbac3eaf4f92bd0d4`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 6.27 (`thm: characterization of Lip subsolutions`), `literature/books/Tran2021/chapter-convextorus.tex`, lines 1395–1408 (proof lines 1411–1440), under assumption `\eqref{eq: H Tonelli}` (lines 629–639).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `chapter-convextorus.tex` (lines 629–639, 1395–1408):
- Standing assumption `\eqref{eq: H Tonelli}`: $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ and there exists $\theta > 0$ such that $\theta I_n \le D^2_{pp} H(y, p) \le \theta^{-1} I_n$ for all $(y, p) \in \mathbb{T}^n \times \mathbb{R}^n$, with Legendre transform $L(y, v) = \sup_{p \in \mathbb{R}^n} (p \cdot v - H(y, p))$.
- Fixed $p \in \mathbb{R}^n$, effective Hamiltonian value $\overline{H}(p) \in \mathbb{R}$ (cell equation $H(y, p + Dv(y)) = \overline{H}(p)$ in $\mathbb{T}^n$, `\eqref{eq:E-p}`), and $v \in \mathrm{Lip}(\mathbb{T}^n)$.
- Conclusion: the following three conditions are equivalent:
  1. $v$ is a viscosity subsolution of $H(y, p + Dv) = \overline{H}(p)$ in $\mathbb{T}^n$;
  2. $v$ is an a.e. subsolution, i.e., $H(y, p + Dv(y)) \le \overline{H}(p)$ for a.e. $y \in \mathbb{T}^n$;
  3. for every $T > 0$ and every Lipschitz curve $\gamma : [-T, 0] \to \mathbb{T}^n$,
     $$\int_{-T}^0 \bigl(L(\gamma(t), \gamma'(t)) + \overline{H}(p)\bigr)\,dt \ge p \cdot (\gamma(0) - \gamma(-T)) + v(\gamma(0)) - v(\gamma(-T)).$$

## Binder and hypothesis audit

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ in $\mathbb{T}^n, \mathbb{R}^n$ (explicit Euclidean setting per section 14). Includes $n = 0$, where all three conditions reduce to $H(0, 0) \le c$ and the TFAE remains true and non-vacuous. |
| `K` | `{K : NNReal}` | source | Lipschitz constant for $v$, unpacked from $v \in \mathrm{Lip}$. |
| `H` | `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Hamiltonian $H(y, q)$ on $\mathbb{R}^n \times \mathbb{R}^n$, strictly generalizing $\mathbb{T}^n \times \mathbb{R}^n$ (section 14 generalization). |
| `hH_bdd` | `∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → abs (H x q) ≤ M` | source | Strictly weaker than Tran's `\eqref{eq: H Tonelli}` ($H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ is continuous on compact $\mathbb{T}^n \times \overline{B(0, R)}$; section 14 generalization). |
| `hH_uc` | `∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R)` | source | Strictly weaker than Tran's `\eqref{eq: H Tonelli}` ($H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ lifted periodically is uniformly continuous on $\mathbb{R}^n \times B(0, R)$; section 14 generalization). |
| `hH_conv` | `∀ x, ConvexOn ℝ Set.univ (H x)` | source | Strictly weaker than Tran's `\eqref{eq: H Tonelli}` uniform convexity $D^2_{pp} H \ge \theta I_n$ (section 14 generalization). |
| `hH_sup` | `∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q` | source | Strictly weaker than Tran's `\eqref{eq: H Tonelli}` uniform convexity on compact $\mathbb{T}^n$, which implies uniform quadratic growth $H(y, q) \ge -C_0 - C_1 \|q\| + \frac{\theta}{2}\|q\|^2$ (section 14 generalization). |
| `p` | `(p : EuclideanSpace ℝ (Fin n))` | source | Fixed momentum $p \in \mathbb{R}^n$ in Theorem 6.27. |
| `c` | `(c : ℝ)` | source | Arbitrary constant $c \in \mathbb{R}$ generalizing $\overline{H}(p)$ in Theorem 6.27 (section 14 generalization). |
| `v` | `{v : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Function $v$ on $\mathbb{R}^n$, strictly generalizing $v \in \mathrm{Lip}(\mathbb{T}^n)$ (section 14 generalization). |
| `hv` | `(hv : LipschitzWith K v)` | source | Lipschitz condition $v \in \mathrm{Lip}$; periodic $v \in \mathrm{Lip}(\mathbb{T}^n)$ is a special case. |

No `excess` hypotheses appear. Every hypothesis of `isStaticViscositySubsolution_tfae_action_inequality` is either exact or strictly weaker than Tran's Theorem 6.27 with `\eqref{eq: H Tonelli}`.

## Constants and definitions in the statement

- `PDEBase.HamiltonJacobi.IsStaticViscositySubsolution` (`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73–77`): on `Set.univ` (which is open), `frechetSuperdiffWithin Set.univ` agrees with the ambient Fréchet superdifferential. Since `hv : LipschitzWith K v` implies `Continuous v`, Tran's Definition 1.9 continuity requirement holds. The equation `fun y _ q => H y (p + q) - c` enforces $H(y, p + q) \le c$ for all $q \in D^+ v(y)$, matching Tran's cell subsolution inequality.
- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian` (`lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean:31–34`): defined as `(AnalysisBase.Convex.conjugate (fun q => (H x q : EReal)) (innerSL ℝ w)).toReal`. Under `hH_bdd` and `hH_sup`, the supremum $\sup_q (q \cdot w - H(x, q))$ is bounded below by $-H(x, 0) > -\infty$ and attained on a compact ball (bounded above by `hH_bdd`), so it is strictly finite and `.toReal` introduces no junk value.
- `List.TFAE` (Mathlib): pairwise equivalence of the three propositions.
- `MeasureTheory.volume` (Mathlib): Lebesgue measure on `EuclideanSpace ℝ (Fin n)`.
- `gradient` (Mathlib): equals the genuine Euclidean gradient at every Fréchet differentiability point of `v`, and `0` elsewhere; by Rademacher's theorem (`hv : LipschitzWith K v`), the non-differentiability set has measure zero, so `∀ᵐ y ∂volume, H y (p + gradient v y) ≤ c` is unaffected by junk values.
- `deriv` and `intervalIntegral` (Mathlib): for any `γ` with `LipschitzOnWith M γ (Set.Icc (-T) 0)`, `γ` is differentiable a.e. on `(-T, 0)` (values outside `[-T, 0]` only affect `deriv` at the null endpoint set `{-T, 0}`), and `intervalIntegrable_lagrangian_comp_lipschitz` (in the same challenge file) proves `IntervalIntegrable` on `(-T)..0` under the exact hypotheses of this theorem, so the integral never falls back to Mathlib's junk `0`.

## Independent proof sketch for section 14 generalizations

The Lean theorem generalizes Tran's Theorem 6.27 in four ways: (a) $\mathbb{R}^n$ instead of $\mathbb{T}^n$, (b) non-periodic $v \in \mathrm{Lip}(\mathbb{R}^n)$ instead of $\mathrm{Lip}(\mathbb{T}^n)$, (c) arbitrary $c \in \mathbb{R}$ instead of $\overline{H}(p)$, and (d) replacing `\eqref{eq: H Tonelli}` by `hH_bdd`, `hH_uc`, `hH_conv`, `hH_sup`.

1. **Special case recovery:** For $\mathbb{Z}^n$-periodic $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ satisfying `\eqref{eq: H Tonelli}`, $\mathbb{Z}^n$-periodic $v \in \mathrm{Lip}(\mathbb{T}^n)$, and $c = \overline{H}(p)$, all hypotheses hold as shown in the table. Viscosity subsolution on $\mathbb{T}^n$ is local and matches (1) on $\mathbb{R}^n$; a.e. subsolution on $\mathbb{T}^n$ matches (2) on $\mathbb{R}^n$ by countable tiling; Lipschitz curves on $[-T, 0] \to \mathbb{T}^n$ lift to curves on $[-T, 0] \to \mathbb{R}^n$ (and extend constantly to $\mathbb{R}$) with the same action integral and same increment $p \cdot (\gamma(0) - \gamma(-T)) + v(\gamma(0)) - v(\gamma(-T))$, matching (3).
2. **Proof of the generalized equivalence:**
   - **(1) $\implies$ (2):** By Rademacher's theorem, $v$ is differentiable at a.e. $y \in \mathbb{R}^n$. At each differentiability point $y$, $\nabla v(y) \in D^+ v(y)$, so (1) gives $H(y, p + \nabla v(y)) - c \le 0$.
   - **(2) $\implies$ (1):** Mollify $v_\varepsilon = v * \rho_\varepsilon$ with a compactly supported nonnegative smooth mollifier supported in $B(0, \varepsilon)$. Then $v_\varepsilon \in C^1(\mathbb{R}^n)$ is $K$-Lipschitz, $v_\varepsilon \to v$ uniformly, and $\nabla v_\varepsilon(x) = \int \rho_\varepsilon(x - y) \nabla v(y)\,dy$ with $\|\nabla v(y)\| \le K$ a.e. By Jensen's inequality for the convex function $q \mapsto H(x, p + q)$ (`hH_conv`) and uniform continuity of $H$ on $\mathbb{R}^n \times B(0, \|p\| + K + 1)$ (`hH_uc`), $H(x, p + \nabla v_\varepsilon(x)) \le c + \omega(\varepsilon)$ everywhere, with $\omega(\varepsilon) \to 0$. Stability of viscosity subsolutions under uniform convergence gives (1).
   - **(1) $\implies$ (3):** Using the same mollifications $v_\varepsilon$, $t \mapsto v_\varepsilon(\gamma(t))$ is Lipschitz on $[-T, 0]$, so the fundamental theorem of calculus and the Fenchel–Young inequality $q \cdot w \le H(x, q) + L(x, w)$ (valid since $L$ is finite everywhere by `hH_bdd` and `hH_sup`) yield $p \cdot (\gamma(0) - \gamma(-T)) + v_\varepsilon(\gamma(0)) - v_\varepsilon(\gamma(-T)) \le \int_{-T}^0 (L(\gamma(t), \gamma'(t)) + c + \omega(\varepsilon))\,dt$, where integrability of the integrand follows from uniform boundedness and joint continuity of $L$ on $\mathbb{R}^n \times B(0, M+1)$ (from `hH_bdd`, `hH_uc`, `hH_sup`). Letting $\varepsilon \to 0^+$ yields (3).
   - **(3) $\implies$ (2):** At any differentiability point $x$ of $v$ (a.e. $x$ by Rademacher) and any direction $e \in \mathbb{R}^n$, test (3) with $\gamma(t) = x + t e$ (which is $\|e\|$-Lipschitz on $[-T, 0]$ with $\gamma'(t) = e$). Dividing by $T > 0$ gives
     $$p \cdot e + \frac{v(x) - v(x - T e)}{T} \le \frac{1}{T} \int_{-T}^0 \bigl(L(x + t e, e) + c\bigr)\,dt.$$
     By `hH_sup` and `hH_bdd`, there is $R_0$ independent of $y$ such that $L(y, e) = \sup_{\|q\| < R_0} (q \cdot e - H(y, q))$ for all $y \in \mathbb{R}^n$; combined with `hH_uc` on $\mathbb{R}^n \times B(0, R_0)$, $y \mapsto L(y, e)$ is continuous at $x$. Letting $T \to 0^+$ yields $e \cdot (p + \nabla v(x)) - L(x, e) \le c$ for all $e \in \mathbb{R}^n$. Because $q \mapsto H(x, q)$ is finite, convex (`hH_conv`), and continuous (`hH_uc`), Fenchel–Moreau biconjugation gives $H(x, p + \nabla v(x)) = \sup_{e \in \mathbb{R}^n} (e \cdot (p + \nabla v(x)) - L(x, e)) \le c$.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** For $H(x, q) = \frac{1}{2}\|q\|^2$, $p = 0$, $c = 0$, all hypotheses hold; $v \equiv 0$ satisfies all three conditions, while for $n \ge 1$, $v(y) = 2 y_1$ satisfies none (for (3), $\gamma(t) = t e_1$ on $[-1, 0]$ gives LHS $= 2 > \frac{1}{2} =$ RHS).
- **Challenge/implementation match:** `Challenges/PDEBase/HamiltonJacobi/ActionInequality.lean:79–95` matches `lean/PDEBase/HamiltonJacobi/ActionInequality.lean:575–590` and `Challenges/PDEBase/HamiltonJacobi/ActionInequality.json`.
- **Vault note accuracy:** The note's statement, proof idea, fidelity differences, source line numbers (`chapter-convextorus.tex`, lines 1395–1408, proof lines 1411–1440), and vacuity check accurately match the Lean theorem and Tran (2021).
- **Coherence:** `mfg.py coherence` on this branch reports `1193 notes, 0 problems`.

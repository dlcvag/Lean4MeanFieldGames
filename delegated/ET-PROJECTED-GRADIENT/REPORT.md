# Report: `ET-PROJECTED-GRADIENT` — Descent and Convergence Lemmas for the Projected Gradient Method

## 1. What Was Stated and Proved

Both results from Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems* (SIAM, 1999, `Ekeland`, Chapter VII, Section 2.2, printed pp. 203–204) were stated in `docs/proposals/ET-PROJECTED-GRADIENT.md` and proved in full without `sorry` or non-standard axioms in `lean/AnalysisBase/Convex/ProjectedGradient.lean` (namespace `AnalysisBase.Convex`):

1. **`AnalysisBase.Convex.projected_gradient_descent_step`** (proposed note: `Projected-Gradient-Descent-Step`; Ekeland and Témam, **Lemma VII.2.3**, printed p. 203, eq. (2.53)):
   In a real Hilbert space $H$, let $C \subseteq H$ be convex and let $J : H \to \mathbb{R}$ admit at every $x \in C$ a first Gâteaux gradient $J'(x) \in H$ (`HasDerivAt (fun t => J (x + t • v)) (inner ℝ (J' x) v) 0`) and a second Gâteaux derivative $J''(x) : H \toL[ℝ] H$ (`HasDerivAt (fun t => J' (x + t • v)) (J'' x v) 0`) with uniform operator-norm bound `‖J'' x‖ ≤ c₁` on $C$. For any $u \in C$, $\rho > 0$, and metric projection $u' \in C$ of $u - \rho J'(u)$ onto $C$,
   $$
   J(u') \le J(u) + \left(\frac{c_1}{2} - \frac{1}{\rho}\right) \|u' - u\|^2.
   $$
   (Convexity of $J$ itself is not used in the proof of Lemma VII.2.3 and is omitted from its hypotheses.)

2. **`AnalysisBase.Convex.projected_gradient_minimizing_sequence`** (proposed note: `Projected-Gradient-Minimizing-Sequence`; Ekeland and Témam, **Lemma VII.2.4**, printed p. 204):
   Under the hypotheses above, if in addition $J$ is convex on $C$ (`ConvexOn ℝ C J`) and bounded below on $C$ (`BddBelow (J '' C)`), and $(u_n)_{n \in \mathbb{N}}$ is a projected gradient sequence in $C$ (`‖(u n - ρ n • J' (u n)) - u (n + 1)‖ = ⨅ w : C, ‖(u n - ρ n • J' (u n)) - w‖`) with step sizes satisfying $0 < c_2 \le \rho_n \le c_3$ and $c_1 c_3 < 2$, then
   $$
   \lim_{n \to \infty} J(u_n) = \inf_{w \in C} J(w) \qquad (\text{`Tendsto (fun n => J (u n)) atTop (𝓝 (sInf (J '' C)))`}).
   $$

The signatures in `docs/proposals/ET-PROJECTED-GRADIENT.md` and `lean/AnalysisBase/Convex/ProjectedGradient.lean` match character for character.

---

## 2. How Ekeland and Témam's Dual Functional Is an Instance

In Ekeland and Témam, Chapter VII, Section 2 (printed pp. 194–206):

1. **Hilbert space and functional**:
   Take $H = Y = L^2(\Omega)^2$ with its standard $L^2$ inner product, and
   $$
   J(q) = G^*(q) = \int_\Omega \bigl(|a(x)|^2 + |q(x)|^2\bigr)^{1/2}\,dx,
   $$
   where $a \in C^0(\overline{\Omega})$ satisfies $a(x) \ge \eta > 0$. Then $J$ is convex on $H$ and $J(q) \ge 0$ everywhere (so `ConvexOn ℝ C J` and `BddBelow (J '' C)` hold on every convex subset $C \subseteq H$). By Lemma VII.2.2 (pp. 201–202, eqs. (2.38)–(2.44)), $J$ has Gâteaux gradient $J'(q) = q / (|a|^2 + |q|^2)^{1/2} \in Y$ and second Gâteaux derivative $J''(q) \in \mathcal{L}(Y, Y)$ satisfying $\|J''(q)\|_{\mathcal{L}(Y, Y)} \le c_1(\eta, \Omega)$.

2. **Constraint set and sign transformation**:
   The book's dual problem (eq. (2.13), p. 196) maximizes $-J(-p)$ over the closed affine subspace
   $$
   K = \{p \in L^2(\Omega)^2 : \operatorname{div} p = f\} = p^0 + S_0, \qquad S_0 = \{q \in L^2(\Omega)^2 : \operatorname{div} q = 0\}.
   $$
   Setting $u_n = -p^n$ and $C = -K = \{u \in L^2(\Omega)^2 : \operatorname{div} u = -f\} = -p^0 + S_0$, $C$ is convex (an affine subspace) and
   $$
   \sup \mathscr{P}^* = \sup_{p \in K} \bigl(-J(-p)\bigr) = \sup_{u \in C} \bigl(-J(u)\bigr) = -\inf_{u \in C} J(u) = -\operatorname{sInf}(J '' C).
   $$

3. **Helmholtz step = metric projection step**:
   In eqs. (2.47)–(2.51) (pp. 202–203), given $p^n \in K$, $\theta^n \in H^1_0(\Omega)$ solves $\Delta \theta^n = -\operatorname{div} J'(-p^n)$, so $d^n := J'(-p^n) + \nabla \theta^n \in S_0$ and $\langle \nabla \theta^n, q \rangle_Y = 0$ for all $q \in S_0$. Rewriting $p^{n+1} = p^n + \rho_n d^n$ in terms of $u_n = -p^n \in C$ gives $u_{n+1} = u_n - \rho_n d^n \in C$. For every $w \in C$, $w - u_{n+1} \in S_0$ and
   $$
   \bigl(u_n - \rho_n J'(u_n)\bigr) - u_{n+1} = \rho_n \bigl(d^n - J'(-p^n)\bigr) = \rho_n \nabla \theta^n \perp S_0,
   $$
   hence $\langle (u_n - \rho_n J'(u_n)) - u_{n+1}, w - u_{n+1} \rangle_Y = 0 \le 0$. By `norm_eq_iInf_iff_real_inner_le_zero`, $u_{n+1}$ is the metric projection of $u_n - \rho_n J'(u_n)$ onto $C$:
   $$
   \bigl\|(u_n - \rho_n J'(u_n)) - u_{n+1}\bigr\|_Y = \inf_{w \in C} \bigl\|(u_n - \rho_n J'(u_n)) - w\bigr\|_Y.
   $$

4. **Recovering Lemmas VII.2.3 and VII.2.4**:
   - Applying `projected_gradient_descent_step` to $u = -p^n$ and $u' = -p^{n+1}$ (since $\|-p^{n+1} - (-p^n)\|_Y = \|p^{n+1} - p^n\|_Y$) yields eq. (2.53):
     $$
     J(-p^{n+1}) \le J(-p^n) + \left(\frac{c_1}{2} - \frac{1}{\rho_n}\right) \|p^{n+1} - p^n\|_Y^2.
     $$
   - Applying `projected_gradient_minimizing_sequence` to $u_n = -p^n$ yields $J(-p^n) \to \operatorname{sInf}(J '' C) = -\sup \mathscr{P}^*$, i.e., $-J(-p^n) \to \sup \mathscr{P}^*$. (Note: on p. 204, Lemma 2.4 writes "$\{-p^n\}$ is a maximizing sequence of the dual problem (2.13)"; strictly speaking $\{p^n\}$ satisfies $\operatorname{div} p^n = f$ and $-J(-p^n) \to \sup \mathscr{P}^*$, while $\{-p^n\} = \{u_n\}$ minimizes $J$ on $C = -K$, and for the book's even integrand $J(p^n) = J(-p^n)$.)

---

## 3. Mathematical Findings and Statement Refinements

1. **Missing upper step-size bound in eq. (2.56) of Lemma VII.2.4 (counterexample on the book's functional)**:
   Equation (2.56) on printed p. 204 states $0 < c_2 \le \rho_n \le c_3 < +\infty$. However, the book's own proof on p. 204 (bottom) and p. 205, eq. (2.64), deduces $-J(-p^n) \le -J(-p^{n+1})$ and $\|p^{n+1} - p^n\|_Y \to 0$ from eq. (2.53), which requires $\frac{c_1}{2} - \frac{1}{\rho_n} \le \frac{c_1}{2} - \frac{1}{c_3} < 0$, i.e., $c_1 c_3 < 2$ ($c_3 < 2 / c_1$ when $c_1 > 0$).
   - **Counterexample without $c_1 c_3 < 2$**: Take $\Omega = B(0, \pi^{-1/2}) \subset \mathbb{R}^2$ (bounded, open, simply connected, $|\Omega| = 1$), $a(x) \equiv 1$ ($\eta = 1$), and $f \equiv 0$, so $\sup \mathscr{P}^* = -\inf_{\operatorname{div} p = 0} \int_\Omega \sqrt{1 + |p|^2}\,dx = -1$ (attained at $p = 0$). Start at the constant divergence-free vector field $p^0(x) \equiv (1, 0)$ with constant step size $\rho_n = 2\sqrt{2}$ (satisfying $0 < c_2 \le \rho_n \le c_3 < +\infty$ with $c_2 = c_3 = 2\sqrt{2}$). At every $n$, $J'(-p^n)$ is constant, so $\operatorname{div} J'(-p^n) = 0$, $\theta^n \equiv 0$, and eq. (2.47) produces $p^n(x) \equiv ((-1)^n, 0)$ for all $n \in \mathbb{N}$. Hence $-J(-p^n) = -\sqrt{2}$ for all $n$, which fails to converge to $\sup \mathscr{P}^* = -1$.
   - Writing the step-size bound as `c₁ * c₃ < 2` rather than `c₃ < 2 / c₁` avoids totalized division by `0` when $c_1 = 0$ (e.g., affine $J$, where any $0 < c_2 \le \rho_n \le c_3$ works) while coinciding with $c_3 < 2 / c_1$ whenever $c_1 > 0$.

2. **Boundedness of $J'$ is unnecessary**:
   In eq. (2.57) (p. 204), Ekeland and Témam use $\|J'(p)\| \le 1$ (eq. (2.38)) to extract a weakly convergent subsequence $J'(-p^n) \rightharpoonup \chi$ because eq. (2.63) expands $\|p^{n+1}\|^2 - \|p^n\|^2$ around the origin. Expanding $\|u_{n+1} - w\|^2 - \|u_n - w\|^2$ around an arbitrary competitor $w \in C$ cancels $\chi$ completely, so `projected_gradient_minimizing_sequence` needs no bound on $\|J'(x)\|$ (and therefore applies to quadratics and other functionals with unbounded gradients as well).

---

## 4. What Mathlib and the Library Already Had

- **Mathlib**:
  - `norm_eq_iInf_iff_real_inner_le_zero` (`Mathlib.Analysis.InnerProductSpace.Projection.Minimal`) for the variational inequality characterizing metric projection onto a convex set in a real inner product space;
  - `norm_image_sub_le_of_norm_deriv_right_le_segment` and `image_le_of_deriv_right_le_deriv_boundary` (`Mathlib.Analysis.Calculus.MeanValue`) for deducing Lipschitz continuity of $J'$ and the second-order Taylor upper bound directly from 1D Gâteaux derivatives without Bochner integration;
  - `tendsto_atTop_ciInf` and `Finset.sum_range_sub'` for monotone convergence and telescoping sums.
- **Lean4MFG (`lean/`)**:
  - `lean/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean` (`projection_convex_nonexpansive`) established the library idiom `‖f - u'‖ = ⨅ w : C, ‖f - w‖` for metric projections onto convex subsets of a real Hilbert space;
  - `lean/AnalysisBase/Convex/EkelandTemamBasics.lean` and `lean/AnalysisBase/Convex/Ekeland.lean` established the Gâteaux derivative idiom via `HasDerivAt` along lines and `BddBelow` + `sInf` for real-valued infima.
  - Neither Mathlib nor `lean/` contained the projected gradient descent step inequality or convergence of the projected gradient method.

---

## 5. What Is Left Out

Nothing was left out: both Lemma VII.2.3 and Lemma VII.2.4 are stated and proved in full.

---

## 6. New Public Definitions Needing Owner Approval

None. No new public definitions were introduced.

---

## 7. Uncertainties / Notes for Review

- Both lemmas are stated in their standard convex-minimization orientation (`u' = P_C(u - ρ • J' u)` and `Tendsto (fun n => J (u n)) atTop (𝓝 (sInf (J '' C)))`), which matches the task title ("Descent lemmas for the projected gradient method") and eq. (2.53) directly under $u_n = -p^n$.
- Equation (2.64) (`‖u (n + 1) - u n‖ → 0`, strengthened internally via $\sum_{k=0}^{N-1} \|u_{k+1} - u_k\|^2 \le (J(u_0) - m) / \delta$) is proved inside the proof of `projected_gradient_minimizing_sequence`, while the theorem's conclusion states objective convergence `Tendsto (fun n => J (u n)) atTop (𝓝 (sInf (J '' C)))` to match the statement of Lemma VII.2.4 on p. 204.

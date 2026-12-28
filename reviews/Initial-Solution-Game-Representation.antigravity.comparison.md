# Fidelity Audit: `Initial-Solution-Game-Representation`

Verdict: PASS

## Source compared

- Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), Chapter 3, Section 3.3 ("Initial value problems"), Theorem 3.13 (`thm: rep u initial`), `literature/books/Tran2021/chapter3-HJ.tex`, assumptions lines 609–627, statement lines 632–650, remark line 652, proof lines 654–672; and Chapter 1, Definition 1.5 (`def_viscosity`), `chapter1-HJ.tex`, lines 316–331.
- Misprints file checked: `paper_registry/misprints/Tran2021.md` (no entry concerns Theorem 3.13).

## Formal declarations inspected

- Challenge & solution signature: `PDEBase.HamiltonJacobi.viscositySolution_eq_lowerGameValue` in `Challenges/PDEBase/HamiltonJacobi/GameRepresentation.lean` (lines 106–126) and `Challenges/PDEBase/HamiltonJacobi/GameRepresentation.json` (permitted axioms: `propext`, `Quot.sound`, `Classical.choice`).
- Trusted specifications: `PDEBase.HamiltonJacobi.IsViscositySolution` (`lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`), `PDEBase.Control.lowerGameValue`, `PDEBase.Control.IsNonAnticipating`, `PDEBase.Control.gamePayoff`, `PDEBase.Control.gameTrajectory` (`lean/PDEBase/Spec/Control/DifferentialGame.lean`).
- Vault note: `vault/PDEBase/HamiltonJacobi/Initial-Solution-Game-Representation.md`.

## Premises reconstructed from the source

Tran's Theorem 3.13 considers the Cauchy problem $u_t + H(x, Du) = 0$ in $\mathbb{R}^n \times (0, T)$ with $u(x, 0) = u_0(x)$ on $\mathbb{R}^n$, under the assumptions that there exists $C > 0$ such that for all $x, y, p, q \in \mathbb{R}^n$:
1. $\lvert H(x, 0) \rvert \le C$,
2. $\lvert H(x, p) - H(y, q) \rvert \le C(\lvert x - y \rvert + \lvert p - q \rvert)$,
3. $\lim_{\lvert p \rvert \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$ (coercivity),
4. $\lVert u_0 \rVert_{L^\infty(\mathbb{R}^n)} + \lVert Du_0 \rVert_{L^\infty(\mathbb{R}^n)} \le C$.

Taking $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T]) \cap \mathrm{Lip}(\mathbb{R}^n \times [0, T])$ to be the unique viscosity solution and choosing $R > 0$ with $\lVert Du \rVert_{L^\infty(\mathbb{R}^n \times [0, T])} \le R$, with $A = \overline{B}(0, R)$ and $B = \overline{B}(0, 1)$, Theorem 3.13 concludes that for every $(x, t) \in \mathbb{R}^n \times (0, T)$,
$$
u(x, t) = \inf_{\beta \in \Gamma_{T-t}} \sup_{a \in \mathcal{A}_{T-t}} \left( \int_{T-t}^T \bigl(-H(y_x(s), a(s)) - C\, a(s) \cdot \beta[a](s)\bigr)\, ds + u_0(y_x(T)) \right),
$$
where $y_x'(s) = C \beta[a](s)$ on $(T - t, T)$ and $y_x(T - t) = x$.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`chapter3-HJ.tex`, line 611); includes $n = 0$, where the representation still holds identically ($u(t, 0) = u_0(0) - t H(0, 0)$). |
| `{C : ℝ}` | source | Uniform bound and Lipschitz constant $C$ (`chapter3-HJ.tex`, lines 616–627). |
| `{R : ℝ}` | source | Spatial Lipschitz radius $R$ defining $A = \overline{B}(0, R)$ (`chapter3-HJ.tex`, lines 635–636). |
| `{T : ℝ}` | source | Time horizon $T$ (`chapter3-HJ.tex`, lines 611, 637). |
| `(hC : 0 ≤ C)` | source | Weakens $C > 0$ (line 616) to include the valid endpoint $C = 0$ (where $H \equiv 0$, $u_0 \equiv 0$, $u \equiv 0$, and both sides equal $0$). |
| `(hR : 0 ≤ R)` | source | Weakens $R > 0$ (line 635) to include the valid endpoint $R = 0$ (where $A = \overline{B}(0, 0) = \{0\}$ is nonempty and spatially constant $u$ has $D_x \varphi = 0 \in A$ at every touching point). |
| `(hT : 0 < T)` | source | Positive horizon $T > 0$ for the open interval $(0, T)$ in `\eqref{HJ-initial-formula}` (line 611) and Definition 1.5 (`chapter1-HJ.tex`, line 317). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$ (lines 611, 616). |
| `(hH0 : ∀ x, \lvert H x 0 \rvert ≤ C)` | source | First bound of `\eqref{con:H-Lip-initial formula}` (line 619). |
| `(hHLip : ∀ x y p q, \lvert H x p - H y q \rvert ≤ C * (‖x - y‖ + ‖p - q‖))` | source | Second bound of `\eqref{con:H-Lip-initial formula}` (line 620). |
| `{u₀ : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Initial datum $u_0 : \mathbb{R}^n \to \mathbb{R}$ (lines 612, 626). |
| `(hu₀_bdd : ∀ x, \lvert u₀ x \rvert ≤ C)` | source | Implied by `\eqref{con:g-Lip-initial formula}` (line 626) and strictly weaker than the combined sum bound. |
| `(hu₀_lip : ∀ x y, \lvert u₀ x - u₀ y \rvert ≤ C * ‖x - y‖)` | source | Implied by `\eqref{con:g-Lip-initial formula}` (line 626) and strictly weaker than the combined sum bound. |
| `{u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | source | Viscosity solution $u$ (line 634), in the library's `(t, x)` argument order. |
| `(hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))` | source | Boundedness part of $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$ in Definition 1.5 and Theorem 3.13, kept separate from `IsViscositySolution` per `Viscosity.lean`. |
| `(hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))` | source | Uniform continuity part of $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$ in Definition 1.5 and Theorem 3.13 (weaker than spacetime Lipschitzness at line 629), kept separate from `IsViscositySolution`. |
| `(hu_sol : IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) u)` | source | Interior viscosity solution of $u_t + H(x, Du) = 0$ on $(0, T) \times \mathbb{R}^n$ (lines 611, 634), identifying the spatial Fréchet derivative with its Euclidean gradient via `InnerProductSpace.toDual`. |
| `(hu_init : ∀ x, u (0, x) = u₀ x)` | source | Initial condition $u(x, 0) = u_0(x)$ of `\eqref{HJ-initial-formula}` (line 612), kept separate from `IsViscositySolution`. |
| `(hu_lip : ∀ t ∈ Set.Ioo 0 T, ∀ x y, \lvert u (t, x) - u (t, y) \rvert ≤ R * ‖x - y‖)` | source | Spatial Lipschitz bound $\lVert Du \rVert_{L^\infty(\mathbb{R}^n \times [0, T])} \le R$ (line 635), required only on $(0, T)$ and without temporal Lipschitzness. |
| `t ∈ Set.Icc 0 T` (in conclusion) | source | Extends $t \in (0, T)$ (line 637) to include the valid endpoints $t = 0$ and $t = T$. |
| `x : EuclideanSpace ℝ (Fin n)` (in conclusion) | source | Spatial point $x \in \mathbb{R}^n$ (line 637). |

## Assessment

1. **Strength relative to the source:** Strictly stronger (no excess hypotheses). Coercivity of $H$ is dropped because it is used in Chapter 1 only to obtain existence and Lipschitzness of $u$, and is never used in Theorem 3.13's proof once $u$ and its spatial Lipschitz constant $R$ are given (indeed, the proof sets $K = -H$, which is not coercive when $H$ is coercive). Likewise, $C \ge 0$, $R \ge 0$, separate bounds on $u_0$, `BUC` plus spatial $R$-Lipschitzness on $(0, T)$ instead of full spacetime Lipschitzness, and the conclusion on $t \in [0, T]$ instead of $(0, T)$ are all strict strengthenings.
2. **Sign and formula verification:** Time reversal $v(t, x) = u(T - t, x)$ flips $u_t + H(x, Du) = 0$ (initial-value convention) into the terminal-value viscosity PDE $v_t + (-H)(x, Dv) = 0$ with $v(T, \cdot) = u_0$, because the terminal subsolution/supersolution inequalities reverse those of the initial-value problem. With $A = \overline{B}(0, R)$, $B = \overline{B}(0, 1)$, $f(x, a, b) = C b$, $h(x, a, b) = -H(x, a) - C \langle a, b \rangle$, and terminal payoff $u_0$, the lower Isaacs Hamiltonian is $\sup_{a \in A} \inf_{b \in B} (C \langle b, p \rangle - H(x, a) - C \langle a, b \rangle) = \sup_{a \in A} (-H(x, a) - C \lVert p - a \rVert) = -H(x, p)$ for $\lVert p \rVert \le R$. Evaluated at horizon $T$ and starting time $T - t$, `lowerGameValue` matches Tran's display line 640 term for term. Checked on concrete examples: $n = 1, T = 1, C = 1, R = 1, H(x, p) = p, u_0(x) = \sin x, u(t, x) = \sin(x - t)$ gives `lowerGameValue = sin(x - t)` (player II takes $\beta \equiv -1$; player I tests $a \equiv -1$).
3. **Non-vacuity and junk values:** Satisfiable both trivially ($H = 0, u_0 = 0, u = 0, C = R = 0, T = 1$) and non-trivially ($H(x, p) = p, u_0(x) = \sin x, u(t, x) = \sin(x - t), C = R = T = 1$). Because $R \ge 0$ and $1 \ge 0$, both closed balls contain $0$ and are compact and nonempty; the dynamics, running cost (bounded by $C(1 + 2R)$), and terminal cost (bounded by $C$) satisfy `IsGameData` with constant $C(1 + 2R)$, so all `sSup` and `sInf` inside `lowerGameValue` are taken over nonempty bounded sets of reals, with no junk values.
4. **Note fidelity:** The prose in `vault/PDEBase/HamiltonJacobi/Initial-Solution-Game-Representation.md` accurately matches the Lean statement, the challenge signature, and the source, and clearly documents all differences from Tran (2021).

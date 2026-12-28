# Fidelity Audit: `Terminal-Solution-Game-Representation`

Verdict: PASS

## Source compared

- Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), Chapter 3, Section 3.3 ("Terminal value problems"), Lemma 3.10 (`lem:H-max-min`, lines 548–567), Theorem 3.11 (`thm: rep u terminal`), `literature/books/Tran2021/chapter3-HJ.tex`, assumptions lines 525–544, statement lines 572–589, proof lines 591–599, Remark 3.12 lines 601–603; and Definition 3.1 (`def_viscosity_terminal`), lines 118–133.
- Misprints file checked: `paper_registry/misprints/Tran2021.md` (row 8, `TRAN-DEF-TEST-GRADIENT`, concerns Definition 3.1 and is handled via the corrected reading in `IsTerminalViscositySolution`).

## Formal declarations inspected

- Challenge & solution signature: `PDEBase.HamiltonJacobi.terminalViscositySolution_eq_lowerGameValue` in `Challenges/PDEBase/HamiltonJacobi/GameRepresentation.lean` (lines 56–76) and `Challenges/PDEBase/HamiltonJacobi/GameRepresentation.json` (permitted axioms: `propext`, `Quot.sound`, `Classical.choice`).
- Trusted specifications: `PDEBase.HamiltonJacobi.IsTerminalViscositySolution` (`lean/PDEBase/Spec/HamiltonJacobi/TerminalViscosity.lean`), `PDEBase.Control.lowerGameValue`, `PDEBase.Control.IsNonAnticipating`, `PDEBase.Control.gamePayoff`, `PDEBase.Control.gameTrajectory` (`lean/PDEBase/Spec/Control/DifferentialGame.lean`).
- Vault note: `vault/PDEBase/HamiltonJacobi/Terminal-Solution-Game-Representation.md`.

## Premises reconstructed from the source

Tran's Theorem 3.11 considers the terminal value problem $u_t + H(x, Du) = 0$ in $\mathbb{R}^n \times (0, T)$ with $u(x, T) = g(x)$ on $\mathbb{R}^n$, assuming there exists $C > 0$ such that for all $x, y, p, q \in \mathbb{R}^n$:
1. $\lvert H(x, 0) \rvert \le C$,
2. $\lvert H(x, p) - H(y, q) \rvert \le C(\lvert x - y \rvert + \lvert p - q \rvert)$,
3. $\lim_{\lvert p \rvert \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$ (coercivity),
4. $\lVert g \rVert_{L^\infty(\mathbb{R}^n)} + \lVert Dg \rVert_{L^\infty(\mathbb{R}^n)} \le C$.

Let $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T]) \cap \mathrm{Lip}(\mathbb{R}^n \times [0, T])$ be the unique terminal-value viscosity solution (Definition 3.1) and choose $R > 0$ with $\lVert Du \rVert_{L^\infty(\mathbb{R}^n \times [0, T])} \le R$. Setting $A = \overline{B}(0, R)$ and $B = \overline{B}(0, 1)$, Theorem 3.11 concludes that for every $(x, t) \in \mathbb{R}^n \times (0, T)$,
$$
u(x, t) = \inf_{\beta \in \Gamma_t} \sup_{a \in \mathcal{A}_t} \left( \int_t^T \bigl(H(y_x(s), a(s)) - C\, a(s) \cdot \beta[a](s)\bigr)\, ds + g(y_x(T)) \right),
$$
where $y_x'(s) = C \beta[a](s)$ on $(t, T)$ and $y_x(t) = x$.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`chapter3-HJ.tex`, line 527); includes $n = 0$, where the representation holds identically ($u(t, 0) = g(0) + (T - t) H(0, 0)$). |
| `{C : ℝ}` | source | Uniform bound and Lipschitz constant $C$ (`chapter3-HJ.tex`, lines 532–543). |
| `{R : ℝ}` | source | Spatial Lipschitz radius $R$ defining $A = \overline{B}(0, R)$ (`chapter3-HJ.tex`, lines 575–576). |
| `{T : ℝ}` | source | Terminal time horizon $T$ (`chapter3-HJ.tex`, lines 527–528, 577). |
| `(hC : 0 ≤ C)` | source | Weakens $C > 0$ (line 532) to include the valid endpoint $C = 0$ (where $H \equiv 0$, $g \equiv 0$, $u \equiv 0$, and both sides equal $0$). |
| `(hR : 0 ≤ R)` | source | Weakens $R > 0$ (line 575) to include the valid endpoint $R = 0$ (where $A = \overline{B}(0, 0) = \{0\}$ is nonempty and any touching test function has $D_x \varphi = 0 \in A$). |
| `(hT : 0 < T)` | source | Positive horizon $T > 0$ for the open interval $(0, T)$ in `\eqref{HJ-terminal-formula}` (line 527) and Definition 3.1 (line 119). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$ (lines 527, 532). |
| `(hH0 : ∀ x, \lvert H x 0 \rvert ≤ C)` | source | First bound of `\eqref{con:H-Lip-terminal formula}` (line 535). |
| `(hHLip : ∀ x y p q, \lvert H x p - H y q \rvert ≤ C * (‖x - y‖ + ‖p - q‖))` | source | Second bound of `\eqref{con:H-Lip-terminal formula}` (line 536). |
| `{g : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Terminal payoff $g : \mathbb{R}^n \to \mathbb{R}$ (lines 528, 542). |
| `(hg_bdd : ∀ x, \lvert g x \rvert ≤ C)` | source | Implied by `\eqref{con:g-Lip-terminal formula}` (line 542) and strictly weaker than the combined sum bound. |
| `(hg_lip : ∀ x y, \lvert g x - g y \rvert ≤ C * ‖x - y‖)` | source | Implied by `\eqref{con:g-Lip-terminal formula}` (line 542) and strictly weaker than the combined sum bound. |
| `{u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | source | Terminal viscosity solution $u$ (line 574), in the library's `(t, x)` argument order. |
| `(hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))` | source | Boundedness part of $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$ in Definition 3.1 (line 119), kept separate from `IsTerminalViscositySolution`. |
| `(hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))` | source | Uniform continuity part of $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$ in Definition 3.1 (line 119; weaker than spacetime Lipschitzness at line 544), kept separate from `IsTerminalViscositySolution`. |
| `(hu_sol : IsTerminalViscositySolution (Set.Ioo 0 T) (fun _ x p => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) u)` | source | Interior terminal-value viscosity solution of $u_t + H(x, Du) = 0$ on $(0, T) \times \mathbb{R}^n$ (Definition 3.1 with corrected misprint row 8, lines 118–133 and 574), identifying `D_x φ` with its Euclidean gradient via `InnerProductSpace.toDual`. |
| `(hu_term : ∀ x, u (T, x) = g x)` | source | Terminal condition $u(x, T) = g(x)$ of `\eqref{HJ-terminal-formula}` (line 528) and Definition 3.1 (lines 125, 130), kept separate from `IsTerminalViscositySolution`. |
| `(hu_lip : ∀ t ∈ Set.Ioo 0 T, ∀ x y, \lvert u (t, x) - u (t, y) \rvert ≤ R * ‖x - y‖)` | source | Spatial Lipschitz bound $\lVert Du \rVert_{L^\infty(\mathbb{R}^n \times [0, T])} \le R$ (line 575), required only on $(0, T)$ and without temporal Lipschitzness. |
| `t ∈ Set.Icc 0 T` (in conclusion) | source | Extends $t \in (0, T)$ (line 577) to include the valid endpoints $t = 0$ and $t = T$. |
| `x : EuclideanSpace ℝ (Fin n)` (in conclusion) | source | Spatial point $x \in \mathbb{R}^n$ (line 577). |

## Assessment

1. **Strength relative to the source:** Strictly stronger (no excess hypotheses). Coercivity of $H$ is dropped because it serves only to establish existence and Lipschitz regularity of $u$ in Chapter 1, and is never needed once $u$ and its spatial Lipschitz bound $R$ are assumed. Similarly, $C \ge 0$, $R \ge 0$, separate bounds on $g$, `BUC` plus spatial $R$-Lipschitzness on $(0, T)$ in place of spacetime Lipschitzness, and the conclusion for all $t \in [0, T]$ instead of $(0, T)$ are strict strengthenings.
2. **Sign and formula verification:** With $A = \overline{B}(0, R)$, $B = \overline{B}(0, 1)$, $f(x, a, b) = C b$, $h(x, a, b) = H(x, a) - C \langle a, b \rangle$, and terminal payoff $g$, the lower Isaacs Hamiltonian is $\sup_{a \in A} \inf_{b \in B} (C \langle b, p \rangle + H(x, a) - C \langle a, b \rangle) = \sup_{a \in A} (H(x, a) - C \lVert p - a \rVert) = H(x, p)$ for $\lVert p \rVert \le R$. Evaluated at horizon $T$ and starting time $t$, `lowerGameValue` matches Tran's display line 579 term for term. Checked on concrete examples: for $n = 1, T = 1, C = 1, R = 1, H(x, p) = p, g(x) = \sin x$, the solution of $u_t + u_x = 0$ with $u(1, x) = \sin x$ is $u(t, x) = \sin(x + 1 - t)$, and the game gives $\inf_\beta \sup_a (\int_t^1 a(1 - \beta[a])\, ds + \sin(x + \int_t^1 \beta[a]\, ds)) = \sin(x + 1 - t)$ (player II chooses $\beta \equiv 1$; player I tests $a \equiv 1$). For constant $H(x, p) = c_0$ and $g = 0$, $u(t, x) = c_0(T - t)$ matches the payoff $\int_t^T c_0\, ds = c_0(T - t)$.
3. **Non-vacuity and junk values:** Satisfiable both trivially ($H = 0, g = 0, u = 0, C = R = 0, T = 1$) and non-trivially ($H(x, p) = p, g(x) = \sin x, u(t, x) = \sin(x + 1 - t), C = R = T = 1$). Since $R \ge 0$, both $\overline{B}(0, R)$ and $\overline{B}(0, 1)$ contain $0$ and are compact and nonempty; `(f, h, g)` satisfies `IsGameData` with constant $C(1 + 2R)$, so every `sSup` and `sInf` inside `lowerGameValue` is over a nonempty bounded set of reals, with no junk values.
4. **Note fidelity:** The prose and Fidelity section in `vault/PDEBase/HamiltonJacobi/Terminal-Solution-Game-Representation.md` accurately match the Lean signature, the challenge file, and Tran's Theorem 3.11, and properly note the differences and misprint row 8.

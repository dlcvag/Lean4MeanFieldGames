Verdict: PASS

## Premises reconstructed from the source

Source: Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter3-HJ.tex`, Theorem 3.14 (`thm: the Hopf formula`, lines 698–708; proof lines 710–776), problem `HJ-Hopf-formula` (lines 679–684), and hypotheses `con:H-Lip-Hopf formula` and `con:g-Lip-Hopf formula` (lines 687–694).

From the source before comparing against the note and Lean:
- Ambient spatial dimension $n \in \mathbb{N}$ ($\mathbb{R}^n$).
- $H : \mathbb{R}^n \to \mathbb{R}$ is globally Lipschitz: there exists $C > 0$ such that $\lvert H(p) - H(q) \rvert \le C \lvert p - q \rvert$ for all $p, q \in \mathbb{R}^n$ (`con:H-Lip-Hopf formula`).
- Initial datum $u_0 : \mathbb{R}^n \to \mathbb{R}$ is convex and globally Lipschitz (printed `con:g-Lip-Hopf formula` asks $\lVert u_0 \rVert_{L^\infty} + \lVert Du_0 \rVert_{L^\infty} \le C$, which with convexity of $u_0$ forces $u_0$ to be constant; Tran's proof at lines 710–776 uses only Lipschitz continuity and convexity of $u_0$, as logged in row 88 of `paper_registry/misprints/Tran2021.md`).
- $u$ is the Lipschitz viscosity solution of $u_t + H(Du) = 0$ in $\mathbb{R}^n \times (0, T)$ with $u(\cdot, 0) = u_0$ (for every $T > 0$, existence and uniqueness follow from lines 694–695).
- For $(x, T) \in \mathbb{R}^n \times (0, \infty)$,
  $$u(x, T) = \sup_{z \in \mathbb{R}^n}\bigl(x \cdot z - u_0^*(z) - T H(z)\bigr) = \sup_{z \in \mathbb{R}^n}\inf_{y \in \mathbb{R}^n}\bigl(u_0(y) + (x - y) \cdot z - T H(z)\bigr),$$
  where $u_0^*(z) = \sup_{y \in \mathbb{R}^n}(y \cdot z - u_0(y))$ is finite precisely on $Z = \{z \in \mathbb{R}^n : u_0^*(z) < +\infty\}$ (line 712).

## Statement comparison (source vs. note vs. Lean)

- **Source vs. Note (`vault/PDEBase/HamiltonJacobi/Hopf-Formula.md`) vs. Challenge (`Challenges/PDEBase/HamiltonJacobi/HopfFormula.lean:45-59`):**
  1. **Convex + Lipschitz $u_0$ (misprint row 88):** Both the note and Lean drop the printed boundedness $\lVert u_0 \rVert_{L^\infty} \le C$ that would force a convex function on $\mathbb{R}^n$ to be constant, keeping `hu₀ : LipschitzWith C₀ u₀` and `hu₀_cvx : ConvexOn ℝ Set.univ u₀`. This strictly generalizes the printed theorem and matches Tran's proof (`Z ≠ ∅`, Jensen's inequality).
  2. **Solution $u$ quantified as hypothesis:** Rather than picking a fixed canonical solution via existence/uniqueness, `hopf_formula` takes any `u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ` satisfying `hu_lip` on each `[0, T] × ℝⁿ`, `hu_sol` (`IsViscositySolution (Set.Ioo 0 T) ... u`, using `(InnerProductSpace.toDual ℝ _).symm` to evaluate $H$ at the spatial gradient, matching `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean:56-96` on the open time interval $(0, T)$), and `hu_init`. Because such a solution is unique, this matches the book's statement.
  3. **Legendre transform domain $Z$ and `IsLUB`:** Because `u₀*(z) = +∞` when `y ↦ ⟪y, z⟫ - u₀ y` is unbounded above, Lean's real-valued `⨆` / `⨅` would return `0` off $Z$. Both suprema restrict explicitly to `BddAbove (Set.range fun y => ⟪y, z⟫ - u₀ y)` ($z \in Z$, nonempty since convex Lipschitz $u_0$ has a subgradient at $0$), so the inner `⨆` (and dual `⨅`) are genuine and finite, and both outer suprema are asserted via `IsLUB ... (u (T, x))` to avoid outer `sSup` junk.
  4. **Space-time argument order:** Lean uses `(t, x)` matching `IsViscositySolution`, returning `u (T, x)`.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $H = 0$, $u_0(y) = \lVert y \rVert$, $u(t, x) = u_0(x)$: `u₀` is convex, `1`-Lipschitz, unbounded, and $Z = \overline{B}(0, 1)$ gives $u_0^*(z) = 0$ on $Z$, $\sup_{z \in Z} \langle x, z \rangle = \lVert x \rVert = u(T, x)$.
- **Junk values:** Restricting to $z \in Z$ eliminates unbounded-`⨆`/unbounded-`⨅` junk `0`; `IsLUB` eliminates outer `sSup` junk `0`; `(Set.Ioo 0 T)` is open so `IsViscositySolution` agrees strictly with the interior PDE definition; `0 < T` keeps `(0, T)` nonempty.
- **Coherence:** No coherence warnings reported for this note.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | standing | Spatial dimension $\mathbb{R}^n$ in `chapter3-HJ.tex`. |
| `{H : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Space-independent Hamiltonian $H(p)$ (line 685). |
| `{CH : ℝ≥0}` | source | Lipschitz constant for `H` (`con:H-Lip-Hopf formula`, line 688). |
| `(hH : LipschitzWith CH H)` | source | Global Lipschitz continuity of `H` (lines 687–688). |
| `{u₀ : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Initial datum $u_0$ (line 682). |
| `{C₀ : ℝ≥0}` | source | Lipschitz constant for $u_0$ (row 88 of `paper_registry/misprints/Tran2021.md`). |
| `(hu₀ : LipschitzWith C₀ u₀)` | source | Global Lipschitz continuity of $u_0$ (corrected `con:g-Lip-Hopf formula`, row 88). |
| `(hu₀_cvx : ConvexOn ℝ Set.univ u₀)` | source | Convexity of $u_0$ (line 700). |
| `{u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | source | Viscosity solution $u(t, x)$ of the Cauchy problem (line 701). |
| `(hu_lip : ∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K u (Set.Icc 0 T ×ˢ Set.univ))` | source | Lipschitz regularity on $\mathbb{R}^n \times [0, T]$ for every $T > 0$ (line 694). |
| `(hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)` | source | Viscosity solution property of $u_t + H(Du) = 0$ on $(0, T) \times \mathbb{R}^n$ (lines 681, 701). |
| `(hu_init : ∀ x, u (0, x) = u₀ x)` | source | Initial condition $u(0, x) = u_0(x)$ (line 682). |
| `(x : EuclideanSpace ℝ (Fin n))` | source | Spatial evaluation point $x \in \mathbb{R}^n$ (line 702). |
| `{T : ℝ}` | source | Positive time horizon $T > 0$ (line 702). |
| `(hT : 0 < T)` | source | Positivity $T \in (0, \infty)$ (line 702). |

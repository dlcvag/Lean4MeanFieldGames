# Fidelity comparison: `Game-Values-Solve-Isaacs-Equations`

- **Note:** `vault/PDEBase/HamiltonJacobi/Game-Values-Solve-Isaacs-Equations.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.upperGameValue_isViscositySolution` (lines 44–56), `PDEBase.HamiltonJacobi.lowerGameValue_isViscositySolution` (lines 64–76), `PDEBase.HamiltonJacobi.upperGameValue_unique` (lines 83–93), and `PDEBase.HamiltonJacobi.lowerGameValue_unique` (lines 99–109) in `Challenges/PDEBase/HamiltonJacobi/IsaacsEquation.lean`
- **Challenge config:** `Challenges/PDEBase/HamiltonJacobi/IsaacsEquation.json`
- **Source:** `tranHamiltonJacobiEquationsTheory2021` (`literature/books/Tran2021/chapter3-HJ.tex`, Section 3.1, standing setup lines 28–133, Theorem 3.4 `thm:value functions games` lines 184–203, proof lines 433–506)
- **Fingerprint:** `0e4cfb79c01381e731c766fa3ca02d42e1da08bc596b5505a08cd2728dc4f777`

## Premises reconstructed from the source

From Tran (2021), Chapter 3, Section 3.1 (`chapter3-HJ.tex`, lines 28–133 and 184–203):

- **Standing setup (lines 28–77):** Terminal time $T > 0$, compact metric spaces $A, B$ (implicitly nonempty, with their Borel $\sigma$-algebras), and game data $f, h, g$ satisfying `IsGameData f h g C` (continuity of $f, h$; uniform bound and spatial Lipschitz constant $C$ for $f, h, g$).
- **Definition 3.1 (lines 118–133):** A terminal-value viscosity solution of $u_t + H(x, Du) = 0$ in $\mathbb{R}^n \times (0, T)$ with $u(x, T) = g(x)$ is a function $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$ satisfying the reversed test-function inequalities in $\mathbb{R}^n \times (0, T)$ (with the corrected test-function gradient reading of misprint row 8 `TRAN-DEF-TEST-GRADIENT`) and $u(\cdot, T) = g$.
- **Theorem 3.4 (lines 184–203):**
  - (i) The lower value $V$ is the unique viscosity solution in $\mathrm{BUC}(\mathbb{R}^n \times [0, T])$ of the lower Isaacs equation $V_t + H^-(x, DV) = 0$ in $\mathbb{R}^n \times (0, T)$ with $V(\cdot, T) = g$.
  - (ii) The upper value $U$ is the unique viscosity solution in $\mathrm{BUC}(\mathbb{R}^n \times [0, T])$ of the upper Isaacs equation $U_t + H^+(x, DU) = 0$ in $\mathbb{R}^n \times (0, T)$ with $U(\cdot, T) = g$.

## Lean statements

```lean
theorem lowerGameValue_isViscositySolution (hdata : IsGameData f h g C) (hT : 0 < T) :
    IsTerminalViscositySolution (Set.Ioo 0 T)
        (fun _ x p => lowerIsaacsHamiltonian f h x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
        (fun z => lowerGameValue f h g T z.1 z.2) ∧
      (∀ x, lowerGameValue f h g T T x = g x) ∧
      Bornology.IsBounded
        ((fun z : ℝ × EuclideanSpace ℝ (Fin n) => lowerGameValue f h g T z.1 z.2) ''
          (Set.Icc 0 T ×ˢ Set.univ)) ∧
      UniformContinuousOn
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) => lowerGameValue f h g T z.1 z.2)
        (Set.Icc 0 T ×ˢ Set.univ) := by
  sorry

theorem lowerGameValue_unique (hdata : IsGameData f h g C) (hT : 0 < T)
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_sol : IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => lowerIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) v)
    (hv_term : ∀ x, v (T, x) = g x) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      v p = lowerGameValue f h g T p.1 p.2 := by
  sorry
```

`upperGameValue_isViscositySolution` and `upperGameValue_unique` have identical binders with `upperGameValue` and `upperIsaacsHamiltonian`.

## Binder and hypothesis table

*(Common binders appear in all four targets; the last five rows appear in `lowerGameValue_unique` and `upperGameValue_unique`.)*

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{n : ℕ}` | typing | Dimension of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `{A B : Type*}` | typing | Control spaces $A, B$ (line 29). |
| `[MetricSpace A]`, `[MetricSpace B]` | source | "$A, B$ be two compact metric spaces" (line 29). |
| `[CompactSpace A]`, `[CompactSpace B]` | source | "$A, B$ be two compact metric spaces" (line 29). |
| `[Nonempty A]`, `[Nonempty B]` | standing | Implicit in Tran (lines 31–35, 97–102, 148–149) so control/strategy sets are nonempty and $\inf/\sup$ in $V, U, H^-, H^+$ are genuine. |
| `[MeasurableSpace A]`, `[BorelSpace A]`, `[MeasurableSpace B]`, `[BorelSpace B]` | standing | Measurable controls into metric spaces $A, B$ use their Borel $\sigma$-algebras (lines 32–33). |
| `{f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}` | typing | Dynamics vector field $f$ (line 49). |
| `{h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}` | typing | Running payoff $h$ (line 63). |
| `{g : EuclideanSpace ℝ (Fin n) → ℝ}` | typing | Terminal payoff $g$ (line 63). |
| `{C T : ℝ}` | typing | Bound/Lipschitz constant $C$ and terminal horizon $T$. |
| `(hdata : IsGameData f h g C)` | source | Bundles the Section 3.1 game data assumptions (lines 49–77); all 9 fields checked individually below. |
| `hdata.C_nonneg` ($0 \le C$) | source | Tran writes $C > 0$ (lines 49, 63); allowing $C \ge 0$ strictly includes $C = 0$ (`plan.md` section 14). |
| `hdata.f_cont` ($f$ continuous) | source | $f \in C(\mathbb{R}^n \times A \times B)$ (line 52). |
| `hdata.f_bound` (uniform bound on $f$) | source | $\lVert f(x, a, b)\rVert \le C$ (line 53). |
| `hdata.f_lip` (Lipschitz bound on $f$ in $x$) | source | $\lVert f(x_1, a, b) - f(x_2, a, b)\rVert \le C\lVert x_1 - x_2\rVert$ (line 54). |
| `hdata.h_cont` ($h$ continuous) | source | $h \in C(\mathbb{R}^n \times A \times B)$ (line 66). |
| `hdata.h_bound` (uniform bound on $h$) | source | $\lvert h(x, a, b)\rvert \le C$ (line 67). |
| `hdata.h_lip` (Lipschitz bound on $h$ in $x$) | source | $\lvert h(x_1, a, b) - h(x_2, a, b)\rvert \le C\lVert x_1 - x_2\rVert$ (line 68). |
| `hdata.g_bound` (uniform bound on $g$) | source | $\lvert g(x)\rvert \le C$ (line 74). |
| `hdata.g_lip` (Lipschitz bound on $g$) | source | $\lvert g(x_1) - g(x_2)\rvert \le C\lVert x_1 - x_2\rVert$ (line 75). |
| `(hT : 0 < T)` | source | "Fix $T > 0$" (line 28). |
| `*_unique`: `{v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | typing | Competing solution $v$ for uniqueness ("the viscosity solution", lines 188, 195). |
| `*_unique`: `(hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))` | source | Boundedness part of $v \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$ (Definition 3.1, line 119). |
| `*_unique`: `(hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))` | source | Uniform continuity part of $v \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$ (Definition 3.1, line 119). |
| `*_unique`: `(hv_sol : IsTerminalViscositySolution (Set.Ioo 0 T) ... v)` | source | Interior terminal-value viscosity solution of the lower/upper Isaacs PDE (Definition 3.1, lines 120–132). |
| `*_unique`: `(hv_term : ∀ x, v (T, x) = g x)` | source | Terminal condition $v(T, x) = g(x)$ (Definition 3.1 lines 125, 130; Theorem 3.4 lines 192, 199). |

## Conclusion, definitions, witness dependencies, and edge cases

1. **Exact match to Theorem 3.4 (i) and (ii).**
   - `lowerGameValue_isViscositySolution` and `lowerGameValue_unique` establish that $V$ (`lowerGameValue`) is the unique bounded, uniformly continuous terminal-value viscosity solution on $[0, T] \times \mathbb{R}^n$ of $V_t + H^-(x, DV) = 0$ with $V(T, \cdot) = g$.
   - `upperGameValue_isViscositySolution` and `upperGameValue_unique` establish the exact counterpart for $U$ (`upperGameValue`) and $H^+$ (`upperIsaacsHamiltonian`).
   - All signs, Riesz gradient identification `(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm`, terminal-value viscosity inequalities, and time-before-space conventions match Definition 3.1 (corrected per misprint row 8 `TRAN-DEF-TEST-GRADIENT`) and Theorem 3.4.
2. **No junk values.** Under `IsGameData` with nonempty compact metric spaces $A, B$, every `⨆`/`⨅` in `lowerIsaacsHamiltonian` and `upperIsaacsHamiltonian` and every `sInf`/`sSup` and integral in `lowerGameValue` and `upperGameValue` is genuine; test functions in `IsTerminalViscositySolution` are `C¹`, so `fderiv` is genuine.
3. **Witness dependencies.** None of the four theorems introduces existential witnesses or constants.
4. **Non-vacuity.** Satisfied for every $n \in \mathbb{N}$ by $A = B = \text{PUnit}$, $f = 0$, $h = 0$, $g = 0$, $C = 0$, $T = 1$, and $v \equiv 0$.
5. **Challenge configuration and mechanical checks.** All four targets (`upperGameValue_isViscositySolution`, `lowerGameValue_isViscositySolution`, `upperGameValue_unique`, `lowerGameValue_unique`) are listed in `Challenges/PDEBase/HamiltonJacobi/IsaacsEquation.json` (lines 5–8) with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports 0 problems on this branch and no 0-argument `Prop` declarations are involved.

Verdict: PASS

# Fidelity comparison: `Game-Value-Under-Minimax-Condition`

- **Note:** `vault/PDEBase/HamiltonJacobi/Game-Value-Under-Minimax-Condition.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.upperGameValue_eq_lowerGameValue_of_minimax` in `Challenges/PDEBase/HamiltonJacobi/IsaacsEquation.lean` (lines 115–123)
- **Challenge config:** `Challenges/PDEBase/HamiltonJacobi/IsaacsEquation.json`
- **Source:** `tranHamiltonJacobiEquationsTheory2021` (`literature/books/Tran2021/chapter3-HJ.tex`, Section 3.1, standing setup lines 28–102, Definition 3.5 lines 207–213, and Corollary 3.6 lines 218–230)
- **Fingerprint:** `105c169c73eb942ac43f794d4c6823f22e2d4cb88794220e43403edea9181761`

## Premises reconstructed from the source

From Tran (2021), Chapter 3, Section 3.1 (`chapter3-HJ.tex`, lines 28–102, 207–230):

- **Standing setup (lines 28–77):** Terminal time $T > 0$, compact metric spaces $A, B$ (implicitly nonempty, with their Borel $\sigma$-algebras), and game data $f, h, g$ satisfying `IsGameData f h g C` (continuity of $f, h$; uniform bound and spatial Lipschitz constant $C$ for $f, h, g$).
- **Minimax condition (Definition 3.5, lines 207–213):** $H^-(x, p) = H^+(x, p)$ for all $(x, p) \in \mathbb{R}^n \times \mathbb{R}^n$, where $H^-(x, p) = \max_{a \in A} \min_{b \in B} (f(x, a, b) \cdot p + h(x, a, b))$ and $H^+(x, p) = \min_{b \in B} \max_{a \in A} (f(x, a, b) \cdot p + h(x, a, b))$.
- **Corollary 3.6 (lines 218–230):** Letting $H = H^- = H^+$, $U = V$ on $[0, T] \times \mathbb{R}^n$ and this common function is a viscosity solution of the terminal value problem $u_t + H(x, Du) = 0$ in $\mathbb{R}^n \times (0, T)$ with $u(x, T) = g(x)$ on $\mathbb{R}^n$ (where boundedness, uniform continuity, terminal value, and uniqueness come from Theorem 3.4 / `Game-Values-Solve-Isaacs-Equations`).

## Lean statement

```lean
theorem upperGameValue_eq_lowerGameValue_of_minimax (hdata : IsGameData f h g C) (hT : 0 < T)
    (hminimax : IsaacsMinimaxCondition f h) :
    (∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      upperGameValue f h g T p.1 p.2 = lowerGameValue f h g T p.1 p.2) ∧
    IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => lowerIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
      (fun z => upperGameValue f h g T z.1 z.2) := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{n : ℕ}` | typing | State-space dimension of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `{A B : Type*}` | typing | Control spaces $A, B$ (line 29). |
| `[MetricSpace A]`, `[MetricSpace B]` | source | "$A, B$ be two compact metric spaces" (line 29). |
| `[CompactSpace A]`, `[CompactSpace B]` | source | "$A, B$ be two compact metric spaces" (line 29). |
| `[Nonempty A]`, `[Nonempty B]` | standing | Implicit in Tran (lines 31–35, 97–102, 148–149) so control/strategy sets are nonempty and $\inf/\sup$ in $V, U, H^-, H^+$ are genuine. |
| `[MeasurableSpace A]`, `[BorelSpace A]`, `[MeasurableSpace B]`, `[BorelSpace B]` | standing | Measurable controls into metric spaces $A, B$ use their Borel $\sigma$-algebras (lines 32–33). |
| `{f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}` | typing | Dynamics vector field $f$ (line 49). |
| `{h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}` | typing | Running payoff $h$ (line 63). |
| `{g : EuclideanSpace ℝ (Fin n) → ℝ}` | typing | Terminal payoff $g$ (line 63). |
| `{C T : ℝ}` | typing | Bound/Lipschitz constant $C$ and terminal time $T$. |
| `(hdata : IsGameData f h g C)` | source | Bundles the Section 3.1 game data assumptions (lines 49–77); all 9 fields checked individually below. |
| `hdata.C_nonneg` ($0 \le C$) | source | Tran writes $C > 0$ (lines 49, 63); allowing $C \ge 0$ strictly includes the trivial zero-data case $C = 0$ (`plan.md` section 14). |
| `hdata.f_cont` ($f$ continuous) | source | $f \in C(\mathbb{R}^n \times A \times B)$ (line 52). |
| `hdata.f_bound` (uniform bound on $f$) | source | $\lVert f(x, a, b)\rVert \le C$ (line 53). |
| `hdata.f_lip` (Lipschitz bound on $f$ in $x$) | source | $\lVert f(x_1, a, b) - f(x_2, a, b)\rVert \le C\lVert x_1 - x_2\rVert$ (line 54). |
| `hdata.h_cont` ($h$ continuous) | source | $h \in C(\mathbb{R}^n \times A \times B)$ (line 66). |
| `hdata.h_bound` (uniform bound on $h$) | source | $\lvert h(x, a, b)\rvert \le C$ (line 67). |
| `hdata.h_lip` (Lipschitz bound on $h$ in $x$) | source | $\lvert h(x_1, a, b) - h(x_2, a, b)\rvert \le C\lVert x_1 - x_2\rVert$ (line 68). |
| `hdata.g_bound` (uniform bound on $g$) | source | $\lvert g(x)\rvert \le C$ (line 74). |
| `hdata.g_lip` (Lipschitz bound on $g$) | source | $\lvert g(x_1) - g(x_2)\rvert \le C\lVert x_1 - x_2\rVert$ (line 75). |
| `(hT : 0 < T)` | source | "Fix $T > 0$" (line 28). |
| `(hminimax : IsaacsMinimaxCondition f h)` | source | Minimax condition $H^-(x, p) = H^+(x, p)$ for all $x, p \in \mathbb{R}^n$ (Definition 3.5 line 210, assumed in Corollary 3.6 line 219). |

## Conclusion, definitions, witness dependencies, and edge cases

1. **Exact match to Corollary 3.6 and coordination with Theorem 3.4.**
   - Conjunct 1 gives $U(t, x) = V(t, x)$ for all $(t, x) \in [0, T] \times \mathbb{R}^n$.
   - Conjunct 2 gives `IsTerminalViscositySolution` on `(0, T) × ℝ^n` for `upperGameValue` (which equals `lowerGameValue` on $[0, T] \times \mathbb{R}^n$) with Hamiltonian `lowerIsaacsHamiltonian` (which equals `upperIsaacsHamiltonian` by `hminimax`), identifying the spatial Fréchet derivative with its Riesz dual gradient via `(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm`. The reversed terminal-value test inequalities of `IsTerminalViscositySubsolution` / `IsTerminalViscositySupersolution` match Tran Definition 3.1 (lines 118–133, with the corrected test-function gradient reading of misprint row 8 `TRAN-DEF-TEST-GRADIENT`).
   - As both Statement (line 19) and Fidelity (line 32) note explicitly, boundedness, uniform continuity on $[0, T] \times \mathbb{R}^n$, the terminal condition $U(T, \cdot) = g$, and uniqueness are provided by Theorem 3.4 (`Game-Values-Solve-Isaacs-Equations`) and not repeated here.
2. **No junk values.** Under `IsGameData` with nonempty compact metric spaces $A, B$, for every $(x, p)$ the continuous function $(a, b) \mapsto \langle f(x, a, b), p \rangle + h(x, a, b)$ is bounded on nonempty compact $A \times B$, so all `⨆` and `⨅` in `lowerIsaacsHamiltonian` and `upperIsaacsHamiltonian` are genuine attained extrema. Likewise all `sInf`/`sSup` and integrals in `upperGameValue` and `lowerGameValue` are genuine.
3. **Witness dependencies.** There are no existential witnesses or constants in the conclusion.
4. **Non-vacuity.** Satisfied by Tran's Example 3.7 ($n = 2$, $A = B = [-1, 1]$, $f(x, a, b) = (a, b)$, $h = 0$, $g = 0$, $C = \sqrt{2}$, $T = 1$) as well as the trivial case $A = B = \text{PUnit}$, $f = 0$, $h = 0$, $g = 0$, $C = 0$, $T = 1$.
5. **Challenge configuration and mechanical checks.** `PDEBase.HamiltonJacobi.upperGameValue_eq_lowerGameValue_of_minimax` is listed in `Challenges/PDEBase/HamiltonJacobi/IsaacsEquation.json` (line 9) with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports 0 problems on this branch and no 0-argument `Prop` declarations are involved.

Verdict: PASS

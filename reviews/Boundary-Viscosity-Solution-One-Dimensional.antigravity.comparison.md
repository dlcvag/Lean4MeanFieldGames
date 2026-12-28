# Fidelity audit: `Boundary-Viscosity-Solution-One-Dimensional`

- **Note:** `vault/PDEBase/HamiltonJacobi/Boundary-Viscosity-Solution-One-Dimensional.md`
- **Lean declarations (6):**
  - `PDEBase.HamiltonJacobi.IsBoundaryViscositySubsolution1D` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:107–112`)
  - `PDEBase.HamiltonJacobi.IsBoundaryViscositySupersolution1D` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:116–121`)
  - `PDEBase.HamiltonJacobi.IsBoundaryViscositySolution1D` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:124–125`)
  - `PDEBase.HamiltonJacobi.IsStateConstraintViscositySolution1D` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:128–132`)
  - `PDEBase.HamiltonJacobi.IsDirichletViscositySolution1D` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:135–136`)
  - `PDEBase.HamiltonJacobi.IsNeumannViscositySolution1D` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:139–140`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `60c48393216348f8abf15431ba2231b6e6493653a6e4dd56f96aadadb6064ac0`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix E (`literature/books/Tran2021/appendix-boundary-value.tex`), Definition E.1 (lines 35–58), state-constraint problems (lines 74–90), Dirichlet problems (lines 155–171), Neumann problems (lines 239–256), specialized to $n = 1$ (as used in Examples E.2, E.4, and E.6, lines 92–128, 174–201, 259–290).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-boundary-value.tex`:
- Standing setting (lines 22–30) for $n = 1$: $U \subset \mathbb{R}$ is an open bounded set (e.g., an open interval $(a, b)$); $F : \overline{U} \times \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and $B : \partial U \times \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ are continuous; $u \in C(\overline{U})$.
- **Definition E.1** (lines 35–58) in $n = 1$:
  - Subsolution: for every $\varphi \in C^1(\overline{U})$ such that $u - \varphi$ has a strict maximum at $x_0 \in \overline{U}$, $F(x_0, u(x_0), \varphi'(x_0)) \le 0$ if $x_0 \in U$, and $\min\{F, B\}(x_0, u(x_0), \varphi'(x_0)) \le 0$ if $x_0 \in \partial U$.
  - Supersolution: dual with strict minimum at $x_0 \in \overline{U}$, $F \ge 0$ if $x_0 \in U$, and $\max\{F, B\} \ge 0$ if $x_0 \in \partial U$.
  - Solution: both subsolution and supersolution.
- **Special cases** in $n = 1$:
  - State-constraint (lines 74–90): $F(x, u, u') \le 0$ in $U$ and $F(x, u, u') \ge 0$ on $\overline{U}$ in the viscosity sense.
  - Dirichlet (lines 155–171): special case with $B(x, z, p) = z - g(x)$ for $g \in C(\partial U)$.
  - Neumann (lines 239–256): special case with $B(x, z, p) = p\,\gamma(x) - g(x)$ for $g \in C(\partial U)$ and $\gamma \in C(\partial U, \mathbb{R})$ satisfying $n(x)\,\gamma(x) > 0$ on $\partial U$.

## Binder and hypothesis audit

Every binder appearing across the 6 definitions in `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:107–140` is listed below (none uses a bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `U` | `(U : Set ℝ)` | source | Domain $U \subseteq \mathbb{R}$ ($n = 1$ specialization); openness and boundedness are kept outside the predicates as in `Boundary-Viscosity-Solution`. |
| `F` | `(F : ℝ → ℝ → ℝ → ℝ)` | source | Interior operator $F(x, z, p)$ on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ (only evaluated on `U ∪ frontier U`). |
| `B` | `(B : ℝ → ℝ → ℝ → ℝ)` | source | General boundary operator $B(x, z, p)$ (in `Subsolution1D`, `Supersolution1D`, `Solution1D`; only evaluated on `frontier U`). |
| `g` | `(g : ℝ → ℝ)` | source | Boundary datum $g$ (in `DirichletViscositySolution1D` and `NeumannViscositySolution1D`; only evaluated on `frontier U`; continuity on $\partial U$ is left to theorems). |
| `γ` | `(γ : ℝ → ℝ)` | source | Boundary direction $\gamma$ (in `NeumannViscositySolution1D`; only evaluated on `frontier U`; continuity and obliqueness $n(x)\,\gamma(x) > 0$ are left to theorems). |
| `u` | `(u : ℝ → ℝ)` | source | Candidate function $u : \mathbb{R} \to \mathbb{R}$ (only evaluated on `closure U`; continuity on $\overline{U}$ is kept outside the predicate per library convention). |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `IsBoundaryViscositySubsolution1D`, `IsBoundaryViscositySupersolution1D`, and `IsBoundaryViscositySolution1D` reproduce the $\mathbb{R}^n$ definitions word for word on $\mathbb{R}$ with `deriv φ x₀` in place of `gradient φ x₀`.
   - `IsStateConstraintViscositySolution1D` requires the interior subsolution inequality `F x₀ (u x₀) (deriv φ x₀) ≤ 0` for `x₀ ∈ U` at strict maxima of `u - φ` on `closure U`, conjoined with `IsBoundaryViscositySupersolution1D U F F u` (whose boundary test `0 ≤ max F F` simplifies to `0 ≤ F`, giving $F \ge 0$ on `closure U`).
   - `IsDirichletViscositySolution1D` specializes `IsBoundaryViscositySolution1D` to `B x z _ = z - g x`.
   - `IsNeumannViscositySolution1D` specializes `IsBoundaryViscositySolution1D` to `B x _ p = p * γ x - g x`.
2. **Carrier / type — PASS:**
   - Uses `ℝ` directly rather than `EuclideanSpace ℝ (Fin 1)`, matching the one-dimensional setting of Examples E.2, E.4, and E.6 and keeping domain/regularity/obliqueness hypotheses outside the predicates (consistent with `Boundary-Viscosity-Solution` and `Boundary-Viscosity-Special-Problems`).
3. **Well-defined independently of representatives — PASS:**
   - Only the values of `u` on `closure U`, `F` on `U ∪ frontier U` (`= closure U` for open `U`), and `B`, `g`, `γ` on `frontier U` enter the definitions; modifying any function outside those sets does not alter any predicate.
4. **Characterizes what the source means — PASS:**
   - Under Tran's standing hypotheses for $n = 1$ ($U \subset \mathbb{R}$ open bounded, $u \in C(\overline{U})$, continuous $F, B, g, \gamma$, $n(x)\,\gamma(x) > 0$ on $\partial U$), globally $C^1$ test functions on $\mathbb{R}$ have the same restrictions and derivatives on $\overline{U}$ as $C^1(\overline{U})$ test functions, and `ℝ` is canonically isometric to `EuclideanSpace ℝ (Fin 1)` (proved in `Boundary-Viscosity-One-Dimensional-Equivalence`). Hence all six predicates characterize Tran Definition E.1 and its state-constraint, Dirichlet, and Neumann cases in dimension one.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` is used. `deriv φ x₀` is applied exclusively to test functions satisfying `ContDiff ℝ 1 φ`, which are everywhere differentiable on $\mathbb{R}$, so `deriv φ x₀` is always the genuine classical derivative $\varphi'(x_0)$ and never Lean's junk `0`.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Each notion is satisfiable (Examples E.2, E.4, E.6: `State-Constraint-Example`, `Dirichlet-Viscosity-Example`, `Neumann-Viscosity-Example`) and falsifiable ($v \equiv 0$ in `State-Constraint-Example`).
- **Docstrings and note prose:** All 6 docstrings in `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:106–140` are accurate, and `vault/PDEBase/HamiltonJacobi/Boundary-Viscosity-Solution-One-Dimensional.md` matches the Lean definitions cleanly (citing `[[Boundary-Viscosity-Solution]]` and `[[Boundary-Viscosity-Special-Problems]]`, which together document the omitted regularity/obliqueness hypotheses).
- **Mechanical `mfg.py coherence` check:** No problems and no `Prop`-without-arguments warnings for `Boundary-Viscosity-Solution-One-Dimensional`.

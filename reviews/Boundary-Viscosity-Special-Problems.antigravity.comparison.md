# Fidelity audit: `Boundary-Viscosity-Special-Problems`

- **Note:** `vault/PDEBase/HamiltonJacobi/Boundary-Viscosity-Special-Problems.md`
- **Lean declarations (3):**
  - `PDEBase.HamiltonJacobi.IsStateConstraintViscositySolution` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:78–85`)
  - `PDEBase.HamiltonJacobi.IsDirichletViscositySolution` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:89–93`)
  - `PDEBase.HamiltonJacobi.IsNeumannViscositySolution` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:97–102`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `87e089cd253dbe70d57311b61332765e82d5f917c237cb37754318b49488ab24`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix E (`literature/books/Tran2021/appendix-boundary-value.tex`): state-constraint problems (Section E.1, lines 73–90), Dirichlet problems (Section E.2, lines 154–171), and Neumann problems (Section E.3, lines 237–256), built on Definition E.1 (lines 22–58).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-boundary-value.tex` (lines 22–30, 73–90, 154–171, 237–256):
- Standing setting (lines 22–30): $U \subset \mathbb{R}^n$ is an open, bounded domain with smooth boundary; $F : \overline{U} \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ is continuous; $u \in C(\overline{U})$.
- **State-constraint problem** (`\eqref{HJ-state-constraint}`, lines 74–90): $F(x, u, Du) \le 0$ in $U$ and $F(x, u, Du) \ge 0$ on $\overline{U}$ in the viscosity sense (equivalently $F = 0$ in $U$ and $F \ge 0$ on $\partial U$: subsolution test in $U$ only, supersolution test on $\overline{U}$).
- **Dirichlet problem** (`\eqref{HJ-Dirichlet}`, lines 155–171): given $g \in C(\partial U)$, special case of Definition E.1 with $B(x, z, p) = z - g(x)$.
- **Neumann problem** (`\eqref{HJ-Neumann}`, lines 239–256): given $g \in C(\partial U)$ and $\gamma \in C(\partial U, \mathbb{R}^n)$ satisfying the obliqueness condition $n(x) \cdot \gamma(x) > 0$ on $\partial U$ (where $n(x)$ is the outer unit normal), special case of Definition E.1 with $B(x, z, p) = p \cdot \gamma(x) - g(x)$.

## Binder and hypothesis audit

Every binder appearing across `IsStateConstraintViscositySolution`, `IsDirichletViscositySolution`, and `IsNeumannViscositySolution` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:78–102`) is listed below (none uses a bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient spatial dimension $n$ of $\mathbb{R}^n$ (includes $n = 0$). |
| `U` | `(U : Set (EuclideanSpace ℝ (Fin n)))` | source | Domain $U \subseteq \mathbb{R}^n$; openness, boundedness, and smooth boundary are kept outside the predicates as in `Boundary-Viscosity-Solution`. |
| `F` | `(F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Interior PDE operator $F(x, z, p)$, extended to $\mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n$ (only evaluated on `U ∪ frontier U`). |
| `g` | `(g : EuclideanSpace ℝ (Fin n) → ℝ)` | source | Boundary datum $g$ in `IsDirichletViscositySolution` and `IsNeumannViscositySolution` (only evaluated on `frontier U`; continuity on $\partial U$ is left to theorems). |
| `γ` | `(γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))` | source | Boundary direction $\gamma$ in `IsNeumannViscositySolution` (only evaluated on `frontier U`; continuity and obliqueness $n(x) \cdot \gamma(x) > 0$ are left to theorems, disclosed in `## Fidelity` line 31). |
| `u` | `(u : EuclideanSpace ℝ (Fin n) → ℝ)` | source | Candidate function $u$, extended to $\mathbb{R}^n$ (only evaluated on `closure U`; continuity on $\overline{U}$ is kept outside the predicate per library convention). |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `IsStateConstraintViscositySolution U F u` conjoins the interior subsolution test (`∀ φ, ContDiff ℝ 1 φ → ∀ x₀ ∈ U, (∀ y ∈ closure U, y ≠ x₀ → u y - φ y < u x₀ - φ x₀) → F x₀ (u x₀) (gradient φ x₀) ≤ 0`) with `IsBoundaryViscositySupersolution U F F u` (whose boundary test `0 ≤ max F F` reduces to `0 ≤ F`, so $F \ge 0$ on `U ∪ frontier U = closure U`).
   - `IsDirichletViscositySolution U F g u` is `IsBoundaryViscositySolution U F (fun x z _ => z - g x) u`.
   - `IsNeumannViscositySolution U F γ g u` is `IsBoundaryViscositySolution U F (fun x _ p => inner ℝ p (γ x) - g x) u`.
2. **Carrier / type — PASS:**
   - Uses `EuclideanSpace ℝ (Fin n)` (`plan.md` section 14) and keeps regularity/domain/obliqueness conditions outside the predicates, matching `Boundary-Viscosity-Solution` and `StaticViscosity`, and matching `## Statement` and `## Fidelity` verbatim.
3. **Well-defined independently of representatives — PASS:**
   - The predicates depend only on `u` on `closure U`, `F` on `U ∪ frontier U` (`= closure U` for open `U`), and `g, γ` on `frontier U`. Changing any function outside those sets leaves all three predicates unchanged.
4. **Characterizes what the source means — PASS:**
   - Under Tran's standing hypotheses ($U \subset \mathbb{R}^n$ open bounded smooth, $u \in C(\overline{U})$, continuous $F, g, \gamma$, $n(x) \cdot \gamma(x) > 0$ on $\partial U$), globally $C^1$ test functions on $\mathbb{R}^n$ match $C^1(\overline{U})$ test functions on $\overline{U}$. For state-constraint problems, testing strict maxima on $\overline{U}$ at interior points $x_0 \in U$ matches Definition E.1(a) with $B \equiv -1$ (and coincides with local strict maxima in $U$ for $u \in C(\overline{U})$ via adding a smooth nonnegative bump vanishing near $x_0$), while `IsBoundaryViscositySupersolution U F F u` gives $F \ge 0$ on $\overline{U}$. For Dirichlet and Neumann problems, the boundary operators $z - g(x)$ and $\langle p, \gamma(x)\rangle - g(x)$ match Sections E.2 and E.3 verbatim.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` is used. `gradient φ x₀` is applied only to $\varphi$ with `ContDiff ℝ 1 φ`, so it is always the genuine classical gradient $D\varphi(x_0)$, never Lean's junk `0`.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Each notion is satisfiable (`State-Constraint-Example`, `Dirichlet-Viscosity-Example`, `Neumann-Viscosity-Example`, via the $n = 1$ equivalence) and falsifiable ($v \equiv 0$ in `State-Constraint-Example`).
- **Docstrings and note prose:** All 3 docstrings in `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:76–102` are accurate, and `vault/PDEBase/HamiltonJacobi/Boundary-Viscosity-Special-Problems.md` matches the Lean definitions cleanly, explicitly disclosing all differences (including the obliqueness condition $n(x) \cdot \gamma(x) > 0$ and continuity of $g, \gamma$) in `## Fidelity` line 31.
- **Mechanical `mfg.py coherence` check:** No problems and no `Prop`-without-arguments warnings for `Boundary-Viscosity-Special-Problems`.

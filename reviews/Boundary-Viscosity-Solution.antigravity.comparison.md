# Fidelity audit: `Boundary-Viscosity-Solution`

- **Note:** `vault/PDEBase/HamiltonJacobi/Boundary-Viscosity-Solution.md`
- **Lean declarations (3):**
  - `PDEBase.HamiltonJacobi.IsBoundaryViscositySubsolution` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:40–48`)
  - `PDEBase.HamiltonJacobi.IsBoundaryViscositySupersolution` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:55–63`)
  - `PDEBase.HamiltonJacobi.IsBoundaryViscositySolution` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:70–74`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `e2a0cd77fed74ff9db66edeb25518cba2d1e0cf92366e8a0fbe62741cd2ac809`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix E (`literature/books/Tran2021/appendix-boundary-value.tex`), standing setting (lines 22–30) and Definition E.1 (lines 35–58).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-boundary-value.tex` (lines 22–58):
- Standing setting (lines 22–30): $U \subset \mathbb{R}^n$ is an open, bounded domain with smooth boundary; $F : \overline{U} \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ and $B : \partial U \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ are given continuous functions.
- Boundary value problem `\eqref{HJ-boundary}`: $F(x, u, Du) = 0$ in $U$, $B(x, u, Du) = 0$ on $\partial U$.
- **Definition E.1** (lines 35–58): let $u \in C(\overline{U})$.
  - **(a) Viscosity subsolution:** for every $\varphi \in C^1(\overline{U})$ such that $u - \varphi$ has a strict maximum $x_0 \in \overline{U}$, $F(x_0, u(x_0), D\varphi(x_0)) \le 0$ if $x_0 \in U$, or $\min\{F(x_0, u(x_0), D\varphi(x_0)), B(x_0, u(x_0), D\varphi(x_0))\} \le 0$ if $x_0 \in \partial U$.
  - **(b) Viscosity supersolution:** for every $\varphi \in C^1(\overline{U})$ such that $u - \varphi$ has a strict minimum $x_0 \in \overline{U}$, $F(x_0, u(x_0), D\varphi(x_0)) \ge 0$ if $x_0 \in U$, or $\max\{F(x_0, u(x_0), D\varphi(x_0)), B(x_0, u(x_0), D\varphi(x_0))\} \ge 0$ if $x_0 \in \partial U$.
  - **(c) Viscosity solution:** both a viscosity subsolution and a viscosity supersolution to `\eqref{HJ-boundary}`.

## Binder and hypothesis audit

Every binder of `IsBoundaryViscositySubsolution`, `IsBoundaryViscositySupersolution`, and `IsBoundaryViscositySolution` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:40–74`) is listed below (none uses a bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient spatial dimension $n$ of $\mathbb{R}^n$ (explicit Euclidean setting; includes $n = 0$). |
| `U` | `(U : Set (EuclideanSpace ℝ (Fin n)))` | source | Domain $U \subseteq \mathbb{R}^n$. The source assumes $U$ open, bounded, with smooth boundary; Lean keeps regularity of $U$ outside the predicate, as disclosed in `## Statement` and `## Fidelity`. |
| `F` | `(F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Interior PDE operator $F(x, z, p)$, extended to total functions on $\mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n$ (only evaluated on `U ∪ frontier U`). |
| `B` | `(B : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Boundary operator $B(x, z, p)$, extended to total functions on $\mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n$ (only evaluated on `frontier U`). |
| `u` | `(u : EuclideanSpace ℝ (Fin n) → ℝ)` | source | Candidate function $u$, extended to $\mathbb{R}^n$ (only evaluated on `closure U`); keeping continuity outside viscosity-solution predicates matches `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean`. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `IsBoundaryViscositySubsolution` tests every globally $C^1$ function `φ : EuclideanSpace ℝ (Fin n) → ℝ` (`ContDiff ℝ 1 φ`) and every `x₀ ∈ closure U` where `∀ y ∈ closure U, y ≠ x₀ → u y - φ y < u x₀ - φ x₀` (strict maximum on `closure U`), requiring `x₀ ∈ U → F x₀ (u x₀) (gradient φ x₀) ≤ 0` and `x₀ ∈ frontier U → min (F x₀ (u x₀) (gradient φ x₀)) (B x₀ (u x₀) (gradient φ x₀)) ≤ 0`.
   - `IsBoundaryViscositySupersolution` is the exact dual with strict minimum `u x₀ - φ x₀ < u y - φ y`, `0 ≤ F`, and `0 ≤ max F B`.
   - `IsBoundaryViscositySolution` is the conjunction of the two.
   - For open $U$, $U$ and `frontier U` partition `closure U` disjointly, so exactly one branch triggers at each $x_0 \in \overline{U}$. For non-open $U$, points in `U ∩ frontier U` trigger both implications (which simplifies to $F \le 0$ / $0 \le F$), as disclosed in `## Fidelity` line 35.
2. **Carrier / type — PASS:**
   - Uses `EuclideanSpace ℝ (Fin n)` (`plan.md` section 14) with total maps `F, B, u` and an arbitrary `U : Set (EuclideanSpace ℝ (Fin n))`, leaving openness/boundedness/smoothness of $U$ and continuity of $u, F, B$ to theorems. This matches the library convention of `PDEBase.Spec.HamiltonJacobi.StaticViscosity` and agrees verbatim with `## Statement`.
3. **Well-defined independently of representatives — PASS:**
   - All three predicates read `u` solely at points of `closure U`, `F` solely on `U ∪ frontier U` (`= closure U` for open $U$), and `B` solely on `frontier U`. Modifying `u`, `F`, or `B` outside those domains leaves the truth values unchanged.
4. **Characterizes what the source means (Tran Definition E.1) — PASS:**
   - Under Tran's standing hypotheses ($U \subset \mathbb{R}^n$ open, bounded, with smooth boundary, $u \in C(\overline{U})$, $F$ and $B$ continuous), every $\varphi \in C^1(\overline{U})$ extends to a globally $C^1$ function $\tilde\varphi \in C^1(\mathbb{R}^n)$ with the same values and gradient on $\overline{U}$ (smooth-boundary / Whitney extension), and conversely every $\varphi \in C^1(\mathbb{R}^n)$ restricts to $C^1(\overline{U})$ with the same gradient on $\overline{U}$. Hence the three Lean predicates characterize Tran Definition E.1(a)–(c) exactly on Tran's domain.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` is used. `gradient φ x₀` is applied solely to test functions satisfying `ContDiff ℝ 1 φ` (globally $C^1$ on $\mathbb{R}^n$), so $\varphi$ is everywhere differentiable and `gradient φ x₀` is always the genuine classical gradient $D\varphi(x_0)$, never Lean's junk `0`.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Satisfiable (e.g., on $U = (0, 1)$, `Dirichlet-Viscosity-Example`, `Neumann-Viscosity-Example`, and $u(x) = e^{x - 1}$ in `State-Constraint-Example`) and falsifiable (e.g., $v \equiv 0$ in `State-Constraint-Example`).
- **Docstrings and note prose:** The docstrings in `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:35–74` accurately describe the definitions. `vault/PDEBase/HamiltonJacobi/Boundary-Viscosity-Solution.md` accurately states the Lean definitions in `## Statement` and discloses the domain/regularity generalizations and test-function extension in `## Fidelity`. (Minor note on `## Behaviour` line 27: Tran's Definition 1.5 at `chapter1-HJ.tex:316–331` is the strict-extremum touching-function definition for the Cauchy equation, while static equations use Definition 1.9 at `chapter1-HJ.tex:475–486`; on $U = \mathbb{R}^n$ for continuous $u$, strict global extrema against $C^1(\mathbb{R}^n)$ are indeed equivalent to local strict extrema / Fréchet differentials by adding a smooth rapidly growing radial bump vanishing near $x_0$.)
- **Mechanical `mfg.py coherence` check:** No problems and no `Prop`-without-arguments warnings for `Boundary-Viscosity-Solution`.

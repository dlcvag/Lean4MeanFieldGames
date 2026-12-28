Verdict: PASS

# Fidelity Audit: `Periodic-Viscosity-Uniqueness-Lipschitz`

- **Note:** `vault/PDEBase/HamiltonJacobi/Periodic-Viscosity-Uniqueness-Lipschitz.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.periodic_viscosity_unique_of_lip_left`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/PeriodicComparisonLipschitz.lean`
- **Specs:** `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $d \in \mathbb{N}$, $T > 0$, and $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ be $C^2$ and $\mathbb{Z}^d$-periodic in $x$: $H(x + k, p) = H(x, p)$ for all $k \in \mathbb{Z}^d$ and $x, p \in \mathbb{R}^d$.
- Let $u, v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be continuous on $[0, T] \times \mathbb{R}^d$ and $\mathbb{Z}^d$-periodic in $x$ for each $t \in [0, T]$.
- Suppose $u$ and $v$ are viscosity solutions (both subsolution and supersolution) of $\partial_t w + H(x, D_x w) = 0$ on $(0, T) \times \mathbb{R}^d$ (with spatial gradient covector mapped via the Riesz isomorphism), with $u(0, x) = v(0, x)$ for all $x \in \mathbb{R}^d$.
- Suppose $C_L \ge 0$ and $\lvert u(t, x) - u(t, y) \rvert \le C_L \|x - y\|$ for all $t \in [0, T]$ and $x, y \in \mathbb{R}^d$.
- **Claim:** $v(t, x) = u(t, x)$ for all $t \in [0, T]$ and $x \in \mathbb{R}^d$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{d : ℕ}` | source | Spatial dimension $d$. |
| `{T : ℝ}` | source | Time horizon $T$. |
| `(hT : 0 < T)` | source | Ensures nondegenerate interval $(0, T)$. |
| `{H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$. |
| `(hH_cd : ContDiff ℝ 2 (Function.uncurry H))` | source | $H \in C^2(\mathbb{R}^d \times \mathbb{R}^d)$. |
| `(hH_per : ∀ p, IsPeriodic (fun x ↦ H x p))` | source | $\mathbb{Z}^d$-periodicity of $H$ in $x$: `∀ k : Fin d → ℤ, ∀ x, H (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) p = H x p`. |
| `{u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Two candidate viscosity solutions $u$ and $v$. |
| `(hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))` | source | Continuity of $u$ on $[0, T] \times \mathbb{R}^d$. |
| `(hv_cont : ContinuousOn v (Icc 0 T ×ˢ univ))` | source | Continuity of $v$ on $[0, T] \times \mathbb{R}^d$. |
| `(hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (fun x ↦ u (t, x)))` | source | $\mathbb{Z}^d$-periodicity of $u(t, \cdot)$ for all $t \in [0, T]$. |
| `(hv_per : ∀ t ∈ Icc 0 T, IsPeriodic (fun x ↦ v (t, x)))` | source | $\mathbb{Z}^d$-periodicity of $v(t, \cdot)$ for all $t \in [0, T]$. |
| `(hu_sol : IsViscositySolution (Ioo 0 T) (fun _ x p ↦ H x (toDual.symm p)) u)` | source | Conjunction `IsViscositySubsolution ... u ∧ IsViscositySupersolution ... u` on $(0, T) \times \mathbb{R}^d$ (using `ContDiff ℝ 1 φ` and relative local extrema on the open set `Ioo 0 T ×ˢ univ`). |
| `(hv_sol : IsViscositySolution (Ioo 0 T) (fun _ x p ↦ H x (toDual.symm p)) v)` | source | Conjunction `IsViscositySubsolution ... v ∧ IsViscositySupersolution ... v` on $(0, T) \times \mathbb{R}^d$. |
| `(hinit : ∀ x, u (0, x) = v (0, x))` | source | Equal initial data $u(0, x) = v(0, x)$. |
| `{C_L : ℝ}` | source | Spatial Lipschitz constant for $u$. |
| `(hCL : 0 ≤ C_L)` | source | Nonnegativity $C_L \ge 0$. |
| `(hu_lip : ∀ t ∈ Icc 0 T, ∀ x y, abs(u (t, x) - u (t, y)) ≤ C_L * ‖x - y‖)` | source | Uniform spatial $C_L$-Lipschitz bound on $u$ for all $t \in [0, T]$. |

## Proof sketch (project lemma, `plan.md` §7)

Since `hu_sol` and `hv_sol` each supply both subsolution and supersolution properties, and `hinit` gives both $u(0, x) \le v(0, x)$ and $v(0, x) \le u(0, x)$:

1. Apply `periodic_viscosity_le_of_lip_left` to $(u, v)$ (using `hu_sol.1`, `hv_sol.2`, `hu_lip`) to obtain $u(t, x) \le v(t, x)$ for all $t \in [0, T]$, $x \in \mathbb{R}^d$.
2. Apply `periodic_viscosity_le_of_lip_right` to $(v, u)$ (using `hv_sol.1`, `hu_sol.2`, `hu_lip`) to obtain $v(t, x) \le u(t, x)$ for all $t \in [0, T]$, $x \in \mathbb{R}^d$.

By antisymmetry, $v(t, x) = u(t, x)$ for all $t \in [0, T]$ and $x \in \mathbb{R}^d$.

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean. Because `Ioo 0 T` is open, `IsLocalMaxOn` / `IsLocalMinOn` on `Ioo 0 T ×ˢ univ` are ambient local extrema and `fderiv ℝ φ` is always genuine.
2. **Edge cases and junk values:** Same as the two comparison lemmas (`d = 0`, `C_L = 0`, `hT : 0 < T`). No junk values occur.
3. **Constants and witnesses:** None in the conclusion.
4. **Vacuity and fidelity:** Non-vacuous (e.g., $u = v = 0$, $H = 0$, $C_L = 0$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.

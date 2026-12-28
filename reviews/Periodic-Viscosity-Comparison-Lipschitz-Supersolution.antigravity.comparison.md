Verdict: PASS

# Fidelity Audit: `Periodic-Viscosity-Comparison-Lipschitz-Supersolution`

- **Note:** `vault/PDEBase/HamiltonJacobi/Periodic-Viscosity-Comparison-Lipschitz-Supersolution.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_right`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/PeriodicComparisonLipschitz.lean`
- **Specs:** `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $d \in \mathbb{N}$, $T > 0$, and $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ be $C^2$ and $\mathbb{Z}^d$-periodic in $x$: $H(x + k, p) = H(x, p)$ for all $k \in \mathbb{Z}^d$ and $x, p \in \mathbb{R}^d$.
- Let $u, v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be continuous on $[0, T] \times \mathbb{R}^d$ and $\mathbb{Z}^d$-periodic in $x$ for each $t \in [0, T]$.
- Suppose $u$ is a viscosity subsolution and $v$ is a viscosity supersolution of $\partial_t w + H(x, D_x w) = 0$ on $(0, T) \times \mathbb{R}^d$ (with spatial gradient covector mapped to $\mathbb{R}^d$ via the Riesz isomorphism), with $u(0, x) \le v(0, x)$ for all $x \in \mathbb{R}^d$.
- Suppose $C_L \ge 0$ and $\lvert v(t, x) - v(t, y) \rvert \le C_L \|x - y\|$ for all $t \in [0, T]$ and $x, y \in \mathbb{R}^d$.
- **Claim:** $u(t, x) \le v(t, x)$ for all $t \in [0, T]$ and $x \in \mathbb{R}^d$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{d : ℕ}` | source | Spatial dimension $d$. |
| `{T : ℝ}` | source | Time horizon $T$. |
| `(hT : 0 < T)` | source | Ensures nondegenerate interval $(0, T)$. |
| `{H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$. |
| `(hH_cd : ContDiff ℝ 2 (Function.uncurry H))` | source | $H \in C^2(\mathbb{R}^d \times \mathbb{R}^d)$. |
| `(hH_per : ∀ p, IsPeriodic (fun x ↦ H x p))` | source | $\mathbb{Z}^d$-periodicity of $H$ in $x$: `∀ k : Fin d → ℤ, ∀ x, H (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) p = H x p`. |
| `{u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Candidate subsolution $u$ and supersolution $v$. |
| `(hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))` | source | Continuity of $u$ on $[0, T] \times \mathbb{R}^d$. |
| `(hv_cont : ContinuousOn v (Icc 0 T ×ˢ univ))` | source | Continuity of $v$ on $[0, T] \times \mathbb{R}^d$. |
| `(hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (fun x ↦ u (t, x)))` | source | $\mathbb{Z}^d$-periodicity of $u(t, \cdot)$ for all $t \in [0, T]$. |
| `(hv_per : ∀ t ∈ Icc 0 T, IsPeriodic (fun x ↦ v (t, x)))` | source | $\mathbb{Z}^d$-periodicity of $v(t, \cdot)$ for all $t \in [0, T]$. |
| `(hu_sub : IsViscositySubsolution (Ioo 0 T) (fun _ x p ↦ H x (toDual.symm p)) u)` | source | Viscosity subsolution on $(0, T) \times \mathbb{R}^d$: for every `φ` with `ContDiff ℝ 1 φ`, `t₀ ∈ Ioo 0 T`, `x₀`, and `IsLocalMaxOn (u - φ) (Ioo 0 T ×ˢ univ) (t₀, x₀)`, `fderiv ℝ φ (t₀, x₀) (1, 0) + H x₀ (toDual.symm ((fderiv ℝ φ (t₀, x₀)).comp inr)) ≤ 0`. |
| `(hv_sup : IsViscositySupersolution (Ioo 0 T) (fun _ x p ↦ H x (toDual.symm p)) v)` | source | Viscosity supersolution on $(0, T) \times \mathbb{R}^d$: for every `φ` with `ContDiff ℝ 1 φ`, `t₀ ∈ Ioo 0 T`, `x₀`, and `IsLocalMinOn (v - φ) (Ioo 0 T ×ˢ univ) (t₀, x₀)`, `0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) + H x₀ (toDual.symm ((fderiv ℝ φ (t₀, x₀)).comp inr))`. |
| `(hinit : ∀ x, u (0, x) ≤ v (0, x))` | source | Initial ordering $u(0, x) \le v(0, x)$. |
| `{C_L : ℝ}` | source | Spatial Lipschitz constant for $v$. |
| `(hCL : 0 ≤ C_L)` | source | Nonnegativity $C_L \ge 0$. |
| `(hv_lip : ∀ t ∈ Icc 0 T, ∀ x y, abs(v (t, x) - v (t, y)) ≤ C_L * ‖x - y‖)` | source | Uniform spatial $C_L$-Lipschitz bound on $v$ for all $t \in [0, T]$. |

## Proof sketch (project lemma, `plan.md` §7)

Define $\tilde{H}(x, p) = -H(x, -p)$, $\tilde{u} = -v$, and $\tilde{v} = -u$. Then $\tilde{H}$ is $C^2$ and $\mathbb{Z}^d$-periodic in $x$; $\tilde{u}, \tilde{v}$ are continuous on $[0, T] \times \mathbb{R}^d$ and $\mathbb{Z}^d$-periodic in $x$; $\tilde{u}(0, x) = -v(0, x) \le -u(0, x) = \tilde{v}(0, x)$; and $\tilde{u}$ is spatially $C_L$-Lipschitz on $[0, T]$. Moreover:

- If $\tilde{u} - \varphi$ has a local maximum at $(t_0, x_0) \in (0, T) \times \mathbb{R}^d$, then $v - (-\varphi)$ has a local minimum there, so `hv_sup` applied to $-\varphi$ gives $0 \le -\partial_t \varphi + H(x_0, -D_x \varphi)$, i.e., $\partial_t \varphi + \tilde{H}(x_0, D_x \varphi) \le 0$. Thus $\tilde{u}$ is a viscosity subsolution for $\tilde{H}$.
- Symmetrically, `hu_sub` implies $\tilde{v}$ is a viscosity supersolution for $\tilde{H}$.

Applying `periodic_viscosity_le_of_lip_left` to $(\tilde{H}, \tilde{u}, \tilde{v})$ yields $-v(t, x) \le -u(t, x)$, i.e., $u(t, x) \le v(t, x)$, for all $t \in [0, T]$ and $x \in \mathbb{R}^d$.

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean. Because `Ioo 0 T` is open, `IsLocalMaxOn` / `IsLocalMinOn` on `Ioo 0 T ×ˢ univ` are ambient local extrema and `fderiv ℝ φ` is always genuine.
2. **Edge cases and junk values:** Same as `periodic_viscosity_le_of_lip_left` (`d = 0`, `C_L = 0`, `hT : 0 < T`). No junk values occur.
3. **Constants and witnesses:** None in the conclusion.
4. **Vacuity and fidelity:** Non-vacuous (e.g., $u = v = 0$, $H = 0$, $C_L = 0$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.

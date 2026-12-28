Verdict: PASS

# Fidelity Audit: `Periodic-Viscosity-Comparison-Lipschitz-Subsolution`

- **Note:** `vault/PDEBase/HamiltonJacobi/Periodic-Viscosity-Comparison-Lipschitz-Subsolution.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_left`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/PeriodicComparisonLipschitz.lean`
- **Specs:** `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $d \in \mathbb{N}$, $T > 0$, and $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ be $C^2$ and $\mathbb{Z}^d$-periodic in $x$: $H(x + k, p) = H(x, p)$ for all $k \in \mathbb{Z}^d$ and $x, p \in \mathbb{R}^d$.
- Let $u, v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be continuous on $[0, T] \times \mathbb{R}^d$ and $\mathbb{Z}^d$-periodic in $x$ for each $t \in [0, T]$.
- Suppose $u$ is a viscosity subsolution and $v$ is a viscosity supersolution of $\partial_t w + H(x, D_x w) = 0$ on $(0, T) \times \mathbb{R}^d$ (with spatial gradient covector mapped to $\mathbb{R}^d$ via the Riesz isomorphism), with $u(0, x) \le v(0, x)$ for all $x \in \mathbb{R}^d$.
- Suppose $C_L \ge 0$ and $\lvert u(t, x) - u(t, y) \rvert \le C_L \|x - y\|$ for all $t \in [0, T]$ and $x, y \in \mathbb{R}^d$.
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
| `(hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (fun x ↦ u (t, x)))` | source | $\mathbb{Z}^d$-periodicity of $u(t, \cdot)$ for all $t \in [0, T]$ (expanded as `∀ k x, u (t, x + k) = u (t, x)`). |
| `(hv_per : ∀ t ∈ Icc 0 T, IsPeriodic (fun x ↦ v (t, x)))` | source | $\mathbb{Z}^d$-periodicity of $v(t, \cdot)$ for all $t \in [0, T]$. |
| `(hu_sub : IsViscositySubsolution (Ioo 0 T) (fun _ x p ↦ H x (toDual.symm p)) u)` | source | Viscosity subsolution on $(0, T) \times \mathbb{R}^d$: for every `φ` with `ContDiff ℝ 1 φ`, `t₀ ∈ Ioo 0 T`, `x₀`, and `IsLocalMaxOn (u - φ) (Ioo 0 T ×ˢ univ) (t₀, x₀)`, `fderiv ℝ φ (t₀, x₀) (1, 0) + H x₀ (toDual.symm ((fderiv ℝ φ (t₀, x₀)).comp inr)) ≤ 0`. |
| `(hv_sup : IsViscositySupersolution (Ioo 0 T) (fun _ x p ↦ H x (toDual.symm p)) v)` | source | Viscosity supersolution on $(0, T) \times \mathbb{R}^d$: for every `φ` with `ContDiff ℝ 1 φ`, `t₀ ∈ Ioo 0 T`, `x₀`, and `IsLocalMinOn (v - φ) (Ioo 0 T ×ˢ univ) (t₀, x₀)`, `0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) + H x₀ (toDual.symm ((fderiv ℝ φ (t₀, x₀)).comp inr))`. |
| `(hinit : ∀ x, u (0, x) ≤ v (0, x))` | source | Initial ordering $u(0, x) \le v(0, x)$. |
| `{C_L : ℝ}` | source | Spatial Lipschitz constant for $u$. |
| `(hCL : 0 ≤ C_L)` | source | Nonnegativity $C_L \ge 0$. |
| `(hu_lip : ∀ t ∈ Icc 0 T, ∀ x y, abs(u (t, x) - u (t, y)) ≤ C_L * ‖x - y‖)` | source | Uniform spatial $C_L$-Lipschitz bound on $u$ for all $t \in [0, T]$. |

## Proof sketch (project lemma, `plan.md` §7)

Suppose for contradiction that $\sup_{[0, T] \times \mathbb{R}^d} (u - v) > 0$. By continuity and periodicity, the supremum is attained, and since $u(0, \cdot) \le v(0, \cdot)$ we may pick $(t_*, x_*) \in (0, T) \times \mathbb{R}^d$ with $\delta_0 = u(t_*, x_*) - v(t_*, x_*) > 0$. Fix $\gamma > 0$ small enough that $\gamma T < \delta_0 / 4$ and $\mu > 0$ small enough that $2\mu / (T - t_*) < \delta_0 / 4$, and pick $T_1 \in (t_*, T)$ so that $\mu / (T - T_1)$ exceeds $\sup (u - v) + 1$.

For $\alpha > 0$, maximize on $[0, T_1]^2 \times (\mathbb{R}^d)^2$ the doubled functional
$$\Phi_\alpha(t, x, s, y) = u(t, x) - v(s, y) - \frac{\|x - y\|^2 + (t - s)^2}{2\alpha} - \gamma t - \frac{\mu}{T - t} - \frac{\mu}{T - s}.$$
By $\mathbb{Z}^d$-periodicity, shifting $(x, y)$ by the same lattice vector $k \in \mathbb{Z}^d$ preserves $\Phi_\alpha$, so a maximizer $(t_\alpha, x_\alpha, s_\alpha, y_\alpha)$ exists on a compact set (fixing $x \in [0, 1]^d$ and bounding $\|x - y\|$). The choice of $T_1$ keeps $t_\alpha, s_\alpha < T_1 < T$. As $\alpha \to 0^+$, $\|x_\alpha - y_\alpha\| \to 0$ and $\lvert t_\alpha - s_\alpha \rvert \to 0$; uniform continuity of $u, v$ on $[0, T] \times [0, 1]^d$ together with $u(0, \cdot) \le v(0, \cdot)$ and $\Phi_\alpha(t_\alpha, x_\alpha, s_\alpha, y_\alpha) \ge \Phi_\alpha(t_*, x_*, t_*, x_*) > \delta_0 / 2$ ensures $t_\alpha, s_\alpha > 0$ for small $\alpha$.

Comparing $\Phi_\alpha(t_\alpha, x_\alpha, s_\alpha, y_\alpha) \ge \Phi_\alpha(t_\alpha, y_\alpha, s_\alpha, y_\alpha)$ and using the spatial $C_L$-Lipschitz bound on $u$ yields
$$\frac{\|x_\alpha - y_\alpha\|^2}{2\alpha} \le u(t_\alpha, x_\alpha) - u(t_\alpha, y_\alpha) \le C_L \|x_\alpha - y_\alpha\|,$$
hence the momentum $p_\alpha = (x_\alpha - y_\alpha) / \alpha$ satisfies $\|p_\alpha\| \le 2 C_L$. Testing `hu_sub` at $(t_\alpha, x_\alpha)$ with $(t, x) \mapsto v(s_\alpha, y_\alpha) + \frac{\|x - y_\alpha\|^2 + (t - s_\alpha)^2}{2\alpha} + \gamma t + \frac{\mu}{T - t} + \frac{\mu}{T - s_\alpha}$ and `hv_sup` at $(s_\alpha, y_\alpha)$ with the symmetric test function (both smooth on $(0, T) \times \mathbb{R}^d$, where `Ioo 0 T ×ˢ univ` is open so relative extrema are ambient extrema) and subtracting gives
$$\gamma + \frac{\mu}{(T - t_\alpha)^2} + \frac{\mu}{(T - s_\alpha)^2} \le H(y_\alpha, p_\alpha) - H(x_\alpha, p_\alpha).$$
Because $H$ is $C^2$ and $\mathbb{Z}^d$-periodic in $x$, $\nabla_x H$ is bounded by some constant $L_H$ on $\mathbb{R}^d \times \overline{B}(0, 2 C_L)$, so
$$\gamma \le L_H \|x_\alpha - y_\alpha\| \le 2 L_H C_L \alpha.$$
Letting $\alpha \to 0^+$ contradicts $\gamma > 0$.

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean. Because `Ioo 0 T` is open, `IsLocalMaxOn` / `IsLocalMinOn` on `Ioo 0 T ×ˢ univ` coincide with ambient local extrema, and `ContDiff ℝ 1 φ` ensures `fderiv ℝ φ` is always genuine.
2. **Edge cases and junk values:** At `d = 0`, `EuclideanSpace ℝ (Fin 0)` is a singleton so the PDE reduces to $u_t + H(0, 0) = 0$ and the proof still holds (`L_H = 0`, `p_α = 0`). At `C_L = 0`, `u(t, ·)` is spatially constant, `p_α = 0`, and the contradiction holds identically. `hT : 0 < T` keeps `(0, T)` nonempty. No junk values occur.
3. **Constants and witnesses:** None in the conclusion.
4. **Vacuity and fidelity:** Non-vacuous (e.g., $u = v = 0$, $H = 0$, $C_L = 0$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.

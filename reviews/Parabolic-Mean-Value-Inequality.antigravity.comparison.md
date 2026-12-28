Verdict: PASS

# Fidelity Audit: `Parabolic-Mean-Value-Inequality`

- **Note:** `vault/PDEBase/Parabolic/Parabolic-Mean-Value-Inequality.md`
- **Lean declaration:** `PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_mean_value_inequality`
- **Challenge:** `Challenges/PDEBase/Parabolic/LocalSubsolutionEstimates.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Fix dimension $n \ge 1$ and $d, r, \rho > 0$. There exists $C > 0$, depending only on $n, d, r, \rho$, such that:
- For any centre $x_0 \in \mathbb{R}^n$, top time $t_0 \in \mathbb{R}$, splitting time $t_s \in [t_0 - \rho, t_0]$, and functions $w_L, w_R, w_{tL}, w_{tR} : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$:
  - $w_L$ is jointly continuous and nonnegative on $B \times [t_0 - \rho, t_s]$ and $w_R$ is jointly continuous and nonnegative on $B \times [t_s, t_0]$ (where $B = \overline{B}_r(x_0)$);
  - for each fixed time in the closed interval, $w_L(\cdot, t)$ and $w_R(\cdot, t)$ are $C^2$ on the open ball $B^\circ = B_r(x_0)$;
  - $w_{tL}, w_{tR}$ are jointly continuous on the closed cylinders and serve as time derivatives of $w_L, w_R$ on $B \times (t_0 - \rho, t_s)$ and $B \times (t_s, t_0)$;
  - $\partial_t w_L - d\,\Delta w_L \le 0$ on $B^\circ \times (t_0 - \rho, t_s)$ and $\partial_t w_R - d\,\Delta w_R \le 0$ on $B^\circ \times (t_s, t_0)$;
  - $w_R(y, t_s) \le w_L(y, t_s)$ for all $y \in B$ (allowing a downward jump at $t_s$).
- **Claim:**
  $$w_R(x_0, t_0) \le C \left(\int_{t_0 - \rho}^{t_s} \int_B w_L(y, s)\,dy\,ds + \int_{t_s}^{t_0} \int_B w_R(y, s)\,dy\,ds\right).$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{n : ℕ}` | source | Spatial dimension $n$. |
| `(hn : 0 < n)` | source | Ensures $n \ge 1$ so the ball is nontrivial. |
| `{d r ρ : ℝ}` | source | Diffusivity, spatial radius, and time height of the cylinder. |
| `(hd : 0 < d)`, `(hr : 0 < r)`, `(hρ : 0 < ρ)` | source | Strict positivity of $d, r, \rho$. |
| `(x₀ : EuclideanSpace ℝ (Fin n))` | source | Cylinder centre $x_0$. |
| `(t₀ t_s : ℝ)` | source | Top time $t_0$ and splitting time $t_s$. |
| `(ht_s : t_s ∈ Icc (t₀ - ρ) t₀)` | source | Ensures $t_s \in [t_0 - \rho, t_0]$. |
| `(wL wR wtL wtR : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)` | source | Left and right subsolution pieces and their explicit time derivatives. |
| `ContinuousOn (Function.uncurry wL) (closedBall x₀ r ×ˢ Icc (t₀ - ρ) t_s)` | source | Joint continuity of $w_L$ on the left closed cylinder. |
| `ContinuousOn (Function.uncurry wR) (closedBall x₀ r ×ˢ Icc t_s t₀)` | source | Joint continuity of $w_R$ on the right closed cylinder. |
| `∀ y ∈ closedBall x₀ r, ∀ t ∈ Icc (t₀ - ρ) t_s, 0 ≤ wL y t` | source | Nonnegativity of $w_L$. |
| `∀ y ∈ closedBall x₀ r, ∀ t ∈ Icc t_s t₀, 0 ≤ wR y t` | source | Nonnegativity of $w_R$. |
| `∀ t ∈ Icc (t₀ - ρ) t_s, ContDiffOn ℝ 2 (fun y ↦ wL y t) (ball x₀ r)` | source | Spatial $C^2$ regularity of $w_L(\cdot, t)$ on the open ball $B^\circ$. |
| `∀ t ∈ Icc t_s t₀, ContDiffOn ℝ 2 (fun y ↦ wR y t) (ball x₀ r)` | source | Spatial $C^2$ regularity of $w_R(\cdot, t)$ on the open ball $B^\circ$. |
| `ContinuousOn (Function.uncurry wtL) (closedBall x₀ r ×ˢ Icc (t₀ - ρ) t_s)` | source | Joint continuity of $w_{tL}$ on the left closed cylinder. |
| `ContinuousOn (Function.uncurry wtR) (closedBall x₀ r ×ˢ Icc t_s t₀)` | source | Joint continuity of $w_{tR}$ on the right closed cylinder. |
| `∀ y ∈ closedBall x₀ r, ∀ t ∈ Ioo (t₀ - ρ) t_s, HasDerivAt (wL y) (wtL y t) t` | source | Time derivative of $w_L$ on the left open time interval. |
| `∀ y ∈ closedBall x₀ r, ∀ t ∈ Ioo t_s t₀, HasDerivAt (wR y) (wtR y t) t` | source | Time derivative of $w_R$ on the right open time interval. |
| `∀ y ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - ρ) t_s, wtL y t - d * Laplacian.laplacian (fun z ↦ wL z t) y ≤ 0` | source | Subsolution inequality for $w_L$ on $B^\circ \times (t_0 - \rho, t_s)$. |
| `∀ y ∈ ball x₀ r, ∀ t ∈ Ioo t_s t₀, wtR y t - d * Laplacian.laplacian (fun z ↦ wR z t) y ≤ 0` | source | Subsolution inequality for $w_R$ on $B^\circ \times (t_s, t_0)$. |
| `∀ y ∈ closedBall x₀ r, wR y t_s ≤ wL y t_s` | source | Downward-jump condition at the splitting time $t_s$. |

## Proof sketch (project lemma, `plan.md` §7)

Fix a closed cube $Q \subset B_r(x_0)$ centered at $x_0$ of half-side $L = r / (2\sqrt{n})$, a smooth spatial cutoff $\chi \in C_c^\infty(Q)$ with $0 \le \chi \le 1$ and $\chi \equiv 1$ near $x_0$, and a smooth causal time cutoff $\eta(t)$ with $0 \le \eta \le 1$, $\eta(t_0 - \rho) = 0$, and $\eta(t) = 1$ near $t_0$. For small $\varepsilon > 0$, define the backward heat-kernel test function $\Phi_\varepsilon(y, t) = \chi(y) \eta(t) G_d(y - x_0, t_0 + \varepsilon - t) \ge 0$, where $G_d$ is the fundamental solution of $\partial_t G - d\,\Delta G = 0$ (so $\partial_t G_d(y - x_0, t_0 + \varepsilon - t) + d\,\Delta G_d(y - x_0, t_0 + \varepsilon - t) = 0$).

Multiply the subsolution inequalities by $\Phi_\varepsilon \ge 0$ and integrate by parts in space (Green's identity on $Q$, with zero boundary terms since $\chi$ is compactly supported in the interior of $Q$) and in time on $[t_0 - \rho, t_s]$ and $[t_s, t_0]$:
$$\int_Q w_R(y, t_0) \Phi_\varepsilon(y, t_0)\,dy + \int_Q \bigl(w_L(y, t_s) - w_R(y, t_s)\bigr) \Phi_\varepsilon(y, t_s)\,dy \le \int_{t_0 - \rho}^{t_s}\!\!\int_Q w_L \bigl(-(\partial_t + d\Delta)\Phi_\varepsilon\bigr) + \int_{t_s}^{t_0}\!\!\int_Q w_R \bigl(-(\partial_t + d\Delta)\Phi_\varepsilon\bigr).$$
Because $w_R(\cdot, t_s) \le w_L(\cdot, t_s)$ and $\Phi_\varepsilon \ge 0$, the jump term at $t_s$ is nonnegative and may be dropped. Since $(\partial_t + d\Delta) G_d(y - x_0, t_0 + \varepsilon - t) = 0$, the operator $-(\partial_t + d\Delta)\Phi_\varepsilon$ vanishes on the neighborhood of $(x_0, t_0)$ where $\chi \equiv 1$ and $\eta \equiv 1$; away from $(x_0, t_0)$ it is uniformly bounded (independent of $\varepsilon > 0$, $x_0$, $t_0$, $t_s$) by a constant $C > 0$ depending only on $n, d, r, \rho$. Using $w_L, w_R \ge 0$ and $Q \subseteq B$, we obtain
$$\int_Q w_R(y, t_0) \chi(y) G_d(y - x_0, \varepsilon)\,dy \le C \left(\int_{t_0 - \rho}^{t_s}\!\!\int_B w_L + \int_{t_s}^{t_0}\!\!\int_B w_R\right).$$
Letting $\varepsilon \to 0^+$, the approximate identity property of $G_d(\cdot, \varepsilon)$ and continuity of $w_R(\cdot, t_0)$ at $x_0$ yield $w_R(x_0, t_0)$ on the left.

## Detailed comparison

1. **Quantifiers and constant dependencies:** `C > 0` is existentially quantified immediately after `{n} (hn) {d r ρ} (hd) (hr) (hρ)`, so `C` depends strictly and exclusively on `n, d, r, ρ` (not on `x₀, t₀, t_s, wL, wR, wtL, wtR`).
2. **Edge cases and junk values:** Because `ball x₀ r` is open, `ContDiffOn ℝ 2 ... (ball x₀ r)` implies local `C^2` regularity at every point of `ball x₀ r`, so `Laplacian.laplacian` is genuine wherever invoked. Explicit `wtL`, `wtR` avoid `deriv` junk values. Compactness and continuity on `closedBall x₀ r ×ˢ Icc ...` guarantee all Bochner integrals are genuine. At `t_s = t₀` (empty right time interval) and `t_s = t₀ - ρ` (empty left time interval), the respective interval integral is genuinely `0` and the inequality holds (at `t_s = t₀`, `wR(x₀, t₀) ≤ wL(x₀, t₀)` is controlled by the left integral).
3. **Vacuity and fidelity:** Non-vacuous (`wL = wR = c ≥ 0`, `wtL = wtR = 0`). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.

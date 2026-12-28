Verdict: PASS

# Fidelity Audit: `Parabolic-Density-Drop`

- **Note:** `vault/PDEBase/Parabolic/Parabolic-Density-Drop.md`
- **Lean declaration:** `PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_density_drop`
- **Challenge:** `Challenges/PDEBase/Parabolic/LocalSubsolutionEstimates.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Fix dimension $n \ge 1$. There exists $\theta \in (0, 1]$, depending only on $n$, such that:
- For all $d, R > 0$, $C, M \ge 0$, $A = (15/16)^2 / (n d)$, $\tau_0 - \tau_{\mathrm{lo}} = A R^2$, centre $x_0 \in \mathbb{R}^n$, and $f, f_{tL}, f_{tR} : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$:
  - $f$ is jointly continuous on $\overline{B}_R(x_0) \times [\tau_{\mathrm{lo}}, \tau_0]$;
  - each time slice $f(\cdot, \tau)$ ($\tau \in [\tau_{\mathrm{lo}}, \tau_0]$) is $C^2$ on all of $\mathbb{R}^n$ (documented restricted case), with first and second spatial Fréchet derivatives jointly continuous on $\overline{B}_R(x_0) \times [\tau_{\mathrm{lo}}, \tau_0]$;
  - $f_{tL}, f_{tR}$ are jointly continuous on $\overline{B}_R(x_0) \times [\tau_{\mathrm{lo}}, \min(0, \tau_0)]$ and $\overline{B}_R(x_0) \times [\max(0, \tau_{\mathrm{lo}}), \tau_0]$, respectively, and serve as time derivatives of $f(x, \cdot)$ on the corresponding open time intervals;
  - $\partial_\tau f - d\,\Delta f \le C$ on $\overline{B}_R(x_0)$ in each open time interval wherever $f(x, \tau) > 0$;
  - $f \le M$ on $\overline{B}_R(x_0) \times [\tau_{\mathrm{lo}}, \tau_0]$.
- For any measurable $E \subseteq B_{R/32}(x_0)$ with $\lvert B_{R/32}(x_0) \rvert \le 2 \lvert E \rvert$ and $f(\cdot, \tau_{\mathrm{lo}}) \le 0$ on $E$,
  $$f(x, \tau) \le (1 - \theta) M + C A R^2 \qquad \text{for all } x \in \overline{B}_{R/4}(x_0),\ \tau \in [\tau_0 - A R^2 / 8, \tau_0].$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{n : ℕ}` | source | Spatial dimension $n$. |
| `(hn : 0 < n)` | source | Ensures $n \ge 1$ (so $A$ has nonzero denominator and balls are nontrivial). |
| `{d R C M τ_lo τ₀ A : ℝ}` | source | Diffusivity, radius, source bound, upper bound, time endpoints, and parabolic scaling factor. |
| `(hd : 0 < d)` | source | Positive diffusivity $d > 0$. |
| `(hR : 0 < R)` | source | Positive radius $R > 0$. |
| `(hC : 0 ≤ C)` | source | Nonnegative source bound $C \ge 0$. |
| `(hM : 0 ≤ M)` | source | Nonnegative upper bound $M \ge 0$. |
| `(hA : A = (15 / 16) ^ 2 / (n * d))` | source | Fixes parabolic time-scaling constant $A > 0$. |
| `(hτ : τ₀ - τ_lo = A * R ^ 2)` | source | Cylinder height $\tau_0 - \tau_{\mathrm{lo}} = A R^2$. |
| `(x₀ : EuclideanSpace ℝ (Fin n))` | source | Cylinder centre $x_0$. |
| `(f ftL ftR : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)` | source | Function $f$ and its explicit one-sided time derivatives $f_{tL}, f_{tR}$ (avoids `deriv` junk values). |
| `ContinuousOn (Function.uncurry f) (closedBall x₀ R ×ˢ Icc τ_lo τ₀)` | source | Joint continuity of $f$ on the closed cylinder. |
| `∀ τ ∈ Icc τ_lo τ₀, ContDiff ℝ 2 (fun x ↦ f x τ)` | ruled (plan.md, section 7) | Restricted case: global $C^2$ regularity of each time slice on all of $\mathbb{R}^n$ rather than only near $\overline{B}_R(x_0)$, explicitly disclosed in the note's Statement and Fidelity sections (with the $-abs(x - 2)$ vs. $x - 2$ example). |
| `ContinuousOn (fun p ↦ fderiv ℝ (fun y ↦ f y p.2) p.1) (closedBall x₀ R ×ˢ Icc τ_lo τ₀)` | source | Joint continuity of the spatial gradient on the closed cylinder. |
| `ContinuousOn (fun p ↦ fderiv ℝ (fderiv ℝ (fun y ↦ f y p.2)) p.1) (closedBall x₀ R ×ˢ Icc τ_lo τ₀)` | source | Joint continuity of the spatial Hessian on the closed cylinder. |
| `ContinuousOn (Function.uncurry ftL) (closedBall x₀ R ×ˢ Icc τ_lo (min 0 τ₀))` | source | Joint continuity of left time derivative up to the closed interval. |
| `ContinuousOn (Function.uncurry ftR) (closedBall x₀ R ×ˢ Icc (max 0 τ_lo) τ₀)` | source | Joint continuity of right time derivative up to the closed interval. |
| `∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo τ_lo (min 0 τ₀), HasDerivAt (f x) (ftL x τ) τ` | source | Time differentiability on $(\tau_{\mathrm{lo}}, \min(0, \tau_0))$. |
| `∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo (max 0 τ_lo) τ₀, HasDerivAt (f x) (ftR x τ) τ` | source | Time differentiability on $(\max(0, \tau_{\mathrm{lo}}), \tau_0)$. |
| `∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo τ_lo (min 0 τ₀), 0 < f x τ → ftL x τ - d * Laplacian.laplacian (fun y ↦ f y τ) x ≤ C` | source | Subsolution inequality on the positivity set in the left open time interval. |
| `∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo (max 0 τ_lo) τ₀, 0 < f x τ → ftR x τ - d * Laplacian.laplacian (fun y ↦ f y τ) x ≤ C` | source | Subsolution inequality on the positivity set in the right open time interval. |
| `∀ y ∈ closedBall x₀ R, ∀ τ ∈ Icc τ_lo τ₀, f y τ ≤ M` | source | Upper bound $f \le M$ on the closed cylinder. |
| `(E : Set (EuclideanSpace ℝ (Fin n)))` | source | Nonpositivity set $E$ at the bottom time $\tau_{\mathrm{lo}}$. |
| `(hEm : MeasurableSet E)` | source | Measurability of $E$. |
| `(hEsub : E ⊆ ball x₀ (R / 32))` | source | $E \subseteq B_{R/32}(x_0)$. |
| `(hEvol : volume (ball x₀ (R / 32)) ≤ 2 * volume E)` | source | Density hypothesis $\lvert B_{R/32}(x_0) \rvert \le 2 \lvert E \rvert$. |
| `(hEf : ∀ y ∈ E, f y τ_lo ≤ 0)` | source | Initial nonpositivity $f(\cdot, \tau_{\mathrm{lo}}) \le 0$ on $E$. |

## Proof sketch (project lemma, `plan.md` §7)

Rescale space by $R$ and time by $A R^2$ (translating $(x_0, \tau_{\mathrm{lo}}) \mapsto (0, 0)$) so that the cylinder becomes $\overline{B}_1(0) \times [0, 1]$, the diffusivity becomes $\tilde{d} = d A = (15/16)^2 / n$, and the source term becomes $\tilde{C} = C A R^2$. Subtract $\tilde{C} \tau$ to remove the source term: $g(x, \tau) = \tilde{f}(x, \tau) - \tilde{C} \tau \le M$ satisfies $\partial_\tau g - \tilde{d}\Delta g \le 0$ wherever $g > -\tilde{C}\tau$ (in particular wherever $g > 0$), and $g(\cdot, 0) \le 0$ on the rescaled set $\tilde{E} \subseteq B_{1/32}(0)$ of measure at least $\tfrac{1}{2} \lvert B_{1/32}(0) \rvert$.

Approximate $g^+$ from above by smooth convex nondecreasing functions $\psi_\varepsilon(g)$ (with $\psi_\varepsilon(s) = 0$ for $s \le 0$ and $\psi_\varepsilon(s) \to s^+$ uniformly), and mollify in time across the single possible corner; by convexity ($\psi_\varepsilon'' \ge 0$) and the subsolution bound on $\{g > 0\}$, the smoothed function is a smooth subsolution of $\partial_\tau - \tilde{d}\Delta \le 0$ bounded by $M$ and vanishing on $\tilde{E}$ at $\tau = 0$. Setting $u = M - \psi_\varepsilon(g)$ gives a nonnegative supersolution of the heat equation $\partial_\tau u - \tilde{d}\Delta u \ge 0$ with $u(\cdot, 0) \ge M$ on $\tilde{E}$.

Applying the parabolic maximum principle against the heat-equation solution with initial data $M \cdot \mathbf{1}_{\tilde{E}}$ (using a Gaussian lower bound on the heat kernel over $B_{1/32}(0)$ and subtracting a small boundary barrier on $\partial B_1(0)$ that vanishes at $\tau = 0$, matching the scaling $\tilde{d} = (15/16)^2 / n$ so that the barrier stays below the kernel contribution on $\overline{B}_{1/4}(0) \times [7/8, 1]$) yields a dimension-only constant $\theta \in (0, 1]$ such that $u \ge \theta M$ on $\overline{B}_{1/4}(0) \times [7/8, 1]$. Passing $\varepsilon \to 0^+$ gives $g \le (1 - \theta) M$, hence $\tilde{f} \le (1 - \theta) M + \tilde{C} \tau \le (1 - \theta) M + C A R^2$ on $\overline{B}_{1/4}(0) \times [7/8, 1]$, and undoing the rescaling yields the conclusion.

## Detailed comparison

1. **Quantifiers and constant dependencies:** `θ ∈ (0, 1]` is existentially quantified immediately after `{n : ℕ} (hn : 0 < n)`, so `θ` depends strictly and exclusively on the dimension `n` (not on `d, R, C, M, τ_lo, τ₀, x₀, f, E`).
2. **Edge cases and junk values:** Explicit `ftL`, `ftR` bound by `HasDerivAt` avoid `deriv` junk values. Global `ContDiff ℝ 2` on each time slice ensures `fderiv`, second `fderiv`, and `Laplacian.laplacian` are genuine everywhere. `hn : 0 < n` and `hd : 0 < d` ensure `A = (15 / 16)^2 / (n * d) > 0`.
3. **Restricted case:** The global `ContDiff ℝ 2` spatial regularity is explicitly disclosed in the note's Statement and Fidelity sections and properly classified as `ruled (plan.md, section 7)`.
4. **Vacuity and fidelity:** Non-vacuous (`f = ftL = ftR = 0`, `C = M = 0`, `E = ball x₀ (R / 32)`). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.

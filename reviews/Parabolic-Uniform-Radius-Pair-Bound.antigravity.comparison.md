Verdict: PASS

# Fidelity Audit: `Parabolic-Uniform-Radius-Pair-Bound`

- **Note:** `vault/PDEBase/Parabolic/Parabolic-Uniform-Radius-Pair-Bound.md`
- **Lean declaration:** `PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_uniform_radius_pair_bound`
- **Challenge:** `Challenges/PDEBase/Parabolic/LocalSubsolutionEstimates.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Fix dimension $n \ge 1$, $d, R_0, \eta > 0$, $C, M_0 \ge 0$, and $A = (15/16)^2 / (n d)$.
- There exists $r \in (0, R_0]$, depending only on $n, d, R_0, C, M_0, \eta$, such that for every centre $x_0 \in \mathbb{R}^n$, top time $\tau_0 \in \mathbb{R}$, and every pair of functions $f_1, f_2$ (with explicit left/right time derivatives $f_{t1L}, f_{t1R}, f_{t2L}, f_{t2R}$) on $\overline{B}_{R_0}(x_0) \times [\tau_0 - A R_0^2, \tau_0]$ satisfying:
  - the regularity and subsolution hypotheses of `Parabolic-Density-Drop` (including the documented restricted global $C^2$ spatial slice regularity on $\mathbb{R}^n$) with diffusivity $d$ and source bound $C$;
  - $f_1(y, \tau) \le M_0$, $f_2(y, \tau) \le M_0$, and $\min(f_1(y, \tau), f_2(y, \tau)) \le 0$ pointwise on $\overline{B}_{R_0}(x_0) \times [\tau_0 - A R_0^2, \tau_0]$;
- **Claim:** Either $f_1(x, \tau) \le \eta$ on $\overline{B}_r(x_0) \times [\tau_0 - A r^2, \tau_0]$, or $f_2(x, \tau) \le \eta$ on $\overline{B}_r(x_0) \times [\tau_0 - A r^2, \tau_0]$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{n : ℕ}` | source | Spatial dimension $n$. |
| `(hn : 0 < n)` | source | Ensures $n \ge 1$. |
| `{d R₀ C M₀ η A : ℝ}` | source | Diffusivity, outer radius, source bound, upper bound, target threshold, and scaling constant. |
| `(hd : 0 < d)`, `(hR₀ : 0 < R₀)`, `(hC : 0 ≤ C)`, `(hM₀ : 0 ≤ M₀)`, `(hη : 0 < η)` | source | Sign assumptions on parameters. |
| `(hA : A = (15 / 16) ^ 2 / (n * d))` | source | Parabolic scaling constant $A > 0$. |
| `(x₀ : EuclideanSpace ℝ (Fin n))` | source | Cylinder centre $x_0$ (quantified inside `∃ r`). |
| `(τ₀ : ℝ)` | source | Top time $\tau_0$ (quantified inside `∃ r`). |
| `(f₁ ft₁L ft₁R f₂ ft₂L ft₂R : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)` | source | Pair of functions and their explicit one-sided time derivatives (avoids `deriv` junk values). |
| `ContinuousOn (Function.uncurry f₁) ...`, `ContinuousOn (Function.uncurry f₂) ...` | source | Joint continuity of $f_1, f_2$ on the closed cylinder. |
| `∀ τ ∈ Icc (τ₀ - A * R₀ ^ 2) τ₀, ContDiff ℝ 2 (fun x ↦ f₁ x τ)` (and same for `f₂`) | ruled (plan.md, section 7) | Restricted case: global $C^2$ regularity of each time slice of $f_1$ and $f_2$ on all of $\mathbb{R}^n$ rather than only near $\overline{B}_{R_0}(x_0)$, explicitly disclosed in the note's Statement and Fidelity sections. |
| `ContinuousOn` of first and second spatial `fderiv` of `f₁` and `f₂` | source | Joint continuity of spatial gradients and Hessians on the closed cylinder. |
| `ContinuousOn` of `ft₁L`, `ft₁R`, `ft₂L`, `ft₂R` on the respective closed sub-cylinders | source | Joint continuity of one-sided time derivatives up to endpoints. |
| `HasDerivAt` for `f₁` with `ft₁L`/`ft₁R` and for `f₂` with `ft₂L`/`ft₂R` on the open time intervals | source | Time differentiability away from the possible corner at $\tau = 0$. |
| Subsolution inequalities `ft - d * Laplacian.laplacian ... ≤ C` where `0 < f₁` (or `0 < f₂`) on both open time intervals | source | Parabolic subsolution bounds on the positivity sets of $f_1, f_2$. |
| `∀ y ∈ closedBall x₀ R₀, ∀ τ ∈ Icc (τ₀ - A * R₀ ^ 2) τ₀, f₁ y τ ≤ M₀ ∧ f₂ y τ ≤ M₀ ∧ min (f₁ y τ) (f₂ y τ) ≤ 0` | source | Uniform upper bound $M_0$ and pointwise vanishing-minimum condition $\min(f_1, f_2) \le 0$. |

## Proof sketch (project lemma, `plan.md` §7)

Let $\theta \in (0, 1]$ be the dimension-only constant from `parabolic_density_drop`. Choose $R_1 \in (0, R_0]$ small enough that $C A R_1^2 \le \theta \eta / 4$, and choose $N \in \mathbb{N}$ large enough that $(1 - \theta)^N M_0 \le \eta / 4$ (possible since $1 - \theta \in [0, 1)$). Set $r = R_1 / 4^{2N} \in (0, R_0]$, which depends only on $n, d, R_0, C, M_0, \eta$.

Define shrinking cylinders $Q_k = \overline{B}_{R_1 / 4^k}(x_0) \times [\tau_0 - A (R_1 / 4^k)^2, \tau_0]$ for $k = 0, \dots, 2N$, and track upper bounds $M_1^{(k)}, M_2^{(k)}$ starting at $M_1^{(0)} = M_2^{(0)} = M_0$. At step $k$, at the bottom time $\tau_k = \tau_0 - A (R_1 / 4^k)^2$, the condition $\min(f_1, f_2) \le 0$ splits the small ball $B_{R_1 / (32 \cdot 4^k)}(x_0)$ into two measurable subsets $E_1 = \{f_1(\cdot, \tau_k) \le 0\}$ and $E_2 = \{f_2(\cdot, \tau_k) \le 0\}$ whose union is the whole ball. By subadditivity, at least one $E_j$ satisfies $\lvert B \rvert \le 2 \lvert E_j \rvert$. Applying `parabolic_density_drop` to $f_j$ on $Q_k$ (noting $\tau_0 - A (R_1 / 4^k)^2 / 8 \le \tau_0 - A (R_1 / 4^{k+1})^2$, so $Q_{k+1}$ lies inside the shrunk cylinder) gives
$$f_j \le (1 - \theta) M_j^{(k)} + C A (R_1 / 4^k)^2 \le (1 - \theta) M_j^{(k)} + \frac{\theta \eta}{4}$$
on $Q_{k+1}$, while the other bound does not increase (since $Q_{k+1} \subseteq Q_k$). Writing $m_j$ for the number of times $j$ was lowered among the $2N$ steps, induction yields
$$M_j^{(2N)} \le (1 - \theta)^{m_j} M_0 + \sum_{s = 0}^{m_j - 1} (1 - \theta)^s \frac{\theta \eta}{4} \le (1 - \theta)^{m_j} M_0 + \frac{\eta}{4}.$$
By pigeonhole ($m_1 + m_2 = 2N$), some $j \in \{1, 2\}$ has $m_j \ge N$, so $M_j^{(2N)} \le (1 - \theta)^N M_0 + \eta / 4 \le \eta / 2 < \eta$ on $Q_{2N} = \overline{B}_r(x_0) \times [\tau_0 - A r^2, \tau_0]$.

## Detailed comparison

1. **Quantifiers and constant dependencies:** `r ∈ (0, R₀]` is existentially quantified before `x₀, τ₀, f₁, f₂`, so `r` depends strictly on `n, d, R₀, C, M₀, η` (and `A` fixed by `hA`).
2. **Edge cases and junk values:** Explicit `ft₁L, ft₁R, ft₂L, ft₂R` tied by `HasDerivAt` avoid `deriv` junk values. Global `ContDiff ℝ 2` ensures `fderiv`, second `fderiv`, and `Laplacian.laplacian` are genuine everywhere. `hn : 0 < n` and `hd : 0 < d` ensure `A > 0`.
3. **Restricted case:** Global `ContDiff ℝ 2` spatial slice regularity for both `f₁` and `f₂` is explicitly disclosed in the note's Statement and Fidelity sections and properly classified as `ruled (plan.md, section 7)`.
4. **Vacuity and fidelity:** Non-vacuous (`f₁ = f₂ = 0`). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.

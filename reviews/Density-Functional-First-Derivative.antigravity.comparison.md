Verdict: PASS

## Source & Premises Reconstruction

The note `vault/PDEBase/FokkerPlanck/Density-Functional-First-Derivative.md` is tagged `project-lemma` with `sources: []` (per `plan.md`, section 7). Its statement defines the scope:
- Let $I \subseteq \mathbb{R}$ be open, let $m : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ and $v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$ be $C^\infty$ on $I \times \mathbb{R}^d$, with $m(t, \cdot)$ and $v(t, \cdot)$ $\mathbb{Z}^d$-periodic for every $t \in I$ (`[[Smooth-Periodic-Function]]`), and $m(t, x) > 0$ for all $(t, x) \in I \times \mathbb{R}^d$.
- Assume the continuity equation $\partial_t m + \operatorname{div}(m v) = 0$ holds pointwise on $I \times \mathbb{R}^d$ (`[[Torus-Eulerian-Calculus]]`).
- Let $U : \mathbb{R} \to \mathbb{R}$ be $C^2$ on $(0, \infty)$ and set $P(r) = r U'(r) - U(r)$.
- Then for every $t \in I$,
  $$\frac{d}{dt} \int_{(0, 1]^d} U(m(t, x))\,dx = -\int_{(0, 1]^d} P(m(t, x))\,\operatorname{div} v(t, x)\,dx.$$

## Comparison: Vault Note vs. Lean Declaration

In `Challenges/PDEBase/FokkerPlanck/SmoothDisplacementConvexity.lean`:
- `deriv_integral_comp_density {d : ℕ} {I : Set ℝ} {m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioi 0)) (hI : IsOpen I) (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ)) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ)) (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t)) (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x) (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0) {t : ℝ} (ht : t ∈ I) : let P := fun r => r * deriv U r - U r; deriv (fun τ => ∫ x in euclideanCell d, U (m τ x)) t = - ∫ x in euclideanCell d, P (m t x) * divVec (v t) x`

Every binder, hypothesis, and conclusion matches the vault note literally.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md, section 7, project lemma) | Spatial dimension $d$ matching the note ($\mathbb{R}^d$). |
| `{I : Set ℝ}`, `(hI : IsOpen I)` | ruled (plan.md, section 7, project lemma) | Open time domain $I \subseteq \mathbb{R}$ stated in the note; makes `I ×ˢ univ` open and `deriv` genuine at $t \in I$. |
| `{m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}` | ruled (plan.md, section 7, project lemma) | Density function $m$ stated in the note. |
| `{v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}` | ruled (plan.md, section 7, project lemma) | Velocity field $v$ stated in the note. |
| `{U : ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Internal energy density $U$ stated in the note. |
| `(hU : ContDiffOn ℝ 2 U (Ioi 0))` | ruled (plan.md, section 7, project lemma) | $C^2$ regularity of $U$ on $(0, \infty)$ stated in the note. |
| `(hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | $C^\infty$ regularity of $m$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | $C^\infty$ regularity of $v$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(hm_per : ∀ t ∈ I, IsPeriodic (m t))`, `(hv_per : ∀ t ∈ I, IsPeriodic (v t))` | ruled (plan.md, section 7, project lemma) | Spatial $\mathbb{Z}^d$-periodicity of $m(t, \cdot)$ and $v(t, \cdot)$ for $t \in I$ stated in the note. |
| `(hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)` | ruled (plan.md, section 7, project lemma) | Strict positivity $m(t, x) > 0$ stated in the note; keeps $m(t, x) \in (0, \infty)$ where $U$ is $C^2$. |
| `(hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)` | ruled (plan.md, section 7, project lemma) | Continuity equation $\partial_t m + \operatorname{div}(mv) = 0$ on $I \times \mathbb{R}^d$ stated in the note. |
| `{t : ℝ}`, `(ht : t ∈ I)` | ruled (plan.md, section 7, project lemma) | Evaluation time $t \in I$ stated in the note. |

## Vacuity, Junk Values, and Proof Sketch

- **Junk values:** `hI : IsOpen I` and `ht : t ∈ I` make `deriv` at `t`, `dtVec`, and `divVec` genuine derivatives; `Ioi 0` is open and `hm_pos` ensures `m t x ∈ Ioi 0`, so `deriv U (m t x)` is a genuine derivative with no non-differentiability junk `0`. Continuity on the finite-measure cell `(0, 1]^d` guarantees genuine Bochner integrals on both sides.
- **Non-vacuity:** Non-vacuous; e.g., $d \ge 1$, $I = \mathbb{R}$, $U(r) = r \log r$ ($P(r) = r$), constant velocity $v = c$, and positive periodic density $m(t, x) = 2 + \sin(2\pi (x_0 - c_0 t))$ satisfy all hypotheses (and with non-constant divergence $v$, e.g. via $m(t, x) = e^{\sin(2\pi x_0)}$ and $v_0(t, x) = \frac{1}{m(t, x)}$ giving $\partial_t m + \operatorname{div}(mv) = 0$, the right-hand side is genuinely nonzero).
- **Proof sketch:** Define $f(t, x) = U(m(t, x))$. Since `m` is smooth, periodic, and positive into open `(0, ∞)` where `U` is $C^2$, the composition $f$ is $C^1$ on `I ×ˢ univ` and $\mathbb{Z}^d$-periodic in $x$. Apply `deriv_integral_cell_eq_matDeriv_add_div` (`[[Torus-Cell-Transport-Rule]]`) to $f$ and $v$:
  $$\frac{d}{dt} \int_{(0,1]^d} U(m) = \int_{(0,1]^d} \big(D_t(U(m)) + U(m) \operatorname{div} v\big).$$
  By the chain rule for $\partial_t$ and $\partial_i$, $D_t(U(m)) = U'(m) D_t m$. Expanding `hCE` gives $D_t m = \partial_t m + v \cdot \nabla m = -m \operatorname{div} v$. Hence $D_t(U(m)) + U(m) \operatorname{div} v = -(m U'(m) - U(m)) \operatorname{div} v = -P(m) \operatorname{div} v$.
- **Mechanical warnings:** `mfg.py coherence` reports no warnings for `Density-Functional-First-Derivative`.

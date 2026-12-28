Verdict: PASS

## Source & Premises Reconstruction

The note `vault/PDEBase/FokkerPlanck/Density-Functional-Second-Derivative.md` is tagged `project-lemma` with `sources: []` (per `plan.md`, section 7). Its statement defines the scope:
- Let $I \subseteq \mathbb{R}$ be open, let $m : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ and $v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$ be $C^\infty$ on $I \times \mathbb{R}^d$, with $m(t, \cdot)$ and $v(t, \cdot)$ $\mathbb{Z}^d$-periodic for every $t \in I$ (`[[Smooth-Periodic-Function]]`), and $m(t, x) > 0$ for all $(t, x) \in I \times \mathbb{R}^d$.
- Assume $\partial_t m + \operatorname{div}(m v) = 0$ holds pointwise on $I \times \mathbb{R}^d$ (`[[Torus-Eulerian-Calculus]]`).
- Let $U : \mathbb{R} \to \mathbb{R}$ be $C^3$ on $(0, \infty)$, and put $P(r) = r U'(r) - U(r)$, $S = Dv$, $\theta = \operatorname{div} v$, and $a = D_t v = \partial_t v + (v \cdot D) v$.
- Then for every $t \in I$,
  $$\frac{d^2}{dt^2} \int_{(0,1]^d} U(m)\,dx = \int_{(0,1]^d} \Bigl(P(m) \operatorname{tr}(S^2) + \bigl(m P'(m) - P(m)\bigr)\theta^2 + P'(m)\, Dm \cdot a\Bigr)\,dx.$$

## Comparison: Vault Note vs. Lean Declaration

In `Challenges/PDEBase/FokkerPlanck/SmoothDisplacementConvexity.lean`:
- `deriv2_integral_comp_density {d : ℕ} {I : Set ℝ} {m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {U : ℝ → ℝ} (hU : ContDiffOn ℝ 3 U (Ioi 0)) (hI : IsOpen I) (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ)) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ)) (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t)) (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x) (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0) {t : ℝ} (ht : t ∈ I) : let P := fun r => r * deriv U r - U r; let theta := fun τ y => divVec (v τ) y; deriv (deriv (fun τ => ∫ x in euclideanCell d, U (m τ x))) t = ∫ x in euclideanCell d, (P (m t x) * (jac v t x * jac v t x).trace + (m t x * deriv P (m t x) - P (m t x)) * (theta t x) ^ 2 + deriv P (m t x) * ∑ i : Fin d, partialDeriv i (m t) x * matDerivVec v v t x i)`

Every binder, hypothesis, and formula matches the vault note directly.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md, section 7, project lemma) | Spatial dimension $d$ matching the note ($\mathbb{R}^d$). |
| `{I : Set ℝ}`, `(hI : IsOpen I)` | ruled (plan.md, section 7, project lemma) | Open time domain $I \subseteq \mathbb{R}$ stated in the note; makes `I ×ˢ univ` open and iterated `deriv` genuine at $t \in I$. |
| `{m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}` | ruled (plan.md, section 7, project lemma) | Density function $m$ stated in the note. |
| `{v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}` | ruled (plan.md, section 7, project lemma) | Velocity field $v$ stated in the note. |
| `{U : ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Internal energy density $U$ stated in the note. |
| `(hU : ContDiffOn ℝ 3 U (Ioi 0))` | ruled (plan.md, section 7, project lemma) | $C^3$ regularity of $U$ on $(0, \infty)$ stated in the note; ensures $P$ is $C^2$ (hence `deriv P` is $C^1$ on `(0, ∞)`). |
| `(hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | $C^\infty$ regularity of $m$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | $C^\infty$ regularity of $v$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(hm_per : ∀ t ∈ I, IsPeriodic (m t))`, `(hv_per : ∀ t ∈ I, IsPeriodic (v t))` | ruled (plan.md, section 7, project lemma) | Spatial $\mathbb{Z}^d$-periodicity of $m(t, \cdot)$ and $v(t, \cdot)$ for $t \in I$ stated in the note. |
| `(hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)` | ruled (plan.md, section 7, project lemma) | Strict positivity $m(t, x) > 0$ stated in the note; keeps $m(t, x) \in (0, \infty)$ where $U$ is $C^3$ and $P$ is $C^2$. |
| `(hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)` | ruled (plan.md, section 7, project lemma) | Continuity equation $\partial_t m + \operatorname{div}(mv) = 0$ on $I \times \mathbb{R}^d$ stated in the note. |
| `{t : ℝ}`, `(ht : t ∈ I)` | ruled (plan.md, section 7, project lemma) | Evaluation time $t \in I$ stated in the note. |

## Vacuity, Junk Values, and Proof Sketch

- **Junk values:** `hI : IsOpen I`, `ht : t ∈ I`, `hm_pos`, and `hU : ContDiffOn ℝ 3 U (Ioi 0)` make `deriv U` and `deriv P` genuine derivatives on open `Ioi 0`, and make `τ ↦ ∫ U (m τ x)` at least $C^2$ on open `I` (its first derivative equals `- ∫ P(m) div v` on all of `I`, which is $C^1$ on `I`), so `deriv (deriv ...)` at `t` evaluates a genuine second derivative rather than `0`-junk. Continuity on compact `[0, 1]^d` ensures genuine Bochner integrals on both sides.
- **Non-vacuity:** Non-vacuous; e.g., $d \ge 1$, $I = \mathbb{R}$, $U(r) = r \log r$ ($P(r) = r$), $m(t, x) = e^{\sin(2\pi x_0)}$, and divergence-producing velocity $v_0(t, x) = \frac{1}{m(t, x)}$ satisfy $\partial_t m + \operatorname{div}(mv) = 0$ with non-constant $v$ and nonzero $\operatorname{tr}((Dv)^2)$ and $\theta^2$.
- **Proof sketch:** By `deriv_integral_comp_density` (`[[Density-Functional-First-Derivative]]`), on open `I` we have $\frac{d}{d\tau}\int_{(0,1]^d} U(m) = -\int_{(0,1]^d} P(m)\theta$. Since `P(m) θ` is $C^1$ on `I ×ˢ univ` and periodic in $x$, apply `deriv_integral_cell_eq_matDeriv_add_div` (`[[Torus-Cell-Transport-Rule]]`):
  $$\frac{d^2}{dt^2} \int U(m) = -\int \bigl(D_t(P(m)\theta) + P(m)\theta^2\bigr).$$
  Expand $D_t(P(m)\theta) = P'(m)(D_t m)\theta + P(m) D_t\theta$ with $D_t m = -m\theta$ (from `hCE`) and $D_t\theta = \operatorname{div} a - \operatorname{tr}(S^2)$ (`matDeriv_divVec`, `[[Material-Derivative-Divergence-Commutator]]`). Combining terms yields $\int (P(m)\operatorname{tr}(S^2) + (m P'(m) - P(m))\theta^2 - P(m)\operatorname{div} a)$; periodic integration by parts (`integral_divVec_eq_zero` applied to $P(m) a$) turns $-\int P(m)\operatorname{div} a$ into $\int P'(m) Dm \cdot a$.
- **Mechanical warnings:** `mfg.py coherence` reports no warnings for `Density-Functional-Second-Derivative`.

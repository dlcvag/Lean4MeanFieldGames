Verdict: PASS

## Source & Premises Reconstruction

The note `vault/PDEBase/FokkerPlanck/Smooth-Displacement-Convexity.md` is tagged `project-lemma` with `sources: []` (per `plan.md`, section 7). Its statement defines the scope:
- Let $d \ge 1$, let $I \subseteq \mathbb{R}$ be open and preconnected (an open interval), let $m : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ and $v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$ be $C^\infty$ on $I \times \mathbb{R}^d$, with $m(t, \cdot)$ and $v(t, \cdot)$ $\mathbb{Z}^d$-periodic for every $t \in I$ (`[[Smooth-Periodic-Function]]`), and $m(t, x) > 0$ for all $(t, x) \in I \times \mathbb{R}^d$.
- Assume $\partial_t m + \operatorname{div}(m v) = 0$ holds pointwise on $I \times \mathbb{R}^d$ (`[[Torus-Eulerian-Calculus]]`).
- Let $U : \mathbb{R} \to \mathbb{R}$ be $C^3$ on $(0, \infty)$ and set $P(r) = r U'(r) - U(r)$. Assume:
  - $P(r) \ge 0$ for all $r > 0$;
  - $(1 - \frac{1}{d}) P(r) \le r P'(r)$ for all $r > 0$;
  - $Dv(t, x) = (\partial_j v_i)_{i,j}$ is a symmetric matrix for all $(t, x) \in I \times \mathbb{R}^d$;
  - zero material acceleration $a = D_t v = 0$, i.e., $(D_t v)_i(t, x) = 0$ for all $t \in I$, $x \in \mathbb{R}^d$, and $i$.
- Then $t \mapsto \int_{(0,1]^d} U(m(t, x))\,dx$ (`euclideanCell d`, `[[Torus-Measure]]`) is convex on $I$.

## Comparison: Vault Note vs. Lean Declaration

In `Challenges/PDEBase/FokkerPlanck/SmoothDisplacementConvexity.lean`:
- `mccann_convex_geodesic {d : ℕ} {I : Set ℝ} {m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hd : 1 ≤ d) {U : ℝ → ℝ} (hU : ContDiffOn ℝ 3 U (Ioi 0)) (hI : IsOpen I) (hconn : IsPreconnected I) (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ)) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ)) (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t)) (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x) (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0) (hS_symm : ∀ t ∈ I, ∀ x, (jac v t x).IsSymm) (ha_zero : ∀ t ∈ I, ∀ x i, matDerivVec v v t x i = 0) (hP_nonneg : ∀ r > 0, 0 ≤ r * deriv U r - U r) (hMcCann : ∀ r > 0, (1 - 1 / (d : ℝ)) * (r * deriv U r - U r) ≤ r * deriv (fun s => s * deriv U s - U s) r) : ConvexOn ℝ I (fun t => ∫ x in euclideanCell d, U (m t x))`

Every binder, hypothesis, and conclusion matches the vault statement directly.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md, section 7, project lemma) | Spatial dimension $d$ matching the note ($\mathbb{R}^d$). |
| `{I : Set ℝ}` | ruled (plan.md, section 7, project lemma) | Time domain $I \subseteq \mathbb{R}$ stated in the note. |
| `{m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}` | ruled (plan.md, section 7, project lemma) | Density function $m$ stated in the note. |
| `{v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}` | ruled (plan.md, section 7, project lemma) | Velocity field $v$ stated in the note. |
| `(hd : 1 ≤ d)` | ruled (plan.md, section 7, project lemma) | Dimension bound $d \ge 1$ stated in the note; avoids division by $0$ in $1 - 1/d$. |
| `{U : ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Internal energy density $U$ stated in the note. |
| `(hU : ContDiffOn ℝ 3 U (Ioi 0))` | ruled (plan.md, section 7, project lemma) | $C^3$ regularity of $U$ on $(0, \infty)$ stated in the note. |
| `(hI : IsOpen I)` | ruled (plan.md, section 7, project lemma) | Openness of $I$ stated in the note; makes `I ×ˢ univ` open and derivatives genuine on `I`. |
| `(hconn : IsPreconnected I)` | ruled (plan.md, section 7, project lemma) | Preconnectedness of $I$ stated in the note (on `ℝ`, ensures $I$ is convex as an interval). |
| `(hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | $C^\infty$ regularity of $m$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | $C^\infty$ regularity of $v$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(hm_per : ∀ t ∈ I, IsPeriodic (m t))`, `(hv_per : ∀ t ∈ I, IsPeriodic (v t))` | ruled (plan.md, section 7, project lemma) | Spatial $\mathbb{Z}^d$-periodicity of $m(t, \cdot)$ and $v(t, \cdot)$ for $t \in I$ stated in the note. |
| `(hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)` | ruled (plan.md, section 7, project lemma) | Strict positivity $m(t, x) > 0$ stated in the note; keeps $m(t, x) \in (0, \infty)$. |
| `(hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)` | ruled (plan.md, section 7, project lemma) | Continuity equation $\partial_t m + \operatorname{div}(mv) = 0$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(hS_symm : ∀ t ∈ I, ∀ x, (jac v t x).IsSymm)` | ruled (plan.md, section 7, project lemma) | Symmetry of the spatial Jacobian $Dv$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(ha_zero : ∀ t ∈ I, ∀ x i, matDerivVec v v t x i = 0)` | ruled (plan.md, section 7, project lemma) | Zero material acceleration $D_t v = 0$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(hP_nonneg : ∀ r > 0, 0 ≤ r * deriv U r - U r)` | ruled (plan.md, section 7, project lemma) | Nonnegativity $P(r) \ge 0$ for $r > 0$ stated in the note. |
| `(hMcCann : ∀ r > 0, (1 - 1 / (d : ℝ)) * (r * deriv U r - U r) ≤ r * deriv (fun s => s * deriv U s - U s) r)` | ruled (plan.md, section 7, project lemma) | McCann's pressure inequality $(1 - \frac{1}{d}) P(r) \le r P'(r)$ for $r > 0$ stated in the note. |

## Vacuity, Junk Values, and Proof Sketch

- **Junk values:** `hd : 1 ≤ d` keeps `(d : ℝ) ≥ 1 > 0` so `1 / (d : ℝ)` is genuine. `r > 0` in `hP_nonneg` and `hMcCann` (together with `hm_pos`) stays inside open `Ioi 0` where `U` is $C^3$, so `deriv U` and `deriv P` are genuine derivatives. `hI` and `hconn` ensure `I` is an open interval (convex in `ℝ`) where the energy functional is $C^2$.
- **Non-vacuity:** Non-vacuous; met by $m \equiv 1$, $v \equiv c$ (constant vector), $I = \mathbb{R}$, and $U(r) = r \log r$ ($P(r) = r \ge 0$, $r P'(r) = r \ge (1 - 1/d)r$).
- **Proof sketch:** Since `I` is open and preconnected in `ℝ`, it is convex (`isPreconnected_iff_ordConnected`). By `deriv2_integral_comp_density` (`[[Density-Functional-Second-Derivative]]`) and `ha_zero`, at every $t \in I$, the second derivative of $\mathcal{U}(t) = \int_{(0,1]^d} U(m(t, x))\,dx$ equals $\int_{(0,1]^d} (P(m) \operatorname{tr}(S^2) + (m P'(m) - P(m)) (\operatorname{tr} S)^2)\,dx$, where $S = Dv(t, x)$ is symmetric (`hS_symm`) and $\theta = \operatorname{div} v = \operatorname{tr} S$. Since $S$ is symmetric, `tr(S^2) ≥ (tr S)^2 / d` (Cauchy-Schwarz on eigenvalues of $S$), so with $P(m) \ge 0$ (`hP_nonneg`) and $m P'(m) - P(m) \ge -\frac{1}{d} P(m)$ (`hMcCann`), the integrand is bounded below by $P(m)(\operatorname{tr}(S^2) - \frac{1}{d}(\operatorname{tr} S)^2) \ge 0$. Thus $\mathcal{U}'' \ge 0$ on the open interval `I`, making $\mathcal{U}'$ monotone increasing and $\mathcal{U}$ convex on `I`.
- **Mechanical warnings:** `mfg.py coherence` reports no warnings for `Smooth-Displacement-Convexity`.

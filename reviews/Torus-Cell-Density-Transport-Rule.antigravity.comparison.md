Verdict: PASS

## Source & Premises Reconstruction

The note `vault/AnalysisBase/Domains/Torus-Cell-Density-Transport-Rule.md` is tagged `project-lemma` with `sources: []` (per `plan.md`, section 7). Its statement defines the scope:
- Let $I \subseteq \mathbb{R}$ be open, and let $m, f : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$, $v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$ be $C^1$ on $I \times \mathbb{R}^d$, with $m(t, \cdot)$, $f(t, \cdot)$, $v(t, \cdot)$ $\mathbb{Z}^d$-periodic for $t \in I$.
- Assume the continuity equation $\partial_t m + \operatorname{div}(m v) = 0$ holds pointwise on $I \times \mathbb{R}^d$.
- Then for $t \in I$,
  $$\frac{d}{dt} \int_{(0,1]^d} m f \, dx = \int_{(0,1]^d} m \, D_t f \, dx,$$
  with $\partial_t$, $\operatorname{div}$, and $D_t$ from `[[Torus-Eulerian-Calculus]]`, `euclideanCell d` from `[[Torus-Measure]]`, and periodicity from `[[Smooth-Periodic-Function]]`.

## Comparison: Vault Note vs. Lean Declaration

In `Challenges/AnalysisBase/Domains/TorusVectorCalculus.lean`:
- `deriv_integral_cell_mul_matDeriv {d : ℕ} {m f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (hI : IsOpen I) (hm : ContDiffOn ℝ 1 (Function.uncurry m) (I ×ˢ univ)) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ)) (hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ)) (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hf_per : ∀ t ∈ I, IsPeriodic (f t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t)) (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0) {t : ℝ} (ht : t ∈ I) : deriv (fun τ => ∫ x in euclideanCell d, m τ x * f τ x) t = ∫ x in euclideanCell d, m t x * matDeriv f v t x`

Every binder, hypothesis, continuity-equation condition, and conclusion matches the vault statement directly.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md, section 7, project lemma) | Spatial dimension $d$ matching the note ($\mathbb{R}^d$). |
| `{m f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}` | ruled (plan.md, section 7, project lemma) | Scalar density $m$ and observable $f$ stated in the note. |
| `{v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}` | ruled (plan.md, section 7, project lemma) | Velocity field $v$ stated in the note. |
| `{I : Set ℝ}` | ruled (plan.md, section 7, project lemma) | Time domain $I \subseteq \mathbb{R}$ stated in the note. |
| `(hI : IsOpen I)` | ruled (plan.md, section 7, project lemma) | Openness of $I$ stated in the note; makes $I \times \mathbb{R}^d$ open and `deriv` genuine at $t \in I$. |
| `(hm : ContDiffOn ℝ 1 (Function.uncurry m) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | $C^1$ regularity of $m$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | $C^1$ regularity of $f$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | $C^1$ regularity of $v$ on $I \times \mathbb{R}^d$ stated in the note. |
| `(hm_per : ∀ t ∈ I, IsPeriodic (m t))` | ruled (plan.md, section 7, project lemma) | $\mathbb{Z}^d$-periodicity of $m(t, \cdot)$ for $t \in I$ stated in the note. |
| `(hf_per : ∀ t ∈ I, IsPeriodic (f t))` | ruled (plan.md, section 7, project lemma) | $\mathbb{Z}^d$-periodicity of $f(t, \cdot)$ for $t \in I$ stated in the note. |
| `(hv_per : ∀ t ∈ I, IsPeriodic (v t))` | ruled (plan.md, section 7, project lemma) | $\mathbb{Z}^d$-periodicity of $v(t, \cdot)$ for $t \in I$ stated in the note. |
| `(hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)` | ruled (plan.md, section 7, project lemma) | Continuity equation $\partial_t m + \operatorname{div}(mv) = 0$ on $I \times \mathbb{R}^d$ stated in the note. |
| `{t : ℝ}` and `(ht : t ∈ I)` | ruled (plan.md, section 7, project lemma) | Evaluation time $t \in I$ stated in the note. |

## Vacuity, Junk Values, and Proof Sketch

- **Junk values:** `hI : IsOpen I` and `ht : t ∈ I` ensure `I ×ˢ univ` is open and `deriv` at `t` (as well as `dtVec`, `divVec`, `partialDeriv` in `matDeriv`) evaluates genuine derivatives with no zero-junk values. Boundedness of `euclideanCell d` (`(0, 1]^d`) together with continuity of $m, f, D_t f$ guarantees both Bochner integrals are genuine (finite measure, continuous bounded integrands).
- **Non-vacuity:** Non-vacuous; e.g., constant-velocity transport $v(t, x) = c$, $m(t, x) = 2 + \sin(2\pi (x_1 - c_1 t))$ with $f(t, x) = \cos(2\pi x_1)$ (for $d \ge 1$ and $c_1 \ne 0$) satisfies $\partial_t m + \operatorname{div}(mv) = 0$ with non-zero time derivative on both sides.
- **Proof sketch:** Apply `deriv_integral_cell_eq_matDeriv_add_div` (`[[Torus-Cell-Transport-Rule]]`) to the product $m f$ and velocity $v$ (which are $C^1$ and periodic on $I$). This gives $\frac{d}{dt} \int_{(0,1]^d} mf = \int_{(0,1]^d} (D_t(mf) + mf \operatorname{div} v)$. By the product rule for $\partial_t$ and $\partial_i$, $D_t(mf) = f D_t m + m D_t f$, and expanding `divVec (m t • v t)` yields $D_t m + m \operatorname{div} v = \partial_t m + \operatorname{div}(mv) = 0$ by `hCE`. Thus $f D_t m + m f \operatorname{div} v = 0$, leaving $\int_{(0,1]^d} m D_t f$.
- **Mechanical warnings:** `mfg.py coherence` reports no warnings for `Torus-Cell-Density-Transport-Rule`.

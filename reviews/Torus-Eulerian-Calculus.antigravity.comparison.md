Verdict: PASS

Note: `Torus-Eulerian-Calculus` (`vault/AnalysisBase/Domains/Torus-Eulerian-Calculus.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no source prints these definitions in this setting).
Lean: `AnalysisBase.Domains.dtVec`, `AnalysisBase.Domains.divVec`, `AnalysisBase.Domains.jac`, `AnalysisBase.Domains.matDeriv`, `AnalysisBase.Domains.matDerivVec` (`lean/AnalysisBase/Spec/Domains/TorusVectorCalculus.lean`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source gives these definitions in this setting, the comparison checks the note's `## Statement` against all five Lean definitions:
- On $\mathbb{R}^d$ with `partialDeriv i f x = fderiv ℝ f x e_i` (zero outside points of differentiability), for scalar $f : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ and vector fields $F : \mathbb{R}^d \to \mathbb{R}^d$ and $v, w : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$:
  - time derivative: $\partial_t f(t, x) = \frac{d}{d\tau}\big|_{\tau=t} f(\tau, x)$;
  - divergence: $\operatorname{div} F(x) = \sum_i \partial_i F_i(x)$;
  - spatial Jacobian matrix: $(Dv)_{ij}(t, x) = \partial_j v_i(t, x)$;
  - scalar material derivative: $D_t f = \partial_t f + \sum_i v_i \, \partial_i f$;
  - vector material derivative: $(D_t w)_i = D_t(w_i)$.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md, section 7, project lemma) | Spatial dimension $d$ of `EuclideanSpace ℝ (Fin d)` in `## Statement` |
| `(f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)` | ruled (plan.md, section 7, project lemma) | Scalar time-space field $f$ |
| `(F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))` | ruled (plan.md, section 7, project lemma) | Spatial vector field $F$ for divergence |
| `(v w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))` | ruled (plan.md, section 7, project lemma) | Time-dependent velocity/vector fields $v, w$ |
| `(t : ℝ)` and `(x : EuclideanSpace ℝ (Fin d))` | ruled (plan.md, section 7, project lemma) | Evaluation time $t$ and position $x$ |

## Definition verdicts

- **Body:**
  - `dtVec f t x := deriv (fun τ => f τ x) t` matches $\frac{d}{d\tau}\big|_{\tau=t} f(\tau, x)$.
  - `divVec F x := ∑ i : Fin d, partialDeriv i (fun y => F y i) x` matches $\sum_i \partial_i F_i(x)$.
  - `jac v t x := Matrix.of fun i j => partialDeriv j (fun y => v t y i) x` matches $(Dv)_{ij}(t, x) = \partial_j v_i(t, x)$.
  - `matDeriv f v t x := dtVec f t x + ∑ i : Fin d, v t x i * partialDeriv i (f t) x` matches $\partial_t f + \sum_i v_i \, \partial_i f$.
  - `matDerivVec v w t x := WithLp.toLp 2 fun i => matDeriv (fun τ y => w τ y i) v t x` matches $(D_t w)_i = D_t(w_i)$.
- **Carrier / type:** Uses `EuclideanSpace ℝ (Fin d)` (conforming to `plan.md` section 14 concrete setting) and returns `ℝ`, `Matrix (Fin d) (Fin d) ℝ`, or `EuclideanSpace ℝ (Fin d)` cleanly.
- **Well-definedness independent of representatives:** Total functions on $\mathbb{R}$ and `EuclideanSpace ℝ (Fin d)` are canonical without quotient representatives.
- **Characterization:** Exactly characterizes the five Eulerian differential operators of continuum mechanics on $\mathbb{R}^d$.
- **Arbitrary choice / junk values:** No `Classical.choose`. Both `deriv` and `partialDeriv` are total functions returning `0` at points of non-differentiability; `## Statement`, `## Fidelity`, and the file header explicitly disclose this `0` convention and note that theorems using these operators carry explicit $C^1$ or $C^2$ regularity hypotheses.

Verdict: PASS

## Source & Premises Reconstruction

The note `vault/AnalysisBase/Sobolev/Lift-Substitution-Circle-Map.md` is tagged `project-lemma` with `sources: []` (per `plan.md`, section 7). Its statement defines the scope:
- Let $X : \mathbb{R} \to \mathbb{R}$ be of class $C^1$ with $X(a + 1) = X(a) + 1$ for all $a \in \mathbb{R}$.
- Let $\varphi : \mathbb{R} \to \mathbb{R}$ be continuous and $1$-periodic, $\varphi(x + 1) = \varphi(x)$.
- Then
  $$\int_0^1 \varphi(X(a)) \, X'(a) \, da = \int_0^1 \varphi(x) \, dx.$$
  No monotonicity of $X$ is assumed.

## Comparison: Vault Note vs. Lean Declaration

In `Challenges/AnalysisBase/Sobolev/PeriodicC1Wirtinger.lean`:
- `integral_comp_lift_mul_deriv {X φ : ℝ → ℝ} (hX : ContDiff ℝ 1 X) (hX_lift : ∀ a : ℝ, X (a + 1) = X a + 1) (hφ : Continuous φ) (hφ_per : Function.Periodic φ 1) : ∫ a in (0 : ℝ)..1, φ (X a) * deriv X a = ∫ x in (0 : ℝ)..1, φ x`

Every binder, hypothesis, and conclusion matches the vault note literally.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X φ : ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Lift map $X$ and integrand $\varphi$ stated in the note. |
| `(hX : ContDiff ℝ 1 X)` | ruled (plan.md, section 7, project lemma) | $C^1$ regularity of $X$ on $\mathbb{R}$ stated in the note. |
| `(hX_lift : ∀ a : ℝ, X (a + 1) = X a + 1)` | ruled (plan.md, section 7, project lemma) | Degree-one lift property $X(a + 1) = X(a) + 1$ stated in the note. |
| `(hφ : Continuous φ)` | ruled (plan.md, section 7, project lemma) | Continuity of $\varphi$ stated in the note. |
| `(hφ_per : Function.Periodic φ 1)` | ruled (plan.md, section 7, project lemma) | $1$-periodicity of $\varphi$ stated in the note. |

## Vacuity, Junk Values, and Proof Sketch

- **Junk values:** Global `hX : ContDiff ℝ 1 X` ensures `deriv X a` is a genuine derivative everywhere (never differentiability junk `0`), and `hφ : Continuous φ` together with `ContDiff ℝ 1 X` ensures both `a ↦ φ (X a) * deriv X a` and `φ` are continuous, hence interval integrable on `[0, 1]` (never `intervalIntegral` junk `0`).
- **Non-vacuity:** Non-vacuous; e.g., $X(a) = a + \frac{1}{2\pi}\sin(2\pi a)$ (or non-monotone $X(a) = a + \sin(2\pi a)$) and $\varphi(x) = \cos(2\pi x)$ or $\varphi(x) = 1 + \cos(2\pi x)$ satisfy all hypotheses with both integrals equal to $1$.
- **Proof sketch:** Since $X$ is $C^1$, `HasDerivAt X (deriv X a) a` holds for every $a$, and `a ↦ deriv X a` is continuous, so `intervalIntegral.integral_comp_mul_deriv` (no monotonicity needed) yields $\int_0^1 \varphi(X(a)) X'(a)\,da = \int_{X(0)}^{X(1)} \varphi(x)\,dx$. Since $X(1) = X(0) + 1$ by `hX_lift` and $\varphi$ is $1$-periodic (`hφ_per`), `Function.Periodic.intervalIntegral_add_eq` shifts the interval $[X(0), X(0) + 1]$ to $[0, 1]$, giving $\int_0^1 \varphi(x)\,dx$.
- **Mechanical warnings:** `mfg.py coherence` reports no warnings for `Lift-Substitution-Circle-Map`.

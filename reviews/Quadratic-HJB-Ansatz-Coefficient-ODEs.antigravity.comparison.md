Verdict: PASS

## Source reconstruction (`project-lemma`)

`Quadratic-HJB-Ansatz-Coefficient-ODEs` (`vault/MFG/LinearQuadratic/Quadratic-HJB-Ansatz-Coefficient-ODEs.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that no printed source states it in this form and that it is a project lemma (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

For $V(t, x) = \frac{1}{2} P(t) \lVert x \rVert^2 + \langle \beta(t), x \rangle + \gamma(t)$ on `EuclideanSpace ℝ (Fin d)`:
1. **Coefficient expansion at $t \in [t_0, T]$ (`quadratic_hjb_iff`):** Because `hP`, `hβ`, and `hγ` assume pointwise two-sided differentiability of $P, \beta, \gamma$ at every $t \in [t_0, T]$, `deriv (fun s => V s x) t` is the true time derivative $\frac{1}{2} (\mathrm{deriv}\, P\, t)\lVert x \rVert^2 + \langle \mathrm{deriv}\, \beta\, t, x \rangle + \mathrm{deriv}\, \gamma\, t$ for every $x \in \mathbb{R}^d$. In $x$, $V(t, \cdot)$ is a smooth quadratic polynomial, so `gradient (V t) x = P t • x + β t` and `fderiv ℝ (gradient (V t)) x` is the linear map $h \mapsto P(t) \cdot h$, whose `LinearMap.trace` on `EuclideanSpace ℝ (Fin d)` is $d \cdot P(t)$. Substituting into the HJB expression gives
$$a(t)\lVert x \rVert^2 + \langle B(t), x \rangle + c(t) = 0,$$
where $a(t) = \frac{1}{2}(P(t)^2 - P'(t)) - c_2(t)$, $B(t) = P(t)\cdot \beta(t) - P(t)\cdot v(t) - c_1(t) - \beta'(t)$, and $c(t) = \frac{1}{2}\lVert \beta(t) \rVert^2 - \langle \beta(t), v(t) \rangle - \nu d P(t) - c_0(t) - \gamma'(t)$.
   - **($\Longleftarrow$):** Clearly $a(t) = 0, B(t) = 0, c(t) = 0$ implies vanishing for all $x$.
   - **($\implies$):** Evaluating at $x = 0$ gives $c(t) = 0$. Averaging at $x$ and $-x$ isolates $a(t)\lVert x \rVert^2 = 0$; since `hd : 0 < d`, `EuclideanSpace ℝ (Fin d)` has a unit vector $e_0$, forcing $a(t) = 0$. Then $\langle B(t), x \rangle = 0$ for all $x$, and setting $x = B(t)$ gives $\lVert B(t) \rVert^2 = 0$, hence $B(t) = 0$.
2. **Terminal vanishing (`quadratic_value_terminal_iff`):** The exact same evaluation at $x = 0$, $x = \pm e_0$ (using `hd : 0 < d`), and $x = \beta(T)$ proves $(1/2) P(T) \lVert x \rVert^2 + \langle \beta(T), x \rangle + \gamma(T) = 0$ for all $x$ iff $P(T) = 0, \beta(T) = 0, \gamma(T) = 0$.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/MFG/LinearQuadratic/Quadratic-HJB-Ansatz-Coefficient-ODEs.md`):** States for $d \ge 1$ and $P, \beta, \gamma$ differentiable on $[t_0, T]$ that the quadratic ansatz $V(t, x)$ solves the isotropic LQ HJB equation iff $P, \beta, \gamma$ satisfy the three Riccati/linear/scalar ODEs, and $V(T, \cdot) \equiv 0$ iff $P(T) = 0, \beta(T) = 0, \gamma(T) = 0$.
- **Challenge (`Challenges/MFG/LinearQuadratic/QuadraticHJBAnsatz.lean:24-47`):** Declares `MFG.LinearQuadratic.quadratic_hjb_iff` and `MFG.LinearQuadratic.quadratic_value_terminal_iff`.
- **Match:** Exact correspondence between note and both challenge declarations.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $d = 1, t_0 = 0, T = 1, \nu = 1, v = c_1 = 0, c_0 = c_2 = 0, P = \gamma = 0, \beta = 0$.
- **Junk values:** `DifferentiableAt` at every $t \in [t_0, T]$ rules out `deriv = 0` junk at non-differentiable points; $V(t, \cdot)$ is a polynomial in $x$, so `gradient`, `fderiv`, and `LinearMap.trace` take their canonical values; `0 < d` avoids the $d = 0$ degeneracy where $\lVert x \rVert^2 = 0$ leaves $P$ unconstrained.
- **Coherence:** No coherence warnings reported for this note.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md section 7) | Ambient Euclidean dimension in the `project-lemma` ansatz equivalence. |
| `(hd : 0 < d)` | ruled (plan.md section 7) | Positive dimension needed so unit vectors exist to identify `P` and $P'$. |
| `{t₀ T ν : ℝ}` | ruled (plan.md section 7) | Time endpoints $t_0, T$ and viscosity $\nu$ in `quadratic_hjb_iff` (and `T` in `quadratic_value_terminal_iff`). |
| `{v c₁ : ℝ → EuclideanSpace ℝ (Fin d)}` | ruled (plan.md section 7) | Time-dependent drift $v$ and linear cost $c_1$. |
| `{c₀ c₂ P γ : ℝ → ℝ}` | ruled (plan.md section 7) | Scalar cost coefficients $c_0, c_2$ and scalar ansatz coefficients $P, \gamma$. |
| `{β : ℝ → EuclideanSpace ℝ (Fin d)}` | ruled (plan.md section 7) | Vector ansatz coefficient $\beta$. |
| `(hP : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ P t)` | ruled (plan.md section 7) | Two-sided differentiability of $P$ on `[t₀, T]`, ensuring `deriv` is genuine. |
| `(hβ : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ β t)` | ruled (plan.md section 7) | Two-sided differentiability of $\beta$ on `[t₀, T]`. |
| `(hγ : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ γ t)` | ruled (plan.md section 7) | Two-sided differentiability of $\gamma$ on `[t₀, T]`. |

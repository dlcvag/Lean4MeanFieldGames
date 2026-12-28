Verdict: PASS

## Source reconstruction (`project-lemma`)

`Monotone-Derivative-Criterion` (`vault/AnalysisBase/Monotone/Monotone-Derivative-Criterion.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

1. **Abstract pairing criterion (`strongMonotone_iff_pairing_deriv`):**
   - **($\implies$):** Fix $x \in S$ and $\xi \in X$. Since $S$ is open (`hSo`), there exists $\delta > 0$ such that $y_t = x + t \cdot \xi \in S$ for all $t \in (0, \delta)$. Applying the monotonicity hypothesis at $(x, y_t)$ gives $c t^2 \lVert \xi \rVert^2 = c \lVert x - y_t \rVert^2 \le P(x)(-t \xi) - P(y_t)(-t \xi) = t\bigl(P(x + t\xi)\xi - P(x)\xi\bigr)$ by homogeneity `hlin`. Dividing by $t^2 > 0$ yields $\frac{P(x + t\xi)\xi - P(x)\xi}{t} \ge c \lVert \xi \rVert^2$ for all $t \in (0, \delta)$. Since `hP` at $t = 0$ gives $\lim_{t \to 0^+} \frac{P(x + t\xi)\xi - P(x)\xi}{t} = Q(x)\xi$, passing to the limit gives $c \lVert \xi \rVert^2 \le Q(x)\xi$.
   - **($\Longleftarrow$):** Fix $x, y \in S$ and consider $\varphi(s) = P(y + s \cdot (x - y))(x - y)$ on $[0, 1]$. By convexity of $S$ (`hSc`), $y + s \cdot (x - y) = (1 - s)y + s x \in S$ for every $s \in [0, 1]$, so `hP` gives $\varphi'(s) = Q(y + s \cdot (x - y))(x - y) \ge c \lVert x - y \rVert^2$ everywhere on $[0, 1]$ (in particular $\varphi$ is continuous on $[0, 1]$ and differentiable on $[0, 1]$). By the mean value inequality for derivatives bounded below, $P(x)(x - y) - P(y)(x - y) = \varphi(1) - \varphi(0) \ge c \lVert x - y \rVert^2$.
2. **Fréchet derivative criteria (`strongMonotone_iff_fderiv_le`, `isMonotoneOperator_iff_fderiv_nonneg`):** Apply `strongMonotone_iff_pairing_deriv` to $P(x)(w) = A(x)(w)$ (linear in $w$) and $Q(y)(w) = A'(y)(w)(w)$, where `HasDerivAt` of $s \mapsto A(x + s \cdot w)(w)$ follows from `hA` by the chain rule and continuous evaluation. Setting $c = 0$ recovers `IsMonotoneOperator S A`.
3. **Hilbert-space derivative criteria (`strongMonotone_inner_iff_inner_fderiv_le`, `inner_sub_nonneg_iff_inner_fderiv_nonneg`):** Apply `strongMonotone_iff_pairing_deriv` on $E$ with $P(x)(w) = \langle F(x), w \rangle_{\mathbb{R}}$ and $Q(y)(w) = \langle DF(y) w, w \rangle_{\mathbb{R}}$, and set $c = 0$ for the monotone case (`CompleteSpace` is not needed).

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/Monotone/Monotone-Derivative-Criterion.md`):** Summarizes the equivalence on open convex sets between strong monotonicity (and monotonicity) and quadratic lower bounds on the directional/Fréchet derivative, for abstract pairings, dual-valued operators $X \to X^*$, and maps $E \to E$ on inner product spaces.
- **Challenge (`Challenges/AnalysisBase/Monotone/DerivativeCriterion.lean:25-73`):** Declares `strongMonotone_iff_pairing_deriv`, `strongMonotone_iff_fderiv_le`, `isMonotoneOperator_iff_fderiv_nonneg`, `strongMonotone_inner_iff_inner_fderiv_le`, and `inner_sub_nonneg_iff_inner_fderiv_nonneg`.
- **Match:** Exact match across all five challenge declarations and `IsMonotoneOperator` from `AnalysisBase.Spec.Monotone.Basic`.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $X = E = \mathbb{R}$, $S = \mathbb{R}$, $A(x)(w) = F(x) w = x w$, $c = 1$; holds vacuously when $S = \emptyset$ and nontrivially when $S$ is open convex.
- **Junk values:** Global `HasDerivAt` / `HasFDerivAt` on $S$ avoids `fderiv` junk outside differentiability, and openness + convexity of $S$ ensure line segments and small perturbations stay in $S$.
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type*}` | typing | Real normed space carrier for Core criteria. |
| `[NormedAddCommGroup X]` | typing | Normed additive group structure on `X`. |
| `[NormedSpace ℝ X]` | typing | Real normed space structure on `X`. |
| `{S : Set X}` | ruled (plan.md section 7) | Domain subset of `X` in `strongMonotone_iff_pairing_deriv`, `strongMonotone_iff_fderiv_le`, and `isMonotoneOperator_iff_fderiv_nonneg`. |
| `(hSo : IsOpen S)` | ruled (plan.md section 7) | Openness of `S` ensuring small perturbations $x + t \xi \in S$. |
| `(hSc : Convex ℝ S)` | ruled (plan.md section 7) | Convexity of `S` ensuring line segments between $x, y \in S$ remain in `S`. |
| `{P Q : X → X → ℝ}` | ruled (plan.md section 7) | Pairing `P` and directional derivative form `Q` in `strongMonotone_iff_pairing_deriv`. |
| `{c : ℝ}` | ruled (plan.md section 7) | Strong monotonicity constant in `strongMonotone_iff_pairing_deriv`, `strongMonotone_iff_fderiv_le`, and `strongMonotone_inner_iff_inner_fderiv_le`. |
| `(hlin : ∀ x (s : ℝ) w, P x (s • w) = s * P x w)` | ruled (plan.md section 7) | Scalar homogeneity of `P x` in its direction argument. |
| `(hP : ∀ x ∈ S, ∀ w : X, ∀ t : ℝ, x + t • w ∈ S → HasDerivAt (fun s : ℝ => P (x + s • w) w) (Q (x + t • w) w) t)` | ruled (plan.md section 7) | Directional differentiability of $s \mapsto P(x + s w) w$ inside `S`. |
| `{A : X → StrongDual ℝ X}` | ruled (plan.md section 7) | Dual-valued operator in `strongMonotone_iff_fderiv_le` and `isMonotoneOperator_iff_fderiv_nonneg`. |
| `{A' : X → X →L[ℝ] StrongDual ℝ X}` | ruled (plan.md section 7) | Fréchet derivative field of `A`. |
| `(hA : ∀ x ∈ S, HasFDerivAt A (A' x) x)` | ruled (plan.md section 7) | Fréchet differentiability of `A` on `S`. |
| `{E : Type*}` | typing | Inner product space carrier for Hilbert-section criteria. |
| `[NormedAddCommGroup E]` | typing | Normed additive group structure on `E`. |
| `[InnerProductSpace ℝ E]` | typing | Real inner product structure on `E`. |
| `{S : Set E}` | ruled (plan.md section 7) | Domain subset of `E` in `strongMonotone_inner_iff_inner_fderiv_le` and `inner_sub_nonneg_iff_inner_fderiv_nonneg`. |
| `(hSo : IsOpen S)` | ruled (plan.md section 7) | Openness of `S` in `E`. |
| `(hSc : Convex ℝ S)` | ruled (plan.md section 7) | Convexity of `S` in `E`. |
| `{F : E → E}` | ruled (plan.md section 7) | Map on inner product space `E`. |
| `{DF : E → E →L[ℝ] E}` | ruled (plan.md section 7) | Fréchet derivative field of `F` on `S`. |
| `(hF : ∀ x ∈ S, HasFDerivAt F (DF x) x)` | ruled (plan.md section 7) | Fréchet differentiability of `F` on `S`. |

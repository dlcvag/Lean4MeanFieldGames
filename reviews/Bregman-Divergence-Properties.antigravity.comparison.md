Verdict: PASS

## Source reconstruction (`project-lemma`)

`Bregman-Divergence-Properties` (`vault/AnalysisBase/Convex/Bregman-Divergence-Properties.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states that no printed source is cited and that the Lean proofs were adapted from a private formalization (`plan.md` section 7, 22 November 2026 ruling). On a real normed space $X$, for $\Phi : X \to \mathbb{R}$ and $D\Phi : X \to X^*$:

1. $D_\Phi(a, a) = 0$ for any $\Phi, D\Phi$.
2. Three-point identity: $D_\Phi(a, c) - D_\Phi(a, b) - D_\Phi(b, c) = \langle D\Phi(b) - D\Phi(c),\, a - b\rangle$ for any $\Phi, D\Phi$.
3. Nonnegativity: if $\Phi$ is convex on $X$ and Fréchet differentiable everywhere with derivative $D\Phi(x)$, then $D_\Phi(a, b) \ge 0$ for all $a, b \in X$.
4. Diagonal vanishing: if $\Phi$ is strictly convex on $X$ and Fréchet differentiable everywhere with derivative $D\Phi(x)$, then $D_\Phi(a, b) = 0 \iff a = b$.

## Proof sketch

1. `bregman_self`: $D_\Phi(a, a) = \Phi(a) - \Phi(a) - D\Phi(a)(a - a) = 0$ since $D\Phi(a)(0) = 0$.
2. `bregman_three_point`: expanding $D_\Phi(a, c) - D_\Phi(a, b) - D_\Phi(b, c)$ cancels all $\Phi$ terms and leaves
   $$-D\Phi(c)(a - c) + D\Phi(b)(a - b) + D\Phi(c)(b - c) = D\Phi(b)(a - b) - D\Phi(c)((a - c) - (b - c)) = (D\Phi(b) - D\Phi(c))(a - b).$$
3. `bregman_nonneg`: consider $g(t) = \Phi(b + t(a - b))$ on $\mathbb{R}$. Since $\Phi$ is convex on `Set.univ`, $g$ is convex on `Set.univ`; by the chain rule, `HasDerivAt g (DΦ b (a - b)) 0`. By convexity of $g$, the slope $(g(1) - g(0)) / (1 - 0) = \Phi(a) - \Phi(b)$ is at least $g'(0) = D\Phi(b)(a - b)$, which is $0 \le D_\Phi(a, b)$.
4. `bregman_eq_zero_iff`: `a = b → bregman Φ DΦ a b = 0` is `bregman_self`. Conversely, suppose $D_\Phi(a, b) = 0$ and $a \ne b$. Let $m = \frac12(a + b)$, so $m - b = \frac12(a - b)$. Strict convexity on `Set.univ` gives $\Phi(m) < \frac12\Phi(a) + \frac12\Phi(b)$. On the other hand, `bregman_nonneg` gives $0 \le D_\Phi(m, b) = \Phi(m) - \Phi(b) - \frac12 D\Phi(b)(a - b)$, and substituting $D\Phi(b)(a - b) = \Phi(a) - \Phi(b)$ (from $D_\Phi(a, b) = 0$) yields $0 \le \Phi(m) - \frac12(\Phi(a) + \Phi(b))$, a contradiction.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/Convex/Bregman-Divergence-Properties.md`):** States items 1–4 cleanly and explicitly notes both in `## Statement` and `## Fidelity` that items 1–2 need no convexity or differentiability while items 3–4 assume global convexity/strict convexity on $X$ and global Fréchet differentiability `∀ x, HasFDerivAt Φ (DΦ x) x`.
- **Challenge (`Challenges/AnalysisBase/Convex/Bregman.lean:20-38`):** Declares `bregman_self`, `bregman_three_point`, `bregman_nonneg`, and `bregman_eq_zero_iff` using `AnalysisBase.Convex.bregman` (`lean/AnalysisBase/Spec/Convex/Bregman.lean:24-26`).
- **Constants and witnesses:** None of the four theorems introduce existential witnesses or hidden constants.
- **Match:** Exact match between note and Lean challenge statements.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $X = \mathbb{R}$ (or any real Hilbert space), $\Phi(x) = x^2$ (or $\lVert x \rVert^2$), giving $D_\Phi(a, b) = (a - b)^2 \ge 0$ and $(a - b)^2 = 0 \iff a = b$.
- **Junk values:** `DΦ` is supplied explicitly and tied to `Φ` via `HasFDerivAt Φ (DΦ x) x`, avoiding `fderiv = 0` junk at nondifferentiable points; `ConvexOn ℝ Set.univ Φ` avoids partial-domain junk.
- **Coherence:** No mechanical statement warnings (only the expected open-task warning on this unlanded branch).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type*}` | ruled (plan.md section 7) | Ambient vector space in this `project-lemma` (`bregman_self`, `bregman_three_point`, `bregman_nonneg`, `bregman_eq_zero_iff`). |
| `[NormedAddCommGroup X]` | ruled (plan.md section 7) | Normed additive group structure on `X`. |
| `[NormedSpace ℝ X]` | ruled (plan.md section 7) | Real vector space structure on `X` matching $X^*$ in the note. |
| `(Φ : X → ℝ)` / `{Φ : X → ℝ}` | ruled (plan.md section 7) | Potential function $\Phi : X \to \mathbb{R}$. |
| `(DΦ : X → StrongDual ℝ X)` / `{DΦ : X → StrongDual ℝ X}` | ruled (plan.md section 7) | Derivative map $D\Phi : X \to X^*$ passed explicitly as data. |
| `(hconv : ConvexOn ℝ Set.univ Φ)` | ruled (plan.md section 7) | Global convexity of $\Phi$ in `bregman_nonneg`. |
| `(hconv : StrictConvexOn ℝ Set.univ Φ)` | ruled (plan.md section 7) | Global strict convexity of $\Phi$ in `bregman_eq_zero_iff`. |
| `(hd : ∀ x, HasFDerivAt Φ (DΦ x) x)` | ruled (plan.md section 7) | Global Fréchet differentiability of $\Phi$ with derivative `DΦ x` (`bregman_nonneg`, `bregman_eq_zero_iff`). |
| `(a b : X)` / `(a b c : X)` | ruled (plan.md section 7) | Points in `X` at which the identities/inequalities are evaluated. |

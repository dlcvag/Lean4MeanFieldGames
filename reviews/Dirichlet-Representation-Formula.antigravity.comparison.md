# Fidelity audit: `Dirichlet-Representation-Formula`

- **Note:** `vault/PDEBase/HamiltonJacobi/Dirichlet-Representation-Formula.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.dirichlet_isGLB_discountedAction`
- **Challenge module:** `Challenges/PDEBase/HamiltonJacobi/BoundaryRepresentation.lean` (lines 74–108)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix E, Theorem E.5 (`thm:HJ-Dirichlet`, `literature/books/Tran2021/appendix-boundary-value.tex`, lines 209–230), with standing domain assumption at line 22, Definition E.1 at lines 35–58, and the Dirichlet problem (E.5) at lines 155–171.

## Source statement

Under Appendix E's standing assumption (`appendix-boundary-value.tex`, line 22) that $U \subset \mathbb{R}^n$ is an open, bounded domain with smooth boundary, and given $g \in C(\partial U)$ (`appendix-boundary-value.tex`, line 162), Theorem E.5 assumes
$$F(x, z, p) = z + H(x, p) \qquad \text{for all } (x, z, p) \in \overline{U} \times \mathbb{R} \times \mathbb{R}^n,$$
where $H \in C^1(\overline{U} \times \mathbb{R}^n)$ satisfies that $p \mapsto H(x, p)$ is convex for every $x \in \overline{U}$, and
$$\lim_{|p| \to \infty} \left( \min_{x \in \overline{U}} \frac{H(x, p)}{|p|} \right) = +\infty,$$
with $L$ the Legendre transform of $H$. Then the unique viscosity solution $u$ to the Dirichlet problem $u + H(x, Du) = 0$ in $U$, $u = g$ on $\partial U$ (in the viscosity sense of Definition E.1) has the representation formula
$$u(x) = \inf \Bigl\{ \int_0^{\tau_x} e^{-s} L\bigl(\gamma(s), -\gamma'(s)\bigr)\,ds + e^{-\tau_x} g(\gamma(\tau_x)) : \gamma(0) = x,\; \gamma \in \mathrm{AC}([0, \infty), \overline{U}) \Bigr\},$$
where $\tau_x = \tau_x(\gamma) = \min\{t > 0 : \gamma(t) \in \partial U\}$ is the first exit time from $U$, with the convention $\tau_x = \infty$ and $e^{-\tau_x} g(\gamma(\tau_x)) = 0$ if $\{t > 0 : \gamma(t) \in \partial U\} = \emptyset$.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of the ambient space $\mathbb{R}^n$ (`appendix-boundary-value.tex`, line 22). |
| `{U : Set (EuclideanSpace ℝ (Fin n))}` | `source` | Domain $U \subset \mathbb{R}^n$ (`appendix-boundary-value.tex`, line 22). |
| `hU_ne : U.Nonempty` | `standing` | "Domain" implies $U$ is nonempty (`appendix-boundary-value.tex`, line 22). |
| `hU_bdd : Bornology.IsBounded U` | `standing` | "Bounded domain" (`appendix-boundary-value.tex`, line 22). |
| `{ρ : EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Smooth defining function representing an open set with smooth boundary (`appendix-boundary-value.tex`, line 22). |
| `hρ : ContDiff ℝ (⊤ : ℕ∞) ρ` | `standing` | $C^\infty$ regularity of $\rho$ (`appendix-boundary-value.tex`, line 22). |
| `hUρ : U = {x ∈ ℝⁿ with ρ x < 0}` | `standing` | Encodes $U$ as the open sublevel set $\{x : \rho(x) < 0\}$ (`appendix-boundary-value.tex`, line 22). |
| `hρ_grad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0` | `standing` | Regular-value condition on $\{\rho = 0\}$ making $\partial U = \{\rho = 0\}$ a smooth compact hypersurface with inward normal $-\nabla\rho / \|\nabla\rho\|$ (`appendix-boundary-value.tex`, line 22). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H(x, p)$ (`appendix-boundary-value.tex`, lines 212–214). |
| `hH : ContDiffOn ℝ 1 (fun z => H z.1 z.2) (closure U ×ˢ univ)` | `source` | $H \in C^1(\overline{U} \times \mathbb{R}^n)$ (`appendix-boundary-value.tex`, line 214). |
| `hH_conv : ∀ x ∈ closure U, ConvexOn ℝ Set.univ (H x)` | `source` | Convexity of $p \mapsto H(x, p)$ for $x \in \overline{U}$ (`appendix-boundary-value.tex`, line 214). |
| `hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p` | `source` | Division-free equivalent of $\lim_{\|p\| \to \infty} \min_{x \in \overline{U}} H(x, p)/\|p\| = +\infty$ (`appendix-boundary-value.tex`, line 216). |
| `{g : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Boundary datum $g$ (`appendix-boundary-value.tex`, lines 162, 221). |
| `hg : ContinuousOn g (frontier U)` | `source` | $g \in C(\partial U)$ (`appendix-boundary-value.tex`, line 162; `frontier U` equals $\partial U$). |

## Conclusion audit

The Lean conclusion is a two-part conjunction matching "the unique viscosity solution $u$ ... has the representation formula":
1. **Existence:** `∃ u, ContinuousOn u (closure U) ∧ IsDirichletViscositySolution U (fun x z p => z + H x p) g u`, matching Definition E.1's requirement $u \in C(\overline{U})$ (`appendix-boundary-value.tex`, line 35).
2. **Formula for every continuous solution (implying uniqueness):** for any $u$ with `ContinuousOn u (closure U)` and `IsDirichletViscositySolution U (fun x z p => z + H x p) g u`, and every $x \in U$, `IsGLB {...} (u x)`.

Detailed verification of the domain, exit time, and junk-value avoidance:
- **Evaluation domain `x ∈ U`:** Tran states $\tau_x = \min\{t > 0 : \gamma(t) \in \partial U\}$ without restricting $x$, whereas for $x \in \partial U$ a trajectory such as $\gamma \equiv x$ has $\{t > 0 : \gamma(t) \in \partial U\} = (0, \infty)$ which has no minimum (its infimum is $0$, not attained in $(0, \infty)$). Restricting the formula to $x \in U$ guarantees that whenever `{t > 0 : γ t ∈ frontier U}` is nonempty, continuity of $\gamma$, closedness of `frontier U`, and openness of $U$ ($\gamma(0) = x \in U$) ensure $\tau = \mathrm{sInf}\ \{t > 0 : \gamma(t) \in \partial U\} > 0$ is genuinely attained (`γ τ ∈ frontier U`). Furthermore, since $u \in C(\overline{U})$ and $\overline{U}$ is the closure of $U$, knowing $u(x)$ on all of $U$ uniquely determines $u$ on $\overline{U}$.
- **Two cases of the cost set:**
  - Case 1 (`{t > 0 ∧ γ t ∈ frontier U}.Nonempty`): `IntervalIntegrable` discounted Lagrangian on `[0, τ]`, plus `exp(-τ) * g(γ(τ))` at the genuine exit point `γ(τ) ∈ frontier U` where `hg` guarantees continuity.
  - Case 2 (`{t > 0 ∧ γ t ∈ frontier U} = ∅`): `IntegrableOn` on `[0, ∞)` and cost $\int_0^\infty e^{-s} L(\gamma(s), -\gamma'(s))\,ds$, faithfully realizing Tran's convention $\tau_x = \infty$ and $e^{-\tau_x} g(\gamma(\tau_x)) = 0$. Note the constant path $\gamma \equiv x \in U$ always falls in Case 2 with finite integral $L(x, 0)$, so the set is always nonempty.
- **No junk values:** `hH_sup` and compact `closure U` ensure `L(x, v)` is finite and bounded below on $\overline{U} \times \mathbb{R}^n$; explicit `IntervalIntegrable` / `IntegrableOn` exclude only $+\infty$-action paths; `deriv γ s` is genuine a.e. by local AC; `IsGLB` avoids `Real.sInf` junk values.

No existential numerical constants appear in the conclusion.

## Mathematical truth, uniqueness verification, edge cases, and vacuity

- **Existence of a continuous Dirichlet solution:** By `hH_sup`, `L` is bounded below and bounded on compact subsets of $\overline{U} \times \mathbb{R}^n$, and smooth boundary $\partial U$ allows any two nearby points $x, y \in \overline{U}$ to be connected by a short path in $\overline{U}$ whose length is $O(\|x - y\|)$ with bounded velocity; hence the exit-time value function $w(x)$ extends continuously (in fact Lipschitz, when $g$ is extended/approximated, or uniformly continuously by barrier/reachability estimates for general $g \in C(\partial U)$) to $\overline{U}$, satisfies DPP up to $\tau$, and solves the Dirichlet viscosity problem in the sense of Definition E.1 (`w ≤ g` on $\partial U$ from instant exit paths; where $w(x_0) < g(x_0)$ on $\partial U$, uniform continuity/superlinearity bounds exit times away from $0$ for near-optimal curves, giving the supersolution inequality in $H + u \ge 0$).
- **Uniqueness among continuous Dirichlet viscosity solutions:** Every continuous subsolution `u₁` of $u + H(x, Du) \le 0$ in $U$ satisfies `‖p‖ ≤ R` for superdifferentials in $U$, so by `hρ_grad` (connectedness of smooth boundary cones), `u₁` is Lipschitz on $\overline{U}$. If two continuous Dirichlet solutions `u₁, u₂` satisfied $\max_{\overline{U}} (u_1 - u_2) > 0$, interior maxima are ruled out by standard doubling, while at a boundary maximum $x_0 \in \partial U$ either $u_1(x_0) > g(x_0)$ (so Definition E.1 forces $u_1 + H(x_0, D\varphi) \le 0$ for $u_1$ at $\partial U$, and an inward shift along $-\nabla\rho(x_0)$ pushes the $u_2$-variable $y_\varepsilon$ into $U$, where $u_2$ is both continuous and Lipschitz) or $u_2(x_0) < g(x_0)$ (so Definition E.1 forces $u_2 + H(x_0, D\varphi) \ge 0$ for $u_2$ at $\partial U$, and the inward shift pushes the $u_1$-variable $x_\varepsilon$ into $U$, using Lipschitzness of $u_1$). Thus inward-shifted variable doubling gives $u_1 \le u_2$ on $\overline{U}$, and symmetry gives $u_1 = u_2 = w$.
- **Edge cases (`U` disconnected, `n = 0`):** Disconnected `U` decouples cleanly across its finitely many components (`hρ_grad`); for $n = 0$, $U = \{0\}$, `frontier U = ∅`, `hg` holds trivially, Case 1 never applies, and Case 2 gives $u(0) = -H(0, 0)$.
- **Non-vacuity:** Witnessed by $U = B(0, 1)$, $\rho(x) = \|x\|^2 - 1$, $H(x, p) = \|p\|^2/2 - 1$, $g \equiv 0$, where the exit path at unit speed reaches $\partial U$ in time $d = 1 - \|x\|$ with strictly lower cost $\frac{3}{2}(1 - e^{-d}) < 1$ near $\partial U$.
- **Note consistency:** `vault/PDEBase/HamiltonJacobi/Dirichlet-Representation-Formula.md` prose, metadata, and `## Fidelity` accurately match the Lean signature and Theorem E.5.

Verdict: PASS

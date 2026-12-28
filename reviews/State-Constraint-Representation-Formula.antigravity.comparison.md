# Fidelity audit: `State-Constraint-Representation-Formula`

- **Note:** `vault/PDEBase/HamiltonJacobi/State-Constraint-Representation-Formula.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.stateConstraint_isGLB_discountedAction`
- **Challenge module:** `Challenges/PDEBase/HamiltonJacobi/BoundaryRepresentation.lean` (lines 41–64)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix E, Theorem E.3 (`thm:HJ-state-constraint`, `literature/books/Tran2021/appendix-boundary-value.tex`, lines 133–148), with standing domain assumption at line 22, Definition E.1 at lines 35–58, and the state-constraint problem (E.3) at lines 74–88.

## Source statement

Under Appendix E's standing assumption (`appendix-boundary-value.tex`, line 22) that $U \subset \mathbb{R}^n$ is an open, bounded domain with smooth boundary, Theorem E.3 assumes:
$$F(x, z, p) = z + H(x, p) \qquad \text{for all } (x, z, p) \in \overline{U} \times \mathbb{R} \times \mathbb{R}^n,$$
where $H \in C^1(\overline{U} \times \mathbb{R}^n)$ satisfies that $p \mapsto H(x, p)$ is convex for every $x \in \overline{U}$, and
$$\lim_{|p| \to \infty} \left( \min_{x \in \overline{U}} \frac{H(x, p)}{|p|} \right) = +\infty,$$
with $L$ the Legendre transform of $H$. Then the unique viscosity solution $u$ to the state-constraint problem $u + H(x, Du) \le 0$ in $U$, $u + H(x, Du) \ge 0$ on $\overline{U}$ has the representation formula
$$u(x) = \inf \Bigl\{ \int_0^\infty e^{-s} L\bigl(\gamma(s), -\gamma'(s)\bigr)\,ds : \gamma(0) = x,\; \gamma([0, \infty)) \subset \overline{U},\; \gamma \in \mathrm{AC}([0, \infty), \mathbb{R}^n) \Bigr\}.$$

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of the ambient space $\mathbb{R}^n$ (`appendix-boundary-value.tex`, line 22). |
| `{U : Set (EuclideanSpace ℝ (Fin n))}` | `source` | Domain $U \subset \mathbb{R}^n$ (`appendix-boundary-value.tex`, line 22). |
| `hU_ne : U.Nonempty` | `standing` | "Domain" implies $U$ is nonempty (`appendix-boundary-value.tex`, line 22). |
| `hU_bdd : Bornology.IsBounded U` | `standing` | "Bounded domain" (`appendix-boundary-value.tex`, line 22). |
| `{ρ : EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Smooth defining function representing an open set with smooth boundary (`appendix-boundary-value.tex`, line 22). |
| `hρ : ContDiff ℝ (⊤ : ℕ∞) ρ` | `standing` | $C^\infty$ regularity of the defining function $\rho$ (`appendix-boundary-value.tex`, line 22). |
| `hUρ : U = {x ∈ ℝⁿ with ρ x < 0}` | `standing` | Encodes $U$ as the open sublevel set $\{x : \rho(x) < 0\}$ (`appendix-boundary-value.tex`, line 22). |
| `hρ_grad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0` | `standing` | Regular-value condition on $\{\rho = 0\}$ ensuring $\overline{U} = \{\rho \le 0\}$, $\partial U = \{\rho = 0\}$ is a smooth compact hypersurface with inward normal $-\nabla\rho / \|\nabla\rho\|$, and $U$ is open with smooth boundary (`appendix-boundary-value.tex`, line 22). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H(x, p)$ (`appendix-boundary-value.tex`, lines 136–138). |
| `hH : ContDiffOn ℝ 1 (fun z => H z.1 z.2) (closure U ×ˢ univ)` | `source` | $H \in C^1(\overline{U} \times \mathbb{R}^n)$ (`appendix-boundary-value.tex`, line 138; `closure U ×ˢ univ` has unique derivatives because $U$ is open with smooth boundary so `closure U = closure (interior (closure U))`). |
| `hH_conv : ∀ x ∈ closure U, ConvexOn ℝ Set.univ (H x)` | `source` | Convexity of $p \mapsto H(x, p)$ for every $x \in \overline{U}$ (`appendix-boundary-value.tex`, line 138). |
| `hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p` | `source` | Division-free equivalent of $\lim_{\|p\| \to \infty} \min_{x \in \overline{U}} H(x, p)/\|p\| = +\infty$ (`appendix-boundary-value.tex`, line 140). |

## Conclusion audit

The Lean conclusion is a two-part conjunction matching "the unique viscosity solution $u$ ... has the representation formula":
1. **Existence:** `∃ u, ContinuousOn u (closure U) ∧ IsStateConstraintViscositySolution U (fun x z p => z + H x p) u`, requiring continuity on $\overline{U}$ as specified in Definition E.1 (`appendix-boundary-value.tex`, line 35).
2. **Formula for every continuous solution (implying uniqueness):** for any $u$ satisfying `ContinuousOn u (closure U)` and `IsStateConstraintViscositySolution U (fun x z p => z + H x p) u`, and every $x \in \mathrm{closure}\ U$, `IsGLB {A : ...} (u x)`.

Detailed check of the admissible set and junk-value avoidance:
- Admissible paths $\gamma : [0, \infty) \to \mathbb{R}^n$ satisfy $\gamma(0) = x$, $\gamma(s) \in \overline{U}$ for all $s \ge 0$, and `∀ T > 0, AbsolutelyContinuousOnInterval γ 0 T`, matching $\mathrm{AC}([0, \infty), \mathbb{R}^n)$ with $\gamma([0, \infty)) \subset \overline{U}$.
- The discounted action integrand $s \mapsto e^{-s} L(\gamma(s), -\gamma'(s))$ uses `lagrangianOfHamiltonian H (γ s) (-deriv γ s)`:
  - By uniform superlinearity `hH_sup` and compactness of `closure U`, $L(x, v) = \sup_p (\langle p, v \rangle - H(x, p)) \in \mathbb{R}$ is finite and bounded below (`L(x, v) ≥ -sup_{closure U} H(·, 0)`) on $\overline{U} \times \mathbb{R}^n$, so `.toReal` in `lagrangianOfHamiltonian` never hits a junk value along admissible trajectories.
  - Because `γ` is locally absolutely continuous, `deriv γ s` exists almost everywhere and is genuine almost everywhere on `[0, ∞)`.
  - Explicit `IntegrableOn ... (Ici 0)` excludes only trajectories whose discounted integral is $+\infty$ (preventing Lean's `∫ = 0` fallback on non-integrable functions), while the constant trajectory $\gamma(s) \equiv x$ always belongs to the set with finite action $L(x, 0)$ since $L(\cdot, 0)$ is bounded on compact $\overline{U}$.
  - The sign `-deriv γ s` matches $L(\gamma(s), -\gamma'(s))$ in `appendix-boundary-value.tex`, line 145 (verified via straight-line subsolution test $\gamma(s) = x_0 - s v$ in the dynamic programming principle and Example E.2 $u(x) = e^{x-1}$).
  - `IsGLB` avoids `Real.sInf` empty-set/unboundedness junk values.

No existential numerical constants appear in the conclusion.

## Mathematical truth, edge cases, and vacuity

- **Disconnected open sets (`U` not assumed connected):** Even without `IsConnected U`, `hρ_grad` implies that `closure U` is a finite disjoint union of separated compact connected $C^\infty$ manifolds with boundary (since boundary components and connected components are bounded away from each other positively). Every continuous trajectory $\gamma$ stays in a single component of $\overline{U}$, and the PDE conditions in `U` and on `closure U` decouple across components, so existence, uniqueness, and the representation formula hold unchanged.
- **Boundary regularity sufficiency for Soner's comparison principle:** With $U = \{\rho < 0\}$, $D\rho \ne 0$ on $\{\rho = 0\}$, compactness of $\overline{U}$, and $H$ $C^1$ convex uniformly superlinear on $\overline{U} \times \mathbb{R}^n$, every continuous subsolution on $U$ is globally Lipschitz on $\overline{U}$ by uniform coercivity/superlinearity and smoothness of $\partial U$, and the inward vector field $-\nabla\rho$ pushes variable-doubling maxima strictly into $U$, ensuring uniqueness and matching the dynamic programming value function.
- **Edge case ($n = 0$):** $\mathbb{R}^0 = \{0\}$, $U = \overline{U} = \{0\}$, $\partial U = \emptyset$, `hρ_grad` holds vacuously, `hH_sup` holds vacuously (`R = 1` works for every $K$), and the unique solution $u(0) = -H(0, 0) = L(0, 0) = \int_0^\infty e^{-s} L(0, 0)\,ds$ satisfies `IsGLB {L 0 0} (u 0)`.
- **Non-vacuity:** Witnessed by $U = B(0, 1)$, $\rho(x) = \|x\|^2 - 1$, $H(x, p) = \|p\|^2/2 - 1$, where $L(x, v) = \|v\|^2/2 + 1$ and $u \equiv 1$ is the unique state-constraint solution.
- **Note consistency:** `vault/PDEBase/HamiltonJacobi/State-Constraint-Representation-Formula.md` matches the Lean signature and Theorem E.3 accurately (minor non-blocking note: `## Fidelity` line 45 cites line 21 of `appendix-boundary-value.tex`, which sits at line 22).

Verdict: PASS

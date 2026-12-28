# Hamilton–Jacobi Equations and Viscosity Solutions Plan (`HJ-PLAN`)

This document plans the formalization of Hamilton–Jacobi equations, optimal control value functions, semiconcavity, and viscosity solutions in `Lean4MFG`, mapping each result to its chapter in `book/structure.toml` and identifying what the target papers and textbook chapters actually require.

---

## 1. What the Papers and Books Need (with Source Line Citations)

### 1.1 Summary: Which Parts Need Viscosity Solutions and Which Do Not

A central structural finding across the repository's paper corpus is that **none of the active Sobolev/$BV$ weak-solution papers (`GomesUcer2026`, `FerreiraGomesUcer2025`, `GomesRicciardi2026`) and none of the pre-limit a priori estimates in the parabolic smoothing papers (`GomesPimentelSanchezMorgado2015`, `GomesPimentelSanchezMorgado2016`) require Crandall–Lions viscosity solutions**:

| Source | Uses Viscosity Solutions? | What Hamilton–Jacobi Machinery It Actually Uses |
|---|---|---|
| `GomesUcer2026` (`literature/papers/GomesUcer2026/main.tex`) | **No** | Distributional/pointwise-a.e. Sobolev and $BV$ HJ subsolutions ($\mathcal{U}_m^p$, $\widetilde{\mathcal{U}}_m^p$, $\mathcal{U}_m^{BV}$, $\widetilde{\mathcal{U}}_m^{BV}$), Sobolev negative-part testing (`prop:uepsi-lower-bound-A`), forward two-scale anisotropic cylinder convolution (`lem:hjb-limsup`, `prop:hjb-limsup-no-shift`), $BV$ subsolution comparison (`lem:hjb-sub-under-value`), and Volpert's $BV$ chain rule for pointwise maxima (`max-of-subsolutions`). |
| `GomesPimentelSanchezMorgado2016` (`super-April2015.tex`) & `GomesPimentelSanchezMorgado2015` (`cpde_final.tex`) | **No** for all pre-limit estimates; **optional** only at final limit passage | Pre-limit chain operates on smooth $(u^\epsilon, m^\epsilon)$ on $\mathbb{T}^d \times [0,T]$: Lax–Hopf duality (`plb`), classical parabolic comparison (`plest`), Bochner trace identity (`elsoe1`, `mhjr`), heat-kernel $L^\infty$ bound (`imphc0`), and Evans's nonlinear adjoint method for Lipschitz bounds (`uReg1`, `teo:sec12`). Viscosity stability is invoked only in `cpde_final.tex:2995–3003` and `super-April2015.tex:1410–1423` to identify the uniform limit before parabolic bootstrap (bypassable if pre-limit $C^{2,1}$ / Duhamel bounds are carried through the limit). |
| `FerreiraGomesUcer2025` (`examples/FerreiraGomesUcer2025/`) | **No** | Legendre–Fenchel duality (`PaperHJB.lean:88–186`), infimal convolution (`inf_convolution`), and monotonicity defects (`PaperMonotone.lean`). |
| `GomesRicciardi2026` (`literature/papers/GomesRicciardi2026/final_version.tex`) | **No** | $BV(\mathbb{T}^d)$ mollification of stationary HJ subsolutions (`lem:regularization`) and one-sided temporal Hölder / characteristic action estimates for distributional HJ subsolutions (`lem:holder`). |
| `Evans2010` §3.3 (`evansPartialDifferentialEquations2010`, pp. 115–135) | **No** | Method of characteristics (§3.2), Legendre transform (§3.3.1), Hopf–Lax formula, dynamic programming semigroup, Lipschitz bounds (§3.3.2), semiconcavity, and uniqueness of Lipschitz semiconcave weak solutions via $C^2$ approximation and the adjoint transport PDE (§3.3.3). |
| `Evans2010` Ch. 10 (pp. 579–607) & `GomesPimentelVoskanyan2016` Ch. 3 (pp. 19–34) | **Yes** | Viscosity sub/supersolutions via $C^1$/$C^2$ test functions, vanishing viscosity consistency, stability under uniform limits, doubling-of-variables comparison on $[0,T]\times\mathbb{R}^d$ and $\mathbb{T}^d\times[0,T]$, and dynamic programming characterizing the value function as the unique viscosity solution. |

---

### 1.2 Detailed Paper-by-Paper and Book-by-Book Citations

#### A. `GomesUcer2026` (`literature/papers/GomesUcer2026/main.tex`)
- **Hamiltonian convexity, superlinear growth, and two-sided Young / deviation bounds**:
  - Standing Assumptions 1–9 (`main.tex:153–179`), convex conjugate $H = L^*$ (`main.tex:513–574`), superlinear growth and Legendre–Fenchel duality (`prop:H.properties`, `main.tex:575–627`), two-sided power bounds (`lem:H-and-L-Young-Bounds`, `main.tex:634–665`), and the localized gradient-continuity bound controlled by the Fenchel defect (`lem:deviation-bound`, `main.tex:671–731`):
    $$|H(x,p) - H(x,q)| \le C\bigl(1 + |q|^{p-1} + (L(x,v) + H(x,p) - p\cdot v)^{(p-1)/p}\bigr)|p-q|.$$
- **Sobolev and $BV$ Hamilton–Jacobi subsolution classes** (`def:u-classes-at-given-m`, `main.tex:956–1000`):
  - $\mathcal{U}_m^p$: $u \in L^p((0,T); W^{1,p}(\mathbb{T}^d))$ satisfying distributional subsolution inequality against $m \in \mathcal{M}_1^r$ (`eq:weak-ineq-against-m`, lines 960–964).
  - $\widetilde{\mathcal{U}}_m^p$: $u \in L^p((0,T); W^{1,p}(\mathbb{T}^d))$ with $\partial_t u \in \mathcal{M}(\mathbb{T}^d \times (0,T))$ and trace $u(\cdot,T)$ satisfying $-\partial_t u + H(x, Du) \le f(x,m)$ in $\mathcal{M}$ and $u(x,T) \le u_T(x)$ (`eq:strong-hjb`, lines 969–972).
  - $\mathcal{U}_m^{BV}$ and $\widetilde{\mathcal{U}}_m^{BV}$ (`main.tex:980–999`): $u \in BV(\mathbb{T}^d \times (0,T))$ with $D_x u \in L^p$ (no $D_x^s u$), where the singular time derivative $(\partial_t u)^s \ge 0$ is dropped in the pointwise a.e. inequality $-(\partial_t u)^{ac} + H(x, D_x u) \le f(x,m)$.
- **Regularized HJB lower comparison (`prop:uepsi-lower-bound-A`, `main.tex:1711–1806`)**:
  - Tests the regularized parabolic HJB equation against $-((u + \lambda(T-t) - \bar{u})^-)^{p-1}$ in Sobolev space to bound $u^\epsilon$ from below by a smooth subsolution $\bar{u}$. Uses no viscosity theory.
- **Forward two-scale anisotropic mollification and limsup HJB inequality (`lem:hjb-limsup`, `main.tex:2299–2565`; `prop:hjb-limsup-no-shift`, `main.tex:3450–3728`)**:
  - Convolves a subsolution $\upsilon \in \mathcal{U}_m^p$ or $\mathcal{U}_m^{BV}$ with a forward temporal kernel $\tilde{\eta}_{\epsilon^2}$ ($\operatorname{supp} \tilde{\eta} \subset (-1,0)$) and spatial kernel $\hat{\eta}_\epsilon$ (`eq:upsilon-mollified`, lines 2302–2311).
  - Uses the two-scale cylinder maximal inequality (`lem:HL-max-analogue-weak-1-1`, lines 1252–1285) and adapted Lebesgue point convergence (`lem:mollification-convergence-with-adapted.Lebesgue`, lines 1287–1321).
  - Drops the non-negative terminal measure jump $(u(\cdot,T) - \upsilon(\cdot,T^-))\tilde{\eta}_{\epsilon^2}(t-T) \ge 0$ (`upsilon_t.singular.removed`, lines 2391–2393), applies Jensen's inequality to $p \mapsto H(y,p)$ (`hjb-upsilon_n.cxty.upper-bound`, lines 2395–2405), and controls the spatial translation error $H(y, D\upsilon) - H(x, D\upsilon)$ via `lem:deviation-bound` and Vitali convergence (`main.tex:2447–2560`).
- **Maximal $BV$ subsolution and Volpert chain rule (`maximal-u-exists`, `main.tex:2866–3879`)**:
  - Comparison of $BV$ subsolutions against optimal control trajectories (`lem:hjb-sub-under-value`, lines 3113–3154).
  - Closure of $\widetilde{\mathcal{U}}_m^{BV}$ under pointwise maximum $\max(\upsilon_1, \upsilon_2)$ (`max-of-subsolutions`, lines 3204–3339) using Volpert's $BV$ chain rule (`lem:bv-chain`, lines 1373–1400).
  - Extraction of the least upper bound $u \in \mathcal{U}_m^{BV}$ via countable dense supremum in $L^1$ (`lub-lemma`, lines 2941–3028; `Step 4`, lines 3341–3448).

#### B. `GomesPimentelSanchezMorgado2016` (`super-April2015.tex`) and `GomesPimentelSanchezMorgado2015` (`cpde_final.tex`)
- **Lax–Hopf control representation and polynomial lower bound (`plb`)**:
  - `cpde_final.tex:504–572` (Proposition 4.1 `plb`), cited in `super-April2015.tex:540–550` (`plb`): represents the inviscid limit via the control functional $\int_t^T (L(x(s),\dot{x}(s)) + g(m(x(s),s)))\,ds + u_T(x(T))$ and compares with the constant trajectory $\dot{x} \equiv 0$.
- **Classical parabolic maximum principle lower bound (`plest`)**:
  - `cpde_final.tex:666–676` (Corollary 5.2 `plest`), cited in `super-April2015.tex:561–565`: for smooth solutions of the viscous HJB equation $-u_t + H(x, Du) = \Delta u + g(m)$, constructs the affine-in-time barrier $\underline{u}(x,t) := -\inf u_T - \hat{C}(T-t)$ (whose spatial gradient and Laplacian vanish identically) and applies the classical parabolic comparison principle on $\mathbb{T}^d \times [0,T]$ to conclude $u \ge \underline{u}$.
- **Bochner identity for second-order HJB (`elsoe1`, `mhjr`)**:
  - `cpde_final.tex:718–754` (Lemma 5.3 `elsoe1`, Corollary 5.4 `mhjr`): applies $\Delta$ to the HJB equation and uses $\operatorname{Tr}((D^2_{pp}H\, D^2 u)^2) \ge \frac{1}{d}(\operatorname{Tr}(D^2_{pp}H\, D^2 u))^2$.
- **Heat-kernel $L^\infty$ bound for $u^\epsilon$ (`imphc0`)**:
  - `cpde_final.tex:1376–1449` and `super-April2015.tex:897–920` (Proposition `imphc0`): Duhamel representation with the periodic heat kernel $\Psi(x,t)$, nonnegativity $H \ge 0$, and Hölder's inequality against space-time $L^r$ bounds on $g(m)$.
- **Nonlinear adjoint method for the spatial Lipschitz bound (`uReg1`, `teo:sec12`)**:
  - `super-April2015.tex:924–1407` (Section 10, Proposition `p9.1`, Lemmas `lem1`–`p9.5`, Proposition `pram1`, Theorem `teo:sec12`) and `cpde_final.tex:2434–2960` (Section 9, Theorem `uReg1`): differentiates $-u_t + H(x,Du) = \Delta u + g(m)$ in direction $\xi \in \mathbb{R}^d$ ($|\xi|=1$) for $v := D_\xi u$, pairs with the terminal-boundary adjoint Fokker–Planck equation $\rho_t - \Delta \rho + \operatorname{div}(D_p H(x,Du)\rho) = 0$ with $\rho(\cdot,\tau) = \delta_{x_0}$ (introduced in `Evans2010Adjoint`, pp. 1053–1056, Theorems 2.1–2.2), and bounds $\|Du(\cdot,\tau)\|_{L^\infty(\mathbb{T}^d)}$ uniformly in $t \in [0,T]$.
- **Where viscosity solutions appear (`cpde_final.tex:2995–3003`, `super-April2015.tex:1410–1423`)**:
  - Used only to say that the uniform Arzelà–Ascoli limit $u$ of $u^\epsilon$ is a viscosity solution of the terminal-value HJB equation before bootstrapping regularity from $m \in C^{0,\alpha}$ via linear parabolic theory.

#### C. `FerreiraGomesUcer2025` and `GomesRicciardi2026`
- `FerreiraGomesUcer2025` (`examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/PaperHJB.lean`): defines `legendre_fenchel` (`line 91`) and `inf_convolution` (`line 194`) on $\mathbb{T}^d$ and proves Fenchel–Young and coercivity lemmas.
- `GomesRicciardi2026` (`literature/papers/GomesRicciardi2026/final_version.tex`):
  - `lem:regularization` (`lines 1345–1388`): spatial convolution of a stationary $BV(\mathbb{T}^d)$ subsolution of $-\sigma \Delta u + H(x, \nabla u) \le F(x) + \bar{H}$ yields smooth approximate subsolutions via Jensen's inequality and commutator estimates.
  - `lem:holder` (`lines 1676–1735`): integrates a smooth subsolution along a constant-velocity curve $\gamma(s) = x_0 + \frac{y_0 - x_0}{|y_0 - x_0|^{1-\alpha}}(s - t_1)$ using Fenchel–Young $D_x u^\epsilon \cdot \dot{\gamma} \le H(\gamma, D_x u^\epsilon) + L(\gamma, \dot{\gamma})$ to get a one-sided Hölder bound $u^\epsilon(t_2, y_0) - u^\epsilon(t_1, x_0) \le C|t_2 - t_1|^\beta$.

#### D. `Evans2010` (`evansPartialDifferentialEquations2010`) and `GomesPimentelVoskanyan2016`
- **`Evans2010` Section 3.3 (pp. 115–135, PDF pp. 131–151)**:
  - §3.3.1 Theorem 1 (p. 116), Theorem 2 (p. 119, Convex duality $H^* = L$), Theorem 3 (p. 121, Euler–Lagrange → Hamilton's ODEs).
  - §3.3.2 Theorem 4 (p. 123, Hopf–Lax formula $u(x,t) = \min_{y \in \mathbb{R}^n}\{t L(\frac{x-y}{t}) + g(y)\}$), Lemma 1 (p. 124, dynamic programming semigroup), Lemma 2 (p. 126, Lipschitz continuity in $(x,t)$ and initial trace), Theorem 5 (p. 127, differentiability at $(x,t)$ implies $u_t + H(Du) = 0$), Theorem 6 (p. 128, Rademacher a.e. solution + initial trace).
  - §3.3.3 Lemma 3 (p. 129, semiconcavity inherited from $g$), Lemma 4 (p. 130, $1/(\theta t)$ semiconcavity from $\theta$-uniformly convex $H$), Theorem 7 (p. 131, uniqueness of Lipschitz semiconcave weak solutions via mollification and adjoint transport equation), Theorem 8 (p. 134, Hopf–Lax gives the unique weak solution).
- **`Evans2010` Chapter 10 (pp. 579–607, PDF pp. 590–618)**:
  - §10.1.1 Definition of viscosity subsolution, supersolution, and solution via $C^2$ (for viscous) and $C^1$ (for first-order) touching test functions $\varphi$ (pp. 582–583).
  - §10.1.2 Lemma (p. 584, touching by a $C^1$ function in a ball $B(z_0,r)$) and Theorem 1 (p. 585, consistency / vanishing viscosity limit $u^\epsilon \to u$).
  - §10.2 Lemma (p. 586, extrema on $[0,T) \times \mathbb{R}^n$ reduced to interior $(0,T) \times \mathbb{R}^n$ via $-\gamma/(T-t)$) and Theorem 1 (p. 587, comparison and uniqueness via doubling of variables $\Phi(x,y,t,s) = u(x,t) - v(y,s) - \frac{\lambda}{2}|x-y|^2 - \frac{\lambda}{2}|t-s|^2 - \epsilon(|x|^2 + |y|^2)$).
  - §10.3.2 Theorem 1 (p. 592, dynamic programming optimality), §10.3.3 Lemma (p. 594, Lipschitz regularity of the value function) and Theorem 2 (p. 596, value function is the unique viscosity solution of the terminal-value HJB equation), §10.3.4 Theorem 3 (p. 601, Hopf–Lax is the unique viscosity solution).
  - §10.4 Problem 2 (p. 603, stability of viscosity solutions under local uniform convergence).
- **`GomesPimentelVoskanyan2016` Chapter 3 (pp. 19–34) & Chapter 6 (pp. 67–88)**:
  - Ch. 3: Verification theorem (Theorem 3.1, p. 20), Pontryagin Maximum Principle (Theorem 3.2, p. 22), Hopf–Cole transformation (Proposition 3.5, p. 24), Lax–Hopf formula (Proposition 3.6 & Lemma 3.1, p. 25), semiconcavity and directional derivatives (Propositions 3.7–3.8, Lemmas 3.2–3.5, Corollaries 3.1–3.2, pp. 26–28), viscosity solutions and periodic comparison on $\mathbb{T}^d \times [0,T]$ (Definitions 3.1–3.2, Proposition 3.9, Lemmas 3.6–3.7, Theorem 3.3, pp. 29–32), dynamic programming and viscosity HJB (Proposition 3.10, Theorem 3.4, pp. 33–34).
  - Ch. 6: Stationary ergodic HJB $-\Delta u + H(x, Du) = \bar{H} + V(x)$ on $\mathbb{T}^d$, cell problem, and discount vanishing limit $\alpha u^\alpha \to -\bar{H}$.

---

## 2. What Mathlib, `lean/`, and Read-Only Siblings Already Have

### 2.1 Mathlib
- **Local extrema and first/second derivative tests**:
  - `IsLocalMax`, `IsLocalMin`, `IsLocalExtr`, `IsMaxOn`, `IsMinOn` (`Mathlib.Order.Filter.Extr`).
  - `IsLocalExtr.fderiv_eq_zero`, `IsLocalMax.fderiv_eq_zero`, `IsLocalMin.fderiv_eq_zero`, `IsMaxOn.fderivWithin_eq_zero` (`Mathlib.Analysis.Calculus.LocalExtr.Basic`).
  - `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn` (`Mathlib.Topology.Order.Extr`).
  - `Bornology.cobounded` (`Mathlib.Topology.Bornology.Basic`) for coercivity filters $L(v)/\|v\| \to +\infty$.
- **Convexity and Lipschitz continuity**:
  - `ConvexOn`, `StrictConvexOn`, `StrongConvexOn`, `UniformConvexOn` (`Mathlib.Analysis.Convex.Function`, `Mathlib.Analysis.Convex.Strong`).
  - `LipschitzWith`, `LipschitzOnWith` (`Mathlib.Topology.MetricSpace.Lipschitz`).
  - `Rademacher` is **not** yet in Mathlib for general maps $\mathbb{R}^d \to \mathbb{R}$, which makes Evans §3.3.2 Theorem 5 (stated at points of differentiability) immediately formalizable while Theorem 6 (a.e. differentiability via Rademacher) depends on GMT/Rademacher infrastructure.

### 2.2 This Repository (`lean/` and `examples/`)
- **Convex duality and Legendre–Fenchel conjugates**:
  - `lean/AnalysisBase/Spec/Convex/Basic.lean`: `fenchelConjugate`, `fenchelBiconjugate`, `SubdifferentialAt`, `NormalConeAt`, `StrongConvexOn`.
  - `lean/AnalysisBase/Convex/Duality.lean`: `fenchel_young_ineq`, `fenchel_young_eq_iff`, `fenchelBiconjugate_le`, `fenchel_moreau`, `subdifferential_duality`, `stronglyConvex_conjugate_smooth` (1,636 lines of checked convex duality on Banach/Hilbert spaces).
  - `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/PaperHJB.lean`: concrete periodic/Euclidean `legendre_fenchel` (`line 91`), `inf_convolution` (`line 194`), `fenchel_young_ineq` (`line 125`), and `legendre_fenchel_Superlinear_coercive` (`line 138`).
- **Periodic and cylinder domains and Sobolev spaces**:
  - `lean/AnalysisBase/Domains/TorusModel.lean`: `TorusPoint d`, `UnitCube d`, `IsPeriodic`, `periodicLift`, `exists_unitCube_rep`, integration and translation invariance on $\mathbb{T}^d$.
  - `lean/AnalysisBase/Sobolev/Torus.lean` and `lean/AnalysisBase/Sobolev/Cylinder.lean`: periodic and space-time cylinder Sobolev spaces, weak derivatives, and integration by parts.
- **Classical maximum principles**:
  - `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean`: `classical_weak_maximum_principle` and `comparison_principle` (`lines 195–318`), using the interior quadratic perturbation $u_\varepsilon(x) = u(x) + \varepsilon \|x - x_0\|^2$ (`perturbQuad`, `line 71`), `fderiv_eq_zero_at_interior_max` (`line 145`), and `second_deriv_nonpos_at_interior_max` (`line 158`). This quadratic perturbation and second-derivative test pattern directly adapts to parabolic and viscosity comparison on $\mathbb{T}^d \times [0,T]$.

### 2.3 Read-Only Siblings (`TauCeti`, `EllipticPDE`, `vendor/`)
- `EllipticPDE`: classical elliptic maximum principle (already ported in `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean`); no Hamilton–Jacobi or viscosity modules.
- `TauCeti` and `vendor/`: measure-theoretic, $L^p$, and functional analysis infrastructure; no Hamilton–Jacobi or viscosity modules.

---

## 3. Proposed First Useful Group of Lean 4 Statements (Compiled with `sorry`)

The statements below have been verified to elaborate and compile cleanly with `sorry` (`lake env lean`, exit code 0).

- **Group 1 (6 theorems)** and **Group 2 (2 theorems)** use **only existing Mathlib and `AnalysisBase.Domains.IsPeriodic` definitions**—no new `Spec/` or `Interface/` definitions are needed.
- **Group 3 (3 proposed definitions + 1 theorem)** introduces the candidate definitions `IsViscositySubsolution`, `IsViscositySupersolution`, and `IsViscositySolution` for `PDEBase/HamiltonJacobi`; these definitions are marked for **owner approval** before any challenge or `Spec/` file is created.

```lean
import Mathlib
import AnalysisBase.Domains.TorusModel

open Set Filter Topology InnerProductSpace Metric
open scoped RealInnerProductSpace BigOperators ContDiff

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Group 1: Hopf–Lax Formula, Dynamic Programming, Lipschitz Continuity, and Semiconcavity -/

/-- **Evans, §3.3.2, Theorem 4** (`Hopf-Lax-Action-Variational-Identity`).
For a convex coercive Lagrangian `L : EuclideanSpace ℝ (Fin d) → ℝ` and a Lipschitz initial
function `g : EuclideanSpace ℝ (Fin d) → ℝ`, the minimum of the action functional
`∫ s in (0 : ℝ)..t, L (fderiv ℝ w s 1) + g (w 0)` over `C¹` curves `w : ℝ → EuclideanSpace ℝ (Fin d)`
with `w t = x` equals the Hopf–Lax infimum `⨅ y, t * L ((1 / t) • (x - y)) + g y`, and the
infimum over `y` is attained. -/
theorem hopfLax_variational_identity
    {d : ℕ} {L g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_conv : ConvexOn ℝ Set.univ L) (hL_cont : Continuous L)
    (hL_coer : Tendsto (fun v : EuclideanSpace ℝ (Fin d) => L v / ‖v‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop)
    {K : NNReal} (hg : LipschitzWith K g)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    let u := ⨅ y : EuclideanSpace ℝ (Fin d), t * L ((1 / t) • (x - y)) + g y
    (∃ y₀ : EuclideanSpace ℝ (Fin d), t * L ((1 / t) • (x - y₀)) + g y₀ = u) ∧
      (∀ w : ℝ → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ 1 w → w t = x →
        u ≤ (∫ s in (0 : ℝ)..t, L (fderiv ℝ w s 1)) + g (w 0)) ∧
      (∃ w : ℝ → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ 1 w ∧ w t = x ∧
        (∫ s in (0 : ℝ)..t, L (fderiv ℝ w s 1)) + g (w 0) = u) := by
  sorry

/-- **Evans, §3.3.2, Lemma 1** (`Hopf-Lax-Semigroup-Identity`).
The Hopf–Lax formula satisfies the dynamic programming semigroup identity: for `0 < s < t`,
computing `u(x, t)` from `g` agrees with computing the Hopf–Lax evolution over `t - s` starting
from `u(·, s)`. -/
theorem hopfLax_semigroup
    {d : ℕ} {L g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_conv : ConvexOn ℝ Set.univ L) (hL_cont : Continuous L)
    (hL_coer : Tendsto (fun v : EuclideanSpace ℝ (Fin d) => L v / ‖v‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop)
    {K : NNReal} (hg : LipschitzWith K g)
    (x : EuclideanSpace ℝ (Fin d)) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
      fun z τ => ⨅ y : EuclideanSpace ℝ (Fin d), τ * L ((1 / τ) • (z - y)) + g y
    u x t = ⨅ y : EuclideanSpace ℝ (Fin d), (t - s) * L ((1 / (t - s)) • (x - y)) + u y s := by
  sorry

/-- **Evans, §3.3.2, Lemma 2 & Periodic Inheritance** (`Hopf-Lax-Lipschitz-And-Periodic`).
The Hopf–Lax function `u` is Lipschitz continuous in space (with constant `K`) and in time on
`EuclideanSpace ℝ (Fin d) × (0, ∞)`, converges uniformly to `g` as `t → 0⁺`, and preserves
spatial periodicity `AnalysisBase.Domains.IsPeriodic g`. -/
theorem hopfLax_lipschitz_and_periodic
    {d : ℕ} {L g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_conv : ConvexOn ℝ Set.univ L) (hL_cont : Continuous L)
    (hL_coer : Tendsto (fun v : EuclideanSpace ℝ (Fin d) => L v / ‖v‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop)
    {K : NNReal} (hg : LipschitzWith K g) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
      fun x t => ⨅ y : EuclideanSpace ℝ (Fin d), t * L ((1 / t) • (x - y)) + g y
    (∀ {t : ℝ}, 0 < t → ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
      |u x₁ t - u x₂ t| ≤ (K : ℝ) * ‖x₁ - x₂‖) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ {t : ℝ}, 0 < t → |u x t - g x| ≤ C * t) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ {s t : ℝ}, 0 < s → 0 < t →
        |u x t - u x s| ≤ C * |t - s|)) ∧
    (AnalysisBase.Domains.IsPeriodic g →
      ∀ {t : ℝ}, 0 < t → AnalysisBase.Domains.IsPeriodic (fun x => u x t)) := by
  sorry

/-- **Evans, §3.3.2, Theorem 5** (`Hopf-Lax-Solves-HJ-At-Differentiable-Points`).
At any point `(x, t)` with `t > 0` where the Hopf–Lax function `(z, τ) ↦ u z τ` is Fréchet
differentiable, it satisfies the Hamilton–Jacobi equation `∂_t u(x, t) + H(D_x u(x, t)) = 0`,
where `H(p) = ⨆ v, ⟪p, v⟫ - L v` is the Legendre–Fenchel transform of `L`. -/
theorem hopfLax_eq_zero_of_differentiableAt
    {d : ℕ} {L g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_conv : ConvexOn ℝ Set.univ L) (hL_cont : Continuous L)
    (hL_coer : Tendsto (fun v : EuclideanSpace ℝ (Fin d) => L v / ‖v‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop)
    {K : NNReal} (hg : LipschitzWith K g)
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 < t) :
    let u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
      fun p => ⨅ y : EuclideanSpace ℝ (Fin d), p.2 * L ((1 / p.2) • (p.1 - y)) + g y
    let H : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p => ⨆ v : EuclideanSpace ℝ (Fin d), ⟪p, v⟫ - L v
    DifferentiableAt ℝ u (x, t) →
      fderiv ℝ u (x, t) (0, 1) +
        H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          ((fderiv ℝ u (x, t)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ))) = 0 := by
  sorry

/-- **Evans, §3.3.3, Lemma 3** (`Hopf-Lax-Semiconcavity-From-Initial`).
If the initial datum `g` is semiconcave with constant `C` (`g(x + z) - 2 g(x) + g(x - z) ≤ C ‖z‖²`),
then the Hopf–Lax solution `u(·, t)` is semiconcave with the same constant `C` for every `t > 0`. -/
theorem hopfLax_semiconcave_of_initial
    {d : ℕ} {L g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_conv : ConvexOn ℝ Set.univ L) (hL_cont : Continuous L)
    (hL_coer : Tendsto (fun v : EuclideanSpace ℝ (Fin d) => L v / ‖v‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop)
    {K : NNReal} (hg : LipschitzWith K g)
    {C : ℝ} (h_sc : ∀ x z : EuclideanSpace ℝ (Fin d), g (x + z) - 2 * g x + g (x - z) ≤ C * ‖z‖ ^ 2)
    (x z : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
      fun w τ => ⨅ y : EuclideanSpace ℝ (Fin d), τ * L ((1 / τ) • (w - y)) + g y
    u (x + z) t - 2 * u x t + u (x - z) t ≤ C * ‖z‖ ^ 2 := by
  sorry

/-- **Evans, §3.3.3, Lemma 4** (`Hopf-Lax-Semiconcavity-From-Strongly-Convex-Hamiltonian`).
If the Lagrangian `L` satisfies the midpoint strong-smoothness inequality
`(1 / 2) * L v₁ + (1 / 2) * L v₂ ≤ L ((1 / 2) • (v₁ + v₂)) + (1 / (8 * θ)) * ‖v₁ - v₂‖ ^ 2`
(dual to `θ`-strong convexity of `H`), then for every `t > 0` the Hopf–Lax solution satisfies the
regularizing semiconcavity estimate `u(x + z, t) - 2 u(x, t) + u(x - z, t) ≤ (1 / (θ * t)) * ‖z‖²`
without any semiconcavity assumption on `g`. -/
theorem hopfLax_semiconcave_of_stronglyConvex_hamiltonian
    {d : ℕ} {L g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_conv : ConvexOn ℝ Set.univ L) (hL_cont : Continuous L)
    (hL_coer : Tendsto (fun v : EuclideanSpace ℝ (Fin d) => L v / ‖v‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop)
    {K : NNReal} (hg : LipschitzWith K g)
    {θ : ℝ} (hθ : 0 < θ)
    (hL_smooth : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * L v₁ + (1 / 2 : ℝ) * L v₂ ≤
        L ((1 / 2 : ℝ) • (v₁ + v₂)) + (1 / (8 * θ)) * ‖v₁ - v₂‖ ^ 2)
    (x z : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
      fun w τ => ⨅ y : EuclideanSpace ℝ (Fin d), τ * L ((1 / τ) • (w - y)) + g y
    u (x + z) t - 2 * u x t + u (x - z) t ≤ (1 / (θ * t)) * ‖z‖ ^ 2 := by
  sorry

/-! ### Group 2: Classical Comparison on the Periodic Cylinder (First-Order and Viscous HJ) -/

/-- **Classical Comparison for Periodic First-Order Hamilton–Jacobi Sub- and Supersolutions**
(`Periodic-Classical-HJ-Comparison`).
Let `u, v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` be continuous on `[0, T] × ℝ^d`, spatially
periodic (`AnalysisBase.Domains.IsPeriodic`), and differentiable on `[0, T) × ℝ^d`. Suppose `u` is
a classical subsolution and `v` is a classical supersolution of the terminal-value Hamilton–Jacobi
equation `-∂_t w + H(t, x, D_x w) = 0` on `[0, T) × ℝ^d`, i.e.
`-∂_t u(t, x) + H(t, x, D_x u(t, x)) ≤ -∂_t v(t, x) + H(t, x, D_x v(t, x))`
for all `t ∈ [0, T)` and `x ∈ ℝ^d`, with terminal inequality `u(T, x) ≤ v(T, x)`. Then `u ≤ v` on
`[0, T] × ℝ^d`. -/
theorem periodic_classical_hj_comparison
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x)))
    (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (t, x)))
    (hu_diff : ∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ u (t, x))
    (hv_diff : ∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ v (t, x))
    (h_sub_super : ∀ t ∈ Set.Ico 0 T, ∀ x,
      -fderiv ℝ u (t, x) (1, 0) +
        H t x ((fderiv ℝ u (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤
      -fderiv ℝ v (t, x) (1, 0) +
        H t x ((fderiv ℝ v (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))))
    (h_term : ∀ x, u (T, x) ≤ v (T, x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u (t, x) ≤ v (t, x) := by
  sorry

/-- **Classical Comparison for Periodic Viscous Second-Order Hamilton–Jacobi Equations**
(`Periodic-Viscous-HJ-Comparison`, covering `plest` in `GomesPimentelSanchezMorgado2015:666`).
Let `u, v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` be continuous on `[0, T] × ℝ^d`, spatially
periodic, differentiable in time and `C²` in space on `[0, T) × ℝ^d`, with diffusivity `ν ≥ 0`.
If `-∂_t u + H(t, x, D_x u) - ν Δ_x u ≤ -∂_t v + H(t, x, D_x v) - ν Δ_x v` on `[0, T) × ℝ^d` and
`u(T, x) ≤ v(T, x)` for all `x`, then `u(t, x) ≤ v(t, x)` for all `(t, x) ∈ [0, T] × ℝ^d`. -/
theorem periodic_viscous_hj_comparison
    {d : ℕ} {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x)))
    (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (t, x)))
    (hu_tdiff : ∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (fun s => u (s, x)) t)
    (hv_tdiff : ∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (fun s => v (s, x)) t)
    (hu_xC2 : ∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (fun x => u (t, x)))
    (hv_xC2 : ∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (fun x => v (t, x)))
    (h_sub_super : ∀ t ∈ Set.Ico 0 T, ∀ x,
      -deriv (fun s => u (s, x)) t + H t x (fderiv ℝ (fun y => u (t, y)) x) -
        ν * ∑ i : Fin d,
          fderiv ℝ (fderiv ℝ (fun y => u (t, y))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) ≤
      -deriv (fun s => v (s, x)) t + H t x (fderiv ℝ (fun y => v (t, y)) x) -
        ν * ∑ i : Fin d,
          fderiv ℝ (fderiv ℝ (fun y => v (t, y))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
    (h_term : ∀ x, u (T, x) ≤ v (T, x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u (t, x) ≤ v (t, x) := by
  sorry

/-! ### Group 3: Viscosity Solutions, Consistency, Stability, and Comparison (Proposed Definitions) -/

/-- **Proposed definition (requires owner approval): Viscosity subsolution** of the initial-value
Hamilton–Jacobi equation `∂_t u + H(t, x, D_x u) = 0` on `(0, T) × ℝ^d` (Evans §10.1.1 (16),
§10.2 (1), pp. 582–586). -/
def IsViscositySubsolution
    {d : ℕ} (T : ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
    ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ : EuclideanSpace ℝ (Fin d),
      IsLocalMax (fun p => u p - φ p) (t₀, x₀) →
        fderiv ℝ φ (t₀, x₀) (1, 0) +
          H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0

/-- **Proposed definition (requires owner approval): Viscosity supersolution** of the initial-value
Hamilton–Jacobi equation `∂_t u + H(t, x, D_x u) = 0` on `(0, T) × ℝ^d` (Evans §10.1.1 (17),
§10.2 (1), pp. 582–586). -/
def IsViscositySupersolution
    {d : ℕ} (T : ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
    ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ : EuclideanSpace ℝ (Fin d),
      IsLocalMin (fun p => u p - φ p) (t₀, x₀) →
        0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
          H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))

/-- **Proposed definition (requires owner approval): Viscosity solution** on `(0, T) × ℝ^d`. -/
def IsViscositySolution
    {d : ℕ} (T : ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsViscositySubsolution T H u ∧ IsViscositySupersolution T H u

/-- **Evans, §10.2, Theorem 1 (Periodic Form) & GPV Theorem 3.3**
(`Periodic-Viscosity-Comparison`).
Let `u, v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` be continuous on `[0, T] × ℝ^d` and spatially
periodic (`AnalysisBase.Domains.IsPeriodic`), where `u` is a viscosity subsolution and `v` is a
viscosity supersolution of `∂_t w + H(t, x, D_x w) = 0` on `(0, T) × ℝ^d`. Under Evans §10.2 (3)
(`|H(t, x, p) - H(t, x, q)| ≤ C ‖p - q‖` and `|H(t, x, p) - H(t, y, p)| ≤ C ‖x - y‖ (1 + ‖p‖)`),
if `u(0, x) ≤ v(0, x)` for all `x`, then `u(t, x) ≤ v(t, x)` for all `(t, x) ∈ [0, T] × ℝ^d`. -/
theorem periodic_viscosity_comparison
    {d : ℕ} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2))
    (hH_lip_p : ∀ t ∈ Set.Icc 0 T, ∀ x p q, |H t x p - H t x q| ≤ C * ‖p - q‖)
    (hH_lip_x : ∀ t ∈ Set.Icc 0 T, ∀ x y p,
      |H t x p - H t y p| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x)))
    (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (t, x)))
    (hu_sub : IsViscositySubsolution T H u)
    (hv_sup : IsViscositySupersolution T H v)
    (h_init : ∀ x, u (0, x) ≤ v (0, x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u (t, x) ≤ v (t, x) := by
  sorry

end PDEBase.HamiltonJacobi
```

---

## 4. Deliverable Groups of 2–6 Results (Smallest Useful First)

Each group is sized to 2–6 results, ordered by dependency and immediate payoff, and mapped to its target chapter in `book/structure.toml`.

### Group HJ-1: Hopf–Lax Formula, Semigroup, Lipschitz Regularity, and Semiconcavity (6 results)
- **Target chapter in `book/structure.toml`**: `PDEBase/HamiltonJacobi` ("Hamilton-Jacobi Equations and Viscosity Solutions", Part IB).
- **Requires new `Spec/` definitions?**: **No** (uses only Mathlib + `AnalysisBase.Domains.IsPeriodic`).
- **Results**:
  1. `hopfLax_variational_identity` (Evans §3.3.2 Theorem 4; GPV Proposition 3.6): attainment of the Hopf–Lax infimum and equality with the minimum action over $C^1$ curves via Jensen's inequality.
  2. `hopfLax_semigroup` (Evans §3.3.2 Lemma 1; GPV Lemma 3.1): dynamic programming semigroup identity $u(x,t) = \inf_y \{(t-s)L(\frac{x-y}{t-s}) + u(y,s)\}$.
  3. `hopfLax_lipschitz_and_periodic` (Evans §3.3.2 Lemma 2): spatial Lipschitz continuity with constant $\operatorname{Lip}(g)$, temporal Lipschitz continuity, uniform initial trace $u(\cdot,t) \to g$, and preservation of `IsPeriodic`.
  4. `hopfLax_eq_zero_of_differentiableAt` (Evans §3.3.2 Theorem 5): at any point $(x,t) \in \mathbb{R}^d \times (0,\infty)$ where $u$ is differentiable, $\partial_t u(x,t) + H(D_x u(x,t)) = 0$.
  5. `hopfLax_semiconcave_of_initial` (Evans §3.3.3 Lemma 3; GPV Proposition 3.7): semiconcavity inherited from semiconcave initial data $g$.
  6. `hopfLax_semiconcave_of_stronglyConvex_hamiltonian` (Evans §3.3.3 Lemma 4; GPV Proposition 3.8): $1/(\theta t)$ semiconcavity for arbitrary Lipschitz $g$ when $L$ has $1/\theta$-Lipschitz gradient (dual to $\theta$-strong convexity of $H$).

### Group HJ-2: Classical Parabolic and First-Order HJ Comparison on the Periodic Cylinder (4 results)
- **Target chapters in `book/structure.toml`**: `PDEBase/HamiltonJacobi` and `PDEBase/Parabolic` ("Parabolic PDE", Part IB).
- **Requires new `Spec/` definitions?**: **No**.
- **Direct paper unlock**: Proves `plest` (`cpde_final.tex:666`, `super-April2015.tex:561`) and the affine-barrier lower bound in `GomesPimentelSanchezMorgado2015`/`2016` and `GomesUcer2026`.
- **Results**:
  1. `periodic_classical_hj_comparison`: classical comparison on $[0,T] \times \mathbb{T}^d$ for differentiable sub/supersolutions of $-\partial_t w + H(t,x,D_x w) = 0$ via the strict temporal barrier $u(t,x) - v(t,x) - \varepsilon(T - t)$ and compactness of `[0,T] × UnitCube d`.
  2. `periodic_viscous_hj_comparison`: classical comparison on $[0,T] \times \mathbb{T}^d$ for smooth/viscous sub/supersolutions of $-\partial_t w + H(t,x,D_x w) - \nu \Delta_x w = 0$ ($\nu \ge 0$), adapting the second-derivative trace test from `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean`.
  3. `periodic_viscous_hj_affine_lower_bound` (`plest`, `cpde_final.tex:666`): corollary comparing $u$ against the spatially constant barrier $\underline{u}(t,x) = -\inf u_T - \hat{C}(T-t)$ when $H(t,x,0) - f(t,x) \ge -\hat{C}$.
  4. `hopf_cole_transformation` (GPV Proposition 3.5; Evans §4.4.1): equivalence between the quadratic viscous HJ equation $-\partial_t u + \frac{1}{2}\|D_x u\|^2 - \nu \Delta_x u = V(t,x)$ and the linear heat-potential equation via $\phi = \exp(-u/(2\nu))$.

### Group HJ-3: Dynamic Programming, Verification, and Pontryagin Maximum Principle (5 results)
- **Target chapter in `book/structure.toml`**: `PDEBase/Control` ("Optimal Control and the Pontryagin Maximum Principle", Part IB).
- **Results**:
  1. `bolza_verification_theorem` (GPV Theorem 3.1): if $u \in C^1([0,T]\times\mathbb{R}^d)$ solves $-\partial_t u + H(t,x,D_x u) = 0$ with $u(T,\cdot) = u_T$, then $u(t,x) \le J(t,x;\alpha)$ for every admissible trajectory, with equality iff $\dot{x}(s) = D_p H(s,x(s),D_x u(s,x(s)))$.
  2. `valueFunction_dynamic_programming` (Evans §10.3.2 Theorem 1; GPV Proposition 3.10): dynamic programming optimality principle for the Bolza value function $V(t,x)$ on $[0,T] \times \mathbb{T}^d$.
  3. `valueFunction_lipschitz` (Evans §10.3.3 Lemma; GPV §3.3): Lipschitz continuity of $V(t,x)$ in space and time and polynomial lower bound `plb` (`cpde_final.tex:504` via constant trajectory $\alpha \equiv 0$).
  4. `characteristic_holder_subsolution_bound` (`GomesRicciardi2026` Lemma `lem:holder`, `final_version.tex:1676`): integrating a classical subsolution along a constant-velocity curve yields the one-sided temporal Hölder inequality.
  5. `pontryagin_maximum_principle` (GPV Theorem 3.2; Evans §3.3.1 Theorem 3): Euler–Lagrange optimality for a minimizer $x^*(\cdot)$ implies Hamilton's ODE system $\dot{x}^* = D_p H(x^*, p^*)$, $\dot{p}^* = -D_x H(x^*, p^*)$ and Envelope identity $p^*(t) = D_x V(t, x^*(t))$ at differentiable points.

### Group HJ-4: Viscosity Solution Foundations, Consistency, and Stability (5 results)
- **Target chapter in `book/structure.toml`**: `PDEBase/HamiltonJacobi`.
- **Requires owner approval of new `Spec/` definitions**: `IsViscositySubsolution`, `IsViscositySupersolution`, `IsViscositySolution` (and terminal-value variants on $[0,T) \times \mathbb{R}^d$).
- **Results**:
  1. `classical_iff_viscosity_of_differentiable` (Evans §10.1.1 Consistency): a $C^1$ function is a viscosity sub/supersolution iff it satisfies the HJ inequality pointwise.
  2. `touching_C1_lemma` (Evans §10.1.2 Lemma, p. 584): if $u - \varphi$ has a strict local maximum at $z_0$ and $u_\epsilon \to u$ uniformly, then $u_\epsilon - \varphi$ has a local maximum at $z_\epsilon \to z_0$.
  3. `vanishing_viscosity_consistency` (Evans §10.1.2 Theorem 1, p. 585; GPV Proposition 3.9): if $u^\epsilon$ solves $\partial_t u^\epsilon + H(t,x,D_x u^\epsilon) - \epsilon \Delta_x u^\epsilon = 0$ and $u^\epsilon \to u$ locally uniformly, then $u$ is a viscosity solution. (Covers the limit identification in `cpde_final.tex:2995` and `super-April2015.tex:1410`.)
  4. `viscosity_stability_uniform_limit` (Evans §10.4 Problem 2, p. 603): locally uniform limits of viscosity sub/supersolutions with $H_n \to H$ locally uniformly are viscosity sub/supersolutions.
  5. `valueFunction_isViscositySolution` (Evans §10.3.3 Theorem 2, p. 596; GPV Theorem 3.4): the optimal control value function (and in particular the Hopf–Lax formula, Evans §10.3.4 Theorem 3) is a viscosity solution of the HJB equation.

### Group HJ-5: Viscosity Comparison Principle via Doubling of Variables (4 results)
- **Target chapter in `book/structure.toml`**: `PDEBase/HamiltonJacobi`.
- **Results**:
  1. `viscosity_terminal_barrier_reduction` (Evans §10.2 Lemma, p. 586; GPV Lemma 3.6): adding $-\gamma/(T-t)$ (or $-\gamma t$) forces the maximum on $[0,T] \times \mathbb{T}^d$ to occur either at the initial/terminal boundary or in the open interior $(0,T) \times \mathbb{T}^d$.
  2. `periodic_viscosity_comparison` (GPV Theorem 3.3, p. 31; periodic case of Evans §10.2 Theorem 1): doubling of variables $\Phi(t,s,x,y) = u(t,x) - v(s,y) - \frac{\lambda}{2}\|x-y\|^2 - \frac{\lambda}{2}|t-s|^2$ on the compact periodic cylinder $([0,T] \times \mathbb{T}^d)^2$—simpler than the $\mathbb{R}^d$ case because no radial spatial localization $-\epsilon(\|x\|^2 + \|y\|^2)$ is needed.
  3. `euclidean_viscosity_comparison` (Evans §10.2 Theorem 1, p. 587): doubling of variables on $[0,T] \times \mathbb{R}^d$ for bounded uniformly continuous viscosity sub- and supersolutions with the radial localization penalty $-\epsilon(\|x\|^2 + \|y\|^2)$.
  4. `viscosity_uniqueness_and_contraction` (Evans §10.2 Theorem 1 corollary): uniqueness of viscosity solutions and $L^\infty$ contraction $\|u(\cdot,t) - v(\cdot,t)\|_\infty \le \|u(\cdot,0) - v(\cdot,0)\|_\infty$.

### Group HJ-6: Sobolev and $BV$ Distributional HJ Subsolutions for `GomesUcer2026` (6 results)
- **Target chapters in `book/structure.toml`**: `AnalysisBase/Lp`, `AnalysisBase/BoundedVariation`, `PDEBase/HamiltonJacobi`, and `MFG/FirstOrder`.
- **Direct paper unlock**: Unlocks the HJB half of `GomesUcer2026` (`weak.is.strong`, `maximal-u-exists`) and `GomesRicciardi2026` (`lem:regularization`).
- **Results**:
  1. `hamiltonian_young_and_deviation_bounds` (`GomesUcer2026` `lem:H-and-L-Young-Bounds` + `lem:deviation-bound`, `main.tex:634–731`): two-sided $p$-growth bounds and Fenchel-defect-weighted local Lipschitz bound for $H(x,p)$.
  2. `regularized_hjb_sobolev_lower_bound` (`GomesUcer2026` `prop:uepsi-lower-bound-A`, `main.tex:1711–1806`): Sobolev negative-part testing of the regularized HJB equation against a smooth subsolution.
  3. `anisotropic_cylinder_mollification_jensen` (`GomesUcer2026` `eq:upsilon-mollified`, `upsilon_t.singular.removed`, `hjb-upsilon_n.cxty.upper-bound`, `main.tex:2302–2405`; `GomesRicciardi2026` `lem:regularization`): forward two-scale convolution of a distributional HJ subsolution satisfies the mollified HJ inequality with terminal jump dropped and Jensen applied to $H$.
  4. `hjb_limsup_inequality` (`GomesUcer2026` `lem:hjb-limsup` & `prop:hjb-limsup-no-shift`, `main.tex:2375–2565, 3450–3728`): passing to the $\limsup_{\epsilon \to 0}$ in the mollified HJB pairing against $m \in \mathcal{M}_1^r$ via Vitali convergence and `lem:deviation-bound`.
  5. `bv_subsolution_pointwise_max_closed` (`GomesUcer2026` `max-of-subsolutions`, `main.tex:3204–3339`): closure of $\widetilde{\mathcal{U}}_m^{BV}$ under $\max(\upsilon_1, \upsilon_2)$ via Volpert's $BV$ chain rule.
  6. `bv_subsolution_lub_existence` (`GomesUcer2026` `maximal-u-exists`, `main.tex:2866–3448`): existence of the $L^1$-least upper bound $u \in \mathcal{U}_m^{BV}$ of a uniformly bounded family of $BV$ subsolutions.

### Group HJ-7: Second-Order HJB Bochner Identity and Evans's Adjoint Lipschitz Method (4 results)
- **Target chapters in `book/structure.toml`**: `PDEBase/HamiltonJacobi` and `PDEBase/Parabolic`.
- **Direct paper unlock**: Unlocks the Lipschitz HJB bound in `GomesPimentelSanchezMorgado2015` (`uReg1`) and `GomesPimentelSanchezMorgado2016` (`teo:sec12`) and `Evans2010Adjoint` (`E3`).
- **Results**:
  1. `second_order_hjb_bochner_identity` (`cpde_final.tex:718–754`, `elsoe1` and `mhjr`): Bochner identity for $\Delta u$ along a smooth solution of $-u_t + H(x,Du) = \Delta u + g(m)$ and Cauchy–Schwarz trace inequality $\operatorname{Tr}((D^2_{pp}H\, D^2 u)^2) \ge \frac{1}{d}(\operatorname{Tr}(D^2_{pp}H\, D^2 u))^2$.
  2. `hjb_duhamel_linfty_bound` (`imphc0`, `cpde_final.tex:1376–1449`, `super-April2015.tex:897–920`): periodic heat-kernel Duhamel $L^\infty$ bound for $u$ from space-time $L^r$ bounds on the source term.
  3. `adjoint_fokker_planck_gradient_representation` (`Evans2010Adjoint` Theorem 2.1, p. 1054; `super-April2015.tex:930–980` `p9.1`): pairing the directional derivative $v = D_\xi u$ of the viscous HJB equation with the adjoint variable $\rho$ solving $\rho_t - \nu \Delta \rho + \operatorname{div}(D_p H(x,Du)\rho) = 0$.
  4. `adjoint_method_lipschitz_estimate` (`Evans2010Adjoint` Theorem 2.2, p. 1055; `super-April2015.tex:1388` `teo:sec12`; `cpde_final.tex:2434` `uReg1`): uniform spatial Lipschitz bound $\|Du\|_{L^\infty(\mathbb{T}^d \times [0,T])}$ via the adjoint energy and Besov/Sobolev duality chain.

---

## 5. Source Imprecisions and Convention Subtleties (Reported Neutrally for the Owner)

1. **`Evans2010` §3.3.2 Theorem 4 (p. 123) and Lemma 1 (p. 124) — `min` vs `inf` attainment**:
   - Evans writes $u(x,t) = \min_{y \in \mathbb{R}^n} \{t L(\frac{x-y}{t}) + g(y)\}$ in Definition (16) and Lemma 1 before introducing the Lipschitz hypothesis on $g$ in Lemma 2 (p. 126). Without a lower growth condition on $g$ (such as Lipschitz continuity or sublinear lower bound), the infimum over $y \in \mathbb{R}^n$ need not be attained or even finite (e.g., if $g(y) = -|y|^3$ and $L(v) = \frac{1}{2}|v|^2$). In the Lean statements (`hopfLax_variational_identity`, `hopfLax_semigroup`), defining $u$ via `⨅ y, ...` and including `LipschitzWith K g` (together with superlinear coercivity of $L$) ensures that the function $y \mapsto t L(\frac{x-y}{t}) + g(y)$ is coercive and continuous, so the infimum is finite and attained.
2. **`Evans2010` §3.3.3 Lemma 4 (p. 130) — Uniform convexity of $H$ vs midpoint smoothness of $L$**:
   - The proof of Lemma 4 on p. 130 invokes $\frac{1}{2}L(v_1) + \frac{1}{2}L(v_2) \le L(\frac{v_1+v_2}{2}) + \frac{1}{8\theta}|v_1 - v_2|^2$ and cites Problem 3 in §3.4 (`(37)`). This midpoint upper bound on $L$ is already proved in this repository's convex analysis library (`stronglyConvex_conjugate_smooth` in `lean/AnalysisBase/Convex/Duality.lean`) as the dual of $\theta$-strong convexity of $H = L^*$. Stating `hopfLax_semiconcave_of_stronglyConvex_hamiltonian` with the midpoint smoothness hypothesis on $L$ (and chaining it with `stronglyConvex_conjugate_smooth` when starting from $H$) separates the PDE step cleanly from the convex duality step.
3. **Initial-value vs terminal-value time sign conventions across sources**:
   - `Evans2010` §3.3 and §10.1–10.2 use forward time $u_t + H(x, Du) = 0$ with initial condition $u(x,0) = g(x)$, whereas `Evans2010` §10.3 (Dynamic Programming, p. 591), `GomesPimentelVoskanyan2016` Ch. 3, `GomesPimentelSanchezMorgado2015`/`2016`, and `GomesUcer2026` use backward time $-u_t + H(x, Du) = f$ with terminal condition $u(x,T) = u_T(x)$ (or $+u_t - H(x,Du) + f = 0$ with $u_t + \Delta u - H + g(m) = 0$ in `GomesPimentelSanchezMorgado2015`). In `PDEBase/HamiltonJacobi`, providing the simple time-reversal involutive equivalence $t \mapsto T - t$ avoids duplicating proofs between initial-value and terminal-value formulations.
4. **`GomesPimentelSanchezMorgado2015` Proposition 4.1 (`plb`, `cpde_final.tex:504–572`) — $H \ge 1$ vs Legendre transform**:
   - The proof of `plb` evaluates the control functional along the constant curve $b \equiv 0$ ($\dot{\mathbf{x}} \equiv 0$), where the running cost is $L(x,0) = -\min_p (-H(x,p)) = \min_p H(x,p) \ge 1$ by the standing assumption $H \ge 1$. For formalizing `plb`, the full Legendre transform of $H$ is not required at non-zero velocities; only the lower bound on $H(x,0)$ (or classical comparison `plest`) is used downstream.
5. **`GomesPimentelSanchezMorgado2016` Proposition `pram1` (`super-April2015.tex:1121`) — Mislabelled citation**:
   - Line 1121 cites Proposition `\ref{pehm}` (polynomial decay of the heat kernel on $\mathbb{R}^d$) to bound $\|m\|_{L^\infty([0,T]; L^p(\mathbb{T}^d))}$ during the adjoint Lipschitz proof, whereas the intended reference is Corollary `\ref{c4p1}` combined with Theorem `\ref{emsupere}`.
6. **`GomesUcer2026` Definition `def:u-classes-at-given-m` (`main.tex:956–1000`) and Lemma `lub-lemma` (`main.tex:2941–3028`)**:
   - `main.tex:965–979` remarks that $\mathcal{U}_m^p$ and $\widetilde{\mathcal{U}}_m^p$ are "equivalent", which holds under the regularity and integrability hypotheses of Proposition `weak.is.strong` (`main.tex:1004`), not for arbitrary measures without those hypotheses. In `lub-lemma`, a family $\mathcal{F} \subset L^1$ bounded above in $\mathbb{R} \cup \{+\infty\}$ requires an $L^1$ (or a.e.-finite) upper bound—satisfied in the application on `main.tex:3345` via `lem:hjb-sub-under-value`—for the lattice supremum to belong to real-valued $L^1$.

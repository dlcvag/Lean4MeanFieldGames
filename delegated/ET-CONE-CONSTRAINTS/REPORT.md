# Report: ET-CONE-CONSTRAINTS — Convex Programs with Cone Constraints

- **Branch:** `work/ET-CONE-CONSTRAINTS`
- **Files modified / created:**
  - `lean/AnalysisBase/Convex/ConeConstraints.lean`
  - `docs/proposals/ET-CONE-CONSTRAINTS.md`
  - `delegated/ET-CONE-CONSTRAINTS/REPORT.md`

## 1. What Was Stated and Proved

All five targets requested in `TASK.md` from Ekeland and Témam, *Convex Analysis and Variational Problems* (1999), Chapter III, Section 5 (printed pp. 62–69, PDF pp. 77–84; offset `+15`) are stated and proved in full in `lean/AnalysisBase/Convex/ConeConstraints.lean` (`namespace AnalysisBase.Convex`) with zero `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lemma III.5.1 (pp. 64–65)** — `AnalysisBase.Convex.isClosed_convex_coneConstraint_sets` (proposed note: `Cone-Constraint-Sets-Closed-Convex`): closedness and convexity of $C_p = \{u \in A \mid p - B(u) \in K\}$ for every $p \in Y$ and of $C = \{(u, p) \in V \times Y \mid u \in A \land p - B(u) \in K\}$ for a closed pointed convex cone $K \subseteq Y$ and $B : V \to Y$ $K$-convex and scalarwise lower semicontinuous against $K^*$ on $A$.
2. **Lemma III.5.2 (p. 65)** — `AnalysisBase.Convex.conePerturbation_proper_lsc_convexOn` (proposed note: `Cone-Perturbation-Proper-Closed-Convex`): properness, lower semicontinuity, and convexity on its effective domain of the cone perturbation function $\Phi(u, p) = J(u)$ if $u \in A \land p - B(u) \in K$ and $\top$ otherwise ($\Phi \in \Gamma_0(V \times Y)$), weakening `(5.13)` to `A.Nonempty`.
3. **Proposition III.5.1 (p. 66)** — `AnalysisBase.Convex.coneValueFunction_proper_convex_supported_of_slater` (proposed note: `Cone-Slater-Stability`): under Slater's condition ($\exists u_0 \in A,\, -B(u_0) \in \operatorname{int} K$) and $-\infty < \inf_{u \in A,\, -B(u) \in K} J(u)$, the perturbation value function $h(p) = \inf_{u \in A,\, p - B(u) \in K} (J(u) : \text{EReal})$ is proper, convex on its effective domain, and subdifferentiable at $0$ (`(subdifferential h 0).Nonempty`, i.e., problem `(5.14)` is stable per Definition III.2.2, p. 51).
4. **Proposition III.5.2 (p. 66)** — `AnalysisBase.Convex.cone_strong_duality_of_reflexive_coercive` (proposed note: `Cone-Strong-Duality-Coercive`): on a reflexive real normed space $V$, under closedness and convexity of $A$ and $K$, convexity/LSC/coercivity of $J$ on $A$, $K$-convexity and scalarwise LSC `(5.12)` of $B$ on $A$, and Slater's condition `(5.24)`, both primal and dual solutions $(\bar{u}, \bar{q})$ exist with zero duality gap `(5.26)` and complementary slackness $\bar{q}(B(\bar{u})) = 0$ `(5.27)`.
5. **Theorem III.5.2 (p. 69)** — `AnalysisBase.Convex.kuhn_tucker` (proposed note: `Kuhn-Tucker-Convex-Constraints`): the Kuhn–Tucker theorem for $m$ convex scalar inequality constraints $B_i(u) \le 0$ ($i \in \operatorname{Fin} m$) under Slater's condition ($\exists u_0 \in A,\, \forall i,\, B_i(u_0) < 0$), characterizing primal optimality of $\bar{u} \in A$ by existence of nonnegative multipliers $\lambda : \operatorname{Fin} m \to \mathbb{R}$ with primal feasibility, complementary slackness $\lambda_i B_i(\bar{u}) = 0$, and minimization of the Lagrangian $u \mapsto J(u) + \sum_i \lambda_i B_i(u)$ over $A$.

## 2. What Mathlib and `lean/` Already Had

- **Mathlib:** `PointedCone`, `PointedCone.dual`, `PointedCone.positive`, and `ProperCone.hyperplane_separation_point` (`Mathlib.Analysis.Convex.Cone.{Basic,Closure,Dual}`, `Mathlib.Geometry.Convex.Cone.Dual`), `geometric_hahn_banach_point_open`, `lowerSemicontinuousOn_iff_isClosed_epigraph`, and `lowerSemicontinuousOn_iff_preimage_Iic`. Conic program duality and KKT remain unimplemented TODOs in Mathlib (`Mathlib/Analysis/Convex/Cone/Basic.lean:35`, `Mathlib/Analysis/Calculus/LagrangeMultipliers.lean:24`), so none of the five target results duplicated Mathlib.
- **`lean/AnalysisBase/`:** `AnalysisBase.Convex.IsProper` and `AnalysisBase.Convex.subdifferential` (`AnalysisBase/Spec/Convex/Basic.lean`), `AnalysisBase.Convex.exists_minimizer_of_reflexive` (`AnalysisBase/Convex/EkelandTemamBasics.lean`), and the library's established conventions for $\Gamma_0$ (`AffineConstraint.lean`) and reflexivity (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V)`).

## 3. What Was Left Out

Nothing from the five requested targets was left out. Theorem III.5.1 (pp. 67–68) was excluded per `TASK.md`.

## 4. New Public Definitions Requiring Owner Approval

**None.** No new public definitions were introduced; all statements use existing Mathlib and `AnalysisBase.Spec.Convex.Basic` definitions directly.

## 5. Mathematical Findings, Counterexamples, and Formulation Notes

1. **Omitted hypothesis `(5.12)` in Proposition III.5.2's printed header (p. 66):** Proposition 5.2's printed statement header lists *"Under conditions (5.10), (5.11), (5.13) and (5.24)"*, omitting `(5.12)` (scalarwise lower semicontinuity $u \mapsto \langle q, B(u) \rangle$ on $A$ for $q \in K^*$), even though its proof on p. 66 begins by invoking Lemma 5.2 (which assumes `(5.12)`). **Without `(5.12)`, Proposition 5.2 is false:** take $V = Y = \mathbb{R}$, $K = [0, \infty)$, $A = [1, \infty)$, $J(u) = u^2$, and $B(1) = 1$, $B(u) = -1$ for $u > 1$. Then `(5.10)`, `(5.11)`, `(5.13)`, `(5.24)` (at $u_0 = 2$), and `(5.25)` all hold, yet $\{u \in A \mid -B(u) \in K\} = (1, \infty)$ is not closed and $\inf_{u > 1} u^2 = 1$ has no primal minimizer. Including `hB_lsc` (`(5.12)`) makes the theorem true and faithful to the book's proof.
2. **Sign convention and printed typo in Theorem III.5.2 (pp. 68–69):** Equation `(5.36)` on p. 69 prints `∀ p ≥ 0` by typo where `(5.35)` specifies $p \le 0$. Following footnote `(1)` on p. 68 (and `TASK.md` item 5), both `cone_strong_duality_of_reflexive_coercive` ($q = -p^* \in K^*$) and `kuhn_tucker` ($\lambda = -p \ge 0$) use nonnegative multipliers directly. In `kuhn_tucker`, primal feasibility $\forall i,\, B_i(\bar{u}) \le 0$ is kept explicitly on the right-hand side of the equivalence alongside individual complementary slackness $\lambda_i B_i(\bar{u}) = 0$, because for an infeasible unconstrained minimizer $\bar{u} \in A$ (e.g. $J(u) = u^2$, $B_0(u) = u + 1$, $\bar{u} = 0$), $\lambda = 0$ would otherwise satisfy $\lambda \ge 0$, $\lambda_i B_i(\bar{u}) = 0$, and unconstrained minimization of $J$.
3. **Generality and `EReal` dual objective:** In `cone_strong_duality_of_reflexive_coercive`, the inner infimum $\inf_{u \in A} (J(u) + q(B(u)))$ is taken in `EReal` so unbounded-below Lagrangians evaluate to $\perp = -\infty$ rather than `0 : ℝ`. `kuhn_tucker` is stated on any real normed space `V` (covering both `Fin n → ℝ` and `EuclideanSpace ℝ (Fin n)` as well as infinite-dimensional normed spaces with $m$ convex scalar constraints), with no closedness/LSC assumptions needed.

## 6. Uncertainties

None: all five declarations match `docs/proposals/ET-CONE-CONSTRAINTS.md` character for character, compile without warnings, pass `check_axioms`, and pass `python3 tools/mfg.py check`.

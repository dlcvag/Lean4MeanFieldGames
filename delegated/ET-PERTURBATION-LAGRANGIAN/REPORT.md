# Report: ET-PERTURBATION-LAGRANGIAN

Date: 17 November 2026
Branch: `work/ET-PERTURBATION-LAGRANGIAN`

## 1. What Was Stated and Proved

All six requested results from Ekeland and Témam, *Convex Analysis and Variational Problems*
(SIAM, 1999, `Ekeland`), Chapter VI, Section 4 (*Comparison of the methods of duality*, printed
pp. 181–185, PDF pp. 196–200), were stated and proved in full without `sorry` or new axioms in
`lean/AnalysisBase/Convex/PerturbationLagrangian.lean` (with exact matching signatures and
proposed notes in `docs/proposals/ET-PERTURBATION-LAGRANGIAN.md`):

1. **Lemma VI.4.1** (printed p. 182) — `AnalysisBase.Convex.lagrangianPerturbation_convex_lsc_right`
   (proposed note: `Lagrangian-Perturbation-Convex-LSC-Right`):
   For any subsets $A \subseteq V$ and $B \subseteq Y^*$, any $L : V \to Y^* \to \mathbb{R}$, and
   any $u \in V$, the perturbation slice $p \mapsto \Phi(u, p)$ has convex real epigraph in
   $Y \times \mathbb{R}$ and is lower semicontinuous on $Y$.

2. **Lemma VI.4.2** (printed p. 182) — `AnalysisBase.Convex.lagrangianPerturbation_convex_lsc`
   (proposed note: `Lagrangian-Perturbation-Joint-Convex-LSC`):
   When $A \subseteq V$ is closed and convex and $u \mapsto L(u, p^*)$ is convex and lower
   semicontinuous on $A$ for every $p^* \in B$, $(u, p) \mapsto \Phi(u, p)$ has convex real
   epigraph in $(V \times Y) \times \mathbb{R}$ and is jointly lower semicontinuous on $V \times Y$.

3. **Proposition VI.4.1** (printed p. 183) — `AnalysisBase.Convex.lagrangianPerturbation_duality_eq`
   (proposed note: `Lagrangian-Perturbation-Duality-Equivalence`):
   When $A \subseteq V$ is nonempty, $B \subseteq Y^*$ is weak-star ($\sigma(Y^*, Y)$) closed and
   convex, and $p^* \mapsto L(u, p^*)$ is concave and weak-star upper semicontinuous on $B$ for
   every $u \in A$, the perturbation primal problem $\inf_{u \in V} \Phi(u, 0)$ equals the
   Lagrangian primal problem $\inf_{u \in A} \sup_{p^* \in B} L(u, p^*)$, the perturbation dual
   objective $-\Phi^*(0, p^*)$ equals $\inf_{u \in A} L(u, p^*)$ on $B$ and $\bot$ outside $B$, and
   the perturbation dual problem $\sup_{p^* \in Y^*} [-\Phi^*(0, p^*)]$ equals the Lagrangian dual
   problem $\sup_{p^* \in B} \inf_{u \in A} L(u, p^*)$.

4. **Lemma VI.4.3** (printed p. 183) —
   `AnalysisBase.Convex.lagrangianPerturbation_continuousAt_zero_iff`
   (proposed note: `Lagrangian-Perturbation-Continuity-Iff-Bounded-Superlevels`):
   Under hypotheses (4.10) and (4.11) with $B$ nonempty, there exists $u_0 \in V$ such that
   $p \mapsto \Phi(u_0, p)$ is finite at $0$ and continuous at $0$ if and only if there exists
   $u_0 \in A$ such that every superlevel set $\{p^* \in B \mid \rho \le L(u_0, p^*)\}$ is
   norm-bounded in `StrongDual ℝ Y`.

5. **Proposition VI.4.2** (printed p. 184) —
   `AnalysisBase.Convex.cone_constrained_lagrangian_strong_duality`
   (proposed note: `Cone-Constrained-Lagrangian-Strong-Duality`):
   For a nonempty closed convex set $A \subseteq V$, a nonempty closed convex cone $C \subseteq Y$
   with polar cone $C^* = \{p^* \in Y^* \mid \forall y \in C, \ 0 \le p^*(y)\}$, a convex lower
   semicontinuous objective $J : V \to \mathbb{R}$ on $A$, and a $C$-convex map $B : V \to Y$ on $A$
   with scalarized lower semicontinuity under Slater's condition $\exists u_0 \in A$,
   $-B(u_0) \in \operatorname{interior} C$, the constrained primal infimum equals
   $\inf_{u \in A} \sup_{p^* \in C^*} (J(u) + p^*(B(u)))$, strong minimax duality holds without
   gap, and the dual supremum is attained at some $\bar{p}^* \in C^*$.

6. **Lemma VI.4.4** (printed pp. 184–185) — `AnalysisBase.Convex.slater_iff_polar_anticoercive`
   (proposed note: `Slater-Iff-Polar-Cone-Anticoercivity`):
   For a nonempty closed convex cone $C \subseteq Y$ with polar cone
   $C^* = \{p^* \in Y^* \mid \forall y \in C, \ 0 \le p^*(y)\}$, $-B(u_0) \in \operatorname{interior} C$
   holds if and only if $p^*(B(u_0)) \to -\infty$ as $\|p^*\| \to +\infty$ with $p^* \in C^*$.

## 2. What Mathlib or the Library Already Had

Searches across `.lake/packages/mathlib` and `lean/AnalysisBase/` found none of the six Chapter VI,
Section 4 results already formalized, but several upstream and library building blocks were reused:

- **Library (`AnalysisBase.Convex` and `AnalysisBase.Spec.Convex.Basic`):**
  - `AnalysisBase.Convex.IsProper` and `AnalysisBase.Convex.conjugate` (`Spec/Convex/Basic.lean`)
  - `AnalysisBase.Convex.convexOn_iff_convex_real_epigraph` (`Convex/Interfaces.lean`)
  - `AnalysisBase.Convex.local_lipschitz_of_upper_bound` (`Convex/Subgradients.lean`), used in
    Lemma VI.4.3 to deduce continuity of $\Phi(u_0, \cdot)$ at $0$ from a local upper bound on a
    ball around $0$.
- **Mathlib:**
  - `WeakDual ℝ Y`, `WeakBilin.locallyConvexSpace`, and
    `LinearMap.dualEmbedding_surjective (topDualPairing ℝ Y)`, characterizing continuous linear
    functionals on `WeakDual ℝ Y` as evaluations at elements of $Y$.
  - `geometric_hahn_banach_point_closed` and `geometric_hahn_banach_point_open` for epigraph and
    cone separation on locally convex and normed spaces.
  - Note: Mathlib also has `ProperCone.hyperplane_separation_point` in
    `Mathlib.Analysis.Convex.Cone.Dual`, while our cone results work directly on `C : Set Y` to
    avoid wrapping user sets in `ProperCone` structures.

## 3. What Is Left Out

Nothing from the task goal was left out: all six results in `TASK.md` are stated and proved.

## 4. New Public Definitions Needing Owner Approval

One new public definition was added in `lean/AnalysisBase/Convex/PerturbationLagrangian.lean` (none
under `Spec/`) and **requires the owner's approval**:

- `AnalysisBase.Convex.lagrangianPerturbation` (proposed note: `Lagrangian-Perturbation`):
  defines the perturbation function $\Phi : V \to Y \to \text{EReal}$ associated with a real-valued
  Lagrangian $L$ on $A \times B$ (Ekeland and Témam 1999, Chapter VI, Section 4.1, eqs. (4.1)–(4.2),
  printed p. 182), used across Lemmas VI.4.1, VI.4.2, VI.4.3 and Proposition VI.4.1.

## 5. Mathematical Fidelity Findings and Edge Cases Addressed

During formalization, five subtle mathematical and encoding edge cases in Ekeland and Témam's
presentation were identified and resolved before proving:

1. **Weak-star vs. norm topology in Proposition VI.4.1 (counterexample on $c_0$):**
   On p. 182, Ekeland and Témam place $Y$ and $Y^*$ in locally convex duality, so hypotheses (4.10)
   and (4.11) refer to weak-star ($\sigma(Y^*, Y)$) closedness and upper semicontinuity on
   `WeakDual ℝ Y` (which coincide with norm closedness and norm upper semicontinuity when $Y$ is
   reflexive). On non-reflexive normed spaces, norm closedness in `StrongDual ℝ Y` is insufficient:
   for $V = Y = c_0(\mathbb{N})$ ($Y^* = \ell^1(\mathbb{N})$),
   $A = \{u \in c_0 \mid \|u\|_\infty \le 1\}$,
   $B = \{p^* \in \ell^1 \mid \sum_{n=0}^\infty p^*_n = 1\}$ (norm-closed, convex, nonempty), and
   $L(u, p^*) = -\sum_{n=0}^\infty u_n p^*_n$, one has
   $\sup_{p^* \in B} \inf_{u \in A} L(u, p^*) = -1$ whereas
   $\sup_{p^* \in \ell^1} [-\Phi^*(0, p^*)] = 0$. Stating (4.10)–(4.11) with `WeakDual ℝ Y` makes
   both Proposition VI.4.1 and Lemma VI.4.3 hold on arbitrary real normed spaces without assuming
   reflexivity or completeness.
2. **Finiteness at $0$ and `B.Nonempty` in Lemma VI.4.3:**
   In `EReal`'s order topology, a function locally constant equal to $\top$ near $0$ satisfies
   `ContinuousAt ... 0`. For $V = Y = \mathbb{R}$, $A = \mathbb{R}$, $B = [0, \infty)$, and
   $L(u, p^*) = p^*$, $\Phi(u_0, p) = \top$ for all $p > -1$, which is continuous at $0$ in `EReal`
   while $\{p^* \in [0, \infty) \mid 0 \le p^*\}$ is unbounded. Similarly, for $B = \emptyset$ and
   $u_0 \in A$, $\Phi(u_0, \cdot) \equiv \bot$ while all superlevel sets in $B$ are empty. Making
   `B.Nonempty` and `lagrangianPerturbation A B L u₀ 0 < ⊤` explicit captures Ekeland and Témam's
   proper-function continuity qualification (Proposition III.2.3, p. 52).
3. **Behavior outside $B$ and `A.Nonempty` in Proposition VI.4.1:**
   Equation (4.12) in the book omits the indicator outside $B$ because $L$ is only defined on
   $A \times B$. In Lean, $-\Phi^*(0, p^*) = \inf_{u \in A} L(u, p^*)$ for $p^* \in B$ and
   $-\Phi^*(0, p^*) = \bot$ for $p^* \notin B$ (assuming `A.Nonempty`, which rules out the
   degenerate $A = \emptyset, B = \emptyset$ mismatch $\bot \ne \top$).
4. **Book errata noted in docstrings:**
   - Equation (4.2) on p. 182 omits $p^* \in \mathscr{B}$ under `Sup`.
   - Equation (4.4) on p. 182 prints `∀ p* ∈ E` instead of `∀ p* ∈ B` (corrected in the book's own
     proof).
   - Lemmas VI.4.3 and VI.4.4 cite "Proposition I.4.3", which does not exist in Chapter I of the
     English edition; Section VI.4.2 cites "Proposition III.5.3" and "III.5.4", which correspond to
     English Propositions III.5.1 and III.5.2 (pp. 66).
5. **Generality without reflexivity or completeness:**
   All six results were proved on general real normed spaces $V$ and $Y$ without completeness or
   reflexivity assumptions.

## 6. Points of Uncertainty / Design Choices for Review

- **Epigraph convexity vs. finite-domain `ConvexOn` in Lemmas VI.4.1 and VI.4.2:** Convexity of
  $\Phi$ is stated via convexity of its real epigraph in $Y \times \mathbb{R}$ and
  $(V \times Y) \times \mathbb{R}$ (matching Ekeland and Témam's Definition I.2.1 / Proposition
  I.2.1 and `AnalysisBase.Convex.eq_bot_or_eq_top_of_lsc_convex`), so both lemmas hold without
  requiring `B.Nonempty` and never evaluate `(⊥ : EReal).toReal`. When $\Phi$ is proper,
  `AnalysisBase.Convex.convexOn_iff_convex_real_epigraph` converts this directly to `ConvexOn`.
- **Inline polar cone set `{pStar : StrongDual ℝ Y | ∀ y ∈ C, 0 ≤ pStar y}`:** Written inline in
  Proposition VI.4.2 and Lemma VI.4.4 rather than introducing a second public definition, so that
  Ekeland and Témam's nonnegative polar cone sign convention ($p^* \ge 0$ on $C$, eq. III(5.7),
  p. 63) is self-contained in each statement.

## 7. Verification Gates

- `lake build AnalysisBase.Convex.PerturbationLagrangian check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.Convex.PerturbationLagrangian`: `OK (94 declarations)`.
- `python3 tools/mfg.py check`: verified.

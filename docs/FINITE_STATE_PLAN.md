# Part II Plan — Finite-State Mean-Field Games (`MFG/FiniteState`, `MFG/Uniqueness`, `MFG/Potential`)

This document plans the first Part II theorems in `Lean4MFG`: finite-state mean-field games in discrete time, continuous time (ODEs on a finite state space), and stationary ergodic or discounted regimes. Because finite-state mean-field games replace partial differential equations with finite sums and ordinary differential equations on $\mathbb{R}^d$, they allow Part II (`lean/MFG/`) to reach checked existence, uniqueness, verification, and variational theorems immediately using the Part IA foundations (`AnalysisBase.Convex` and `AnalysisBase.Monotone`) that are already proved on `main`, without waiting for the PDE regularity pipeline in Part IB.

---

## 1. What the Books and Papers Need

### 1.1 Primary Sources and Bibliography Keys

| Citekey | Reference | Role in Part II |
|---|---|---|
| `GPV` | D. A. Gomes, E. A. Pimentel, V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*, SpringerBriefs in Mathematics, 2016 (`literature/books/GomesPimentelVoskanyan2016.pdf`, SHA-256 `fdfa8cb3...`) | Continuous-space structural blueprint (verification, Kolmogorov conservation, Lasry–Lions duality uniqueness, Hamiltonian conservation, fixed-point existence) and explicit citations to finite-state counterparts (`Preface`, pp. 4–5). |
| `gomesDiscreteTimeFinite2010` | D. A. Gomes, J. Mohr, R. R. Souza, *Discrete time, finite state space mean field games*, J. Math. Pures Appl. (9) **93**(2):308–328, 2010 (`[116]` in `GPV`) | Discrete-time finite-state horizon-$N$ dynamic programming, Markov kernel pushforward on the probability simplex, existence of Nash/MFG equilibria, and Lasry–Lions uniqueness. |
| `gomesContinuousTimeFinite2013` | D. A. Gomes, J. Mohr, R. R. Souza, *Continuous time finite state mean field games*, Appl. Math. Optim. **68**(1):99–143, 2013 (`[117]` in `GPV`) | Continuous-time forward-backward ODE system on a finite state space, Legendre–Fenchel Hamiltonian in state-difference variables, verification theorem, Lasry–Lions duality identity, potential games, and ergodic stationary problem. |
| `gomes2011` | D. A. Gomes, J. Mohr, R. R. Souza, *A variational approach to mean field games*, 49th Annual Allerton Conference, pp. 998–1001, 2011 (`[113]` in `GPV`) | Potential finite-state MFGs via convex minimization on the probability simplex and Karush–Kuhn–Tucker / variational inequality characterization. |
| `GF` | R. Ferreira, D. A. Gomes, *On the convergence of finite state mean-field games through $\Gamma$-convergence*, J. Math. Anal. Appl. **418**(1):211–230, 2014 (`[100]` in `GPV`) | Variational/potential structure of finite-state MFGs and stability of minimizers on the simplex. |

*(Note: PDFs for `gomesDiscreteTimeFinite2010` and `gomesContinuousTimeFinite2013` are not currently stored in `literature/papers/`; their equations and structural hypotheses are cross-checked against the bibliography entries in `bibliography/mfgv10_nn.bib` and the structural sections of `GPV` cited below.)*

### 1.2 Structural Blueprint in `GPV` and Finite-State Counterparts

`GPV` Preface (pp. 4–5) notes that discrete-time and finite-state mean-field games (`[116, 117, 113, 100]`, plus the entropy-penalized scheme `[129]` = `gomesEntropyPenalizationMethods2007`) share the core analytic architecture of continuous-state MFGs while replacing elliptic/parabolic PDEs with finite-dimensional convex analysis and ODEs. Specifically, every structural pillar in `GPV` Chapter 1, Chapter 4, Chapter 6, and Chapter 10 has a direct finite-state counterpart on a finite state type $\iota$ (`[Fintype ι] [Nonempty ι]`) with probability simplex $\Delta(\iota) = \{m : \iota \to \mathbb{R} \mid (\forall i, m_i \ge 0) \wedge \sum_{i \in \iota} m_i = 1\}$:

1. **Single-Agent Optimal Control, Legendre–Fenchel Duality, and Verification (`GPV` §1.1.1, pp. 10–11, Equations (1.4)–(1.13), Theorem 1.1 p. 11; `gomesContinuousTimeFinite2013` §2–3; `gomesDiscreteTimeFinite2010` §2)**:
   - *Continuous time*: An agent in state $i \in \iota$ chooses transition rates $\alpha_{ij} \ge 0$ ($j \ne i$, with $\alpha_{ii} = -\sum_{j \ne i} \alpha_{ij}$) incurring running cost $L_i(t, \alpha_i) + F_i(t, m(t))$. In terms of the state-difference vector $(\Delta_i u)_j := u_j - u_i$, the reduced Hamiltonian is the Legendre–Fenchel transform
     $$H_i(t, p) = \sup_{\alpha_i \in \mathcal{A}_i} \Bigl( -\sum_{j \in \iota} \alpha_{ij} p_j - L_i(t, \alpha_i) \Bigr), \qquad p = \Delta_i u.$$
     When $H_i(t, \cdot)$ is differentiable at $p = \Delta_i u(t)$, the optimal feedback Markov transition rate matrix is given by the Pontryagin / envelope formula (`GPV` Eq. (1.8), p. 10; Theorem 1.1, Eq. (1.13), p. 11)
     $$\alpha^*_{ij}(t) = Q_{ij}(t, \Delta_i u(t)) := -\frac{\partial H_i}{\partial p_j}(t, \Delta_i u(t)) \quad (j \ne i), \qquad Q_{ii}(t, p) = -\sum_{j \ne i} Q_{ij}(t, p).$$
   - *Verification Theorem (`GPV` Theorem 1.1, p. 11)*: If $u : [0, T] \to (\iota \to \mathbb{R})$ solves the backward Hamilton–Jacobi ODE
     $$-\dot u_i(t) + H_i(t, \Delta_i u(t)) = F_i(t, m(t)), \qquad u_i(T) = u_{T,i}(m(T)),$$
     then for any admissible Markov rate trajectory $\alpha(t)$ and its induced forward Kolmogorov trajectory $\mu(t)$ with $\mu(0) = m_0$,
     $$\sum_{i \in \iota} m_{0,i} u_i(0) \le \int_0^T \sum_{i \in \iota} \mu_i(t) \bigl(L_i(t, \alpha_i(t)) + F_i(t, m(t))\bigr)\,dt + \sum_{i \in \iota} \mu_i(T) u_{T,i}(m(T)),$$
     with equality when $\alpha(t) = Q(t, \Delta u(t))$.
   - *Discrete time (`gomesDiscreteTimeFinite2010` §2)*: At each step $k \in \{0, \dots, N-1\}$, an agent in state $i \in \iota$ chooses a transition probability row $P^k_{i,\cdot} \in \Delta(\iota)$ minimizing $c_i(k, p, m^k) + \sum_{j \in \iota} p_j u^{k+1}_j$ over $p \in \Delta(\iota)$.

2. **Forward Kolmogorov / Markov Evolution and Simplex Invariance (`GPV` §1.1.2, Proposition 1.2, Eq. (1.14)–(1.17), p. 11; Chapter 4 §4.1, Proposition 4.1 p. 35 & Proposition 4.3 p. 36)**:
   - In continuous time, the population distribution $m : [0, T] \to (\iota \to \mathbb{R})$ evolves by the forward Kolmogorov (master) ODE
     $$\dot m_i(t) = \sum_{j \in \iota} m_j(t) Q_{ji}(t, \Delta_j u(t)), \qquad m(0) = m_0 \in \Delta(\iota).$$
   - Because each row of $Q$ sums to zero ($\sum_{i \in \iota} Q_{ji} = 0$), pairing against any test vector $\varphi : \iota \to \mathbb{R}$ gives the weak generator identity (`GPV` Eq. (1.16), p. 11)
     $$\sum_{i \in \iota} \dot m_i(t) \varphi_i = \sum_{j \in \iota} m_j(t) \sum_{i \in \iota} Q_{ji}(t) (\varphi_i - \varphi_j) = \sum_{j \in \iota} m_j(t) \langle Q_j(t), \Delta_j \varphi \rangle.$$
   - Taking $\varphi = \mathbf{1}$ yields mass conservation $\frac{d}{dt} \sum_{i \in \iota} m_i(t) = 0$ (`GPV` Proposition 4.1, p. 35), and off-diagonal nonnegativity $Q_{ji} \ge 0$ ($j \ne i$) yields nonnegativity preservation $m_i(t) \ge 0$ (`GPV` Proposition 4.3, p. 36), hence simplex invariance $m(t) \in \Delta(\iota)$.
   - In discrete time (`gomesDiscreteTimeFinite2010` §2), the pushforward $m^{k+1}_j = \sum_{i \in \iota} m^k_i P^k_{ij}$ under a row-stochastic kernel $P^k_i \in \Delta(\iota)$ algebraically preserves $\Delta(\iota)$.

3. **Coupled Forward-Backward and Stationary Ergodic MFG Systems (`GPV` §1.1.3 Eq. (1.18) & §1.1.4 Eq. (1.21), p. 12; `gomesContinuousTimeFinite2013` §4 & §8)**:
   - *Time-dependent ODE system on $[0, T]$ (`GPV` Eq. (1.18))*:
     $$\begin{cases} -\dot u_i(t) + H_i(t, \Delta_i u(t), m(t)) = 0, & u_i(T) = u_{T,i}(m(T)), \\ \dot m_i(t) - \sum_{j \in \iota} m_j(t) Q_{ji}(t, \Delta_j u(t), m(t)) = 0, & m_i(0) = m_{0,i}. \end{cases}$$
   - *Stationary ergodic algebraic system (`GPV` Eq. (1.21), p. 12)*: Find $(u, m, \overline{H}) \in (\iota \to \mathbb{R}) \times \Delta(\iota) \times \mathbb{R}$ solving
     $$\begin{cases} H_i(\Delta_i u) = F_i(m) + \overline{H} & \forall i \in \iota, \\ \sum_{j \in \iota} m_j Q_{ji}(\Delta_j u) = 0 & \forall i \in \iota. \end{cases}$$
   - *Stationary discounted algebraic system ($\beta > 0$, `FerreiraGomesUcer2025` finite-state counterpart)*:
     $$\begin{cases} \beta u_i + H_i(\Delta_i u) = F_i(m) & \forall i \in \iota, \\ \beta (m_i - m_{0,i}) = \sum_{j \in \iota} m_j Q_{ji}(\Delta_j u) & \forall i \in \iota. \end{cases}$$

4. **Lasry–Lions Monotonicity and Duality Uniqueness (`GPV` §1.1.5, Eq. (1.22)–(1.24), Theorem 1.3, p. 13; `gomesDiscreteTimeFinite2010` Theorem 2; `gomesContinuousTimeFinite2013` Theorem 2)**:
   - For two solutions $(u^{(1)}, m^{(1)})$ and $(u^{(2)}, m^{(2)})$ with $\tilde u = u^{(1)} - u^{(2)}$ and $\tilde m = m^{(1)} - m^{(2)}$, the time derivative of the duality pairing $\sum_{i \in \iota} \tilde u_i(t) \tilde m_i(t)$ satisfies (`GPV` Eq. (1.23)–(1.24), p. 13):
     $$\frac{d}{dt} \sum_{i \in \iota} \tilde u_i(t) \tilde m_i(t) = \sum_{j \in \iota} m^{(1)}_j \bigl(H_j(p^{(1)}_j) - H_j(p^{(2)}_j) + \langle Q_j(p^{(1)}_j), p^{(2)}_j - p^{(1)}_j \rangle\bigr) + \sum_{j \in \iota} m^{(2)}_j \bigl(H_j(p^{(2)}_j) - H_j(p^{(1)}_j) + \langle Q_j(p^{(2)}_j), p^{(1)}_j - p^{(2)}_j \rangle\bigr) - \sum_{i \in \iota} \bigl(F_i(m^{(1)}) - F_i(m^{(2)})\bigr)(m^{(1)}_i - m^{(2)}_i),$$
     where $p^{(r)}_j = \Delta_j u^{(r)}(t)$ and $Q_j(p) = -\nabla H_j(p)$.
   - By convexity of $H_j$, the first two sums are nonpositive ($\le 0$), and by the Lasry–Lions monotonicity condition (`GPV` Eq. (1.22), p. 13)
     $$\sum_{i \in \iota} \bigl(F_i(m^{(1)}) - F_i(m^{(2)})\bigr)(m^{(1)}_i - m^{(2)}_i) \ge 0,$$
     integrating from $0$ to $T$ (with $\tilde m(0) = 0$ and monotone terminal cost $u_T$) forces all nonnegative terms to vanish, yielding $m^{(1)} = m^{(2)}$ and $u^{(1)} = u^{(2)}$.
   - In the stationary ergodic problem, the same algebraic cross-testing identity with $\sum_i (m^{(1)}_i - m^{(2)}_i) \overline{H}^{(r)} = 0$ directly proves $m^{(1)} = m^{(2)}$ and $\overline{H}^{(1)} = \overline{H}^{(2)}$.

5. **Potential Finite-State MFGs, First-Order Energy Estimates, and Hamiltonian Conservation (`GPV` Chapter 6 §6.2 Propositions 6.3 & 6.6 pp. 62–64, §6.7 Proposition 6.14 p. 67; `gomes2011`; `gomesContinuousTimeFinite2013` §7; `GF`)**:
   - When the coupling is a gradient on the simplex, $F_i(m) = \frac{\partial \Phi}{\partial m_i}(m)$ for a $C^1$ convex potential $\Phi : \Delta(\iota) \to \mathbb{R}$, stationary and variational equilibria correspond to minimizers of the convex energy functional on the compact simplex $\Delta(\iota)$, characterized by the first-order variational inequality $\sum_{i \in \iota} \nabla_i \mathcal{E}(m^*) (\nu_i - m^*_i) \ge 0$ for all $\nu \in \Delta(\iota)$.
   - In continuous time, along any smooth solution $(u, m)$ of an autonomous potential finite-state MFG, the total Hamiltonian
     $$\mathcal{H}(t) := \sum_{i \in \iota} m_i(t) H_i(\Delta_i u(t)) - \Phi(m(t))$$
     is conserved: $\frac{d}{dt} \mathcal{H}(t) = 0$ (`GPV` Proposition 6.14, Eq. (6.17), p. 67).

6. **Existence of Equilibria (`GPV` Chapter 10, Theorems 10.1 & 10.2, pp. 91–94; `gomesDiscreteTimeFinite2010` Theorem 1; `gomesContinuousTimeFinite2013` Theorem 1; `FerreiraGomesUcer2025` finite-state counterpart)**:
   - *Monotone Variational Inequality Route (Stationary & Discrete-Time)*: When the MFG system (or regularized/discounted system as in `FerreiraGomesUcer2025`) is cast as a monotone variational inequality on a compact convex subset of a finite-dimensional space (such as $\Delta(\iota)$ or $(\iota \to \mathbb{R}) \times \Delta(\iota)$), existence follows directly from the Debrunner–Flor / Browder–Minty theorems already proved in `lean/AnalysisBase/Monotone/VariationalInequality.lean`—requiring **no Brouwer or Kakutani fixed-point theorem**.
   - *Contraction Fixed-Point Route (Short-Horizon ODEs & Strongly Discounted Stationary)*: For small time horizon $T > 0$ or sufficiently large discount/damping, the forward-backward best-response map $\Phi : C([0, T], \Delta(\iota)) \to C([0, T], \Delta(\iota))$ (or $\Delta(\iota) \to \Delta(\iota)$) is a strict contraction by Grönwall's inequality (`Mathlib/Analysis/ODE/Gronwall.lean`) and has a unique fixed point by Banach's contraction mapping theorem (`Mathlib/Topology/MetricSpace/Contracting.lean`).
   - *General Non-Monotone Arbitrary-Horizon Route*: Requires Brouwer's fixed-point theorem on $\Delta(\iota)^N$ (`gomesDiscreteTimeFinite2010`) or Schauder's fixed-point theorem via Arzelà–Ascoli on $C([0, T], \Delta(\iota))$ (`GPV` Chapter 10, pp. 91–94), neither of which is currently in Mathlib v4.35.0.

---

## 2. What Mathlib v4.35.0 and `lean/` Already Have

### 2.1 Probability Simplex in `ι → ℝ`

- **Important Mathlib v4.35.0 deprecation note**: `stdSimplex` in `Mathlib/Analysis/Convex/StdSimplex.lean` is marked `@[deprecated StdSimplex +typeChanged (since := "2026-08-29")]` in favor of the bundled `Finsupp`-based type `Convexity.StdSimplex R M` in `Mathlib/Geometry/Convex/ConvexSpace/Defs.lean` (with compactness in `Mathlib/Geometry/Convex/ConvexSpace/CompactSpaceStdSimplex.lean`).
- **Existing project implementation**: `lean/AnalysisBase/Monotone/VariationalInequality.lean` (lines 33–57) already defines the probability simplex directly as a `Set (ι → ℝ)` and proves its compactness, convexity, and vertex properties:
  - `AnalysisBase.Monotone.simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := { f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 }`
  - `AnalysisBase.Monotone.convex_simplex (ι : Type*) [Fintype ι] : Convex ℝ (simplex ι)`
  - `AnalysisBase.Monotone.single_mem_simplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) : Pi.single i 1 ∈ simplex ι`
  - `AnalysisBase.Monotone.isCompact_simplex (ι : Type*) [Fintype ι] : IsCompact (simplex ι)`
  - `AnalysisBase.Monotone.simplex_subset_convexHull {X : Type*} [AddCommGroup X] [Module ℝ X] {ι : Type*} [Fintype ι] {G : Finset X} (v : ι → X) (hv : ∀ i, v i ∈ G) {w : ι → ℝ} (hw : w ∈ simplex ι) : ∑ i, w i • v i ∈ convexHull ℝ (G : Set X)`
- Defining `MFG.FiniteState.ProbSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ)` (or re-exporting a shared simplex definition) avoids the deprecated `stdSimplex` API while keeping distributions in the concrete normed vector space `ι → ℝ`, where `HasDerivWithinAt`, `HasFDerivAt`, `PiLp`, and `AnalysisBase.Monotone` apply directly without coercions from `Finsupp`.

### 2.2 Monotone Variational Inequalities (`lean/AnalysisBase/Monotone/`)

All of the monotone operator and variational inequality machinery needed for monotone finite-state MFGs is **already proved on `main`**:
- `AnalysisBase.Monotone.IsMonotoneOperator`, `IsCoerciveOperator`, `IsHemicontinuousOperator` (`lean/AnalysisBase/Spec/Monotone/Basic.lean`).
- `AnalysisBase.Monotone.exists_weak_vi_convexHull` (`lean/AnalysisBase/Monotone/VariationalInequality.lean`, line 90): proves the finite-dimensional Debrunner–Flor / Minty variational inequality on `convexHull ℝ (G : Set X)` directly from Sion's minimax theorem (`Sion.exists_isSaddlePointOn`).
- `AnalysisBase.Monotone.exists_weak_vi`, `AnalysisBase.Monotone.strong_vi_of_weak_vi`, and `AnalysisBase.Monotone.exists_strong_vi` (`lean/AnalysisBase/Monotone/VariationalInequality.lean`, lines 186, 281, 315): prove strong variational inequality existence on any nonempty closed convex subset `K` of a reflexive Banach space under monotonicity, hemicontinuity, and coercivity.
- **Key shortcut for `ProbSimplex ι`**: Because `ProbSimplex ι` is bounded (`isCompact_simplex.isBounded`), `Bornology.cobounded X ⊓ 𝓟 (ProbSimplex ι) = ⊥`, so `IsCoerciveOperator (ProbSimplex ι) A` holds vacuously for **every** operator `A` on `ProbSimplex ι`! Even simpler, `ProbSimplex ι` is the convex hull of the finite set of basis vectors `{Pi.single i 1 | i : ι}`, so `exists_weak_vi_convexHull` followed by `strong_vi_of_weak_vi` gives a 30-line proof of strong variational inequality existence on `ProbSimplex ι` in `ι → ℝ` without needing reflexive `PiLp 2` transport or Brouwer's fixed-point theorem.
- `AnalysisBase.Monotone.existsUnique_stampacchia` (`lean/AnalysisBase/Monotone/Stampacchia.lean`, line 59): Stampacchia existence and uniqueness for strongly monotone Lipschitz operators on Hilbert spaces.

### 2.3 Convex Analysis, Subgradients, and Compact Optimization (`Mathlib` & `lean/AnalysisBase/Convex/`)

- Compact optimization and minimax in Mathlib:
  - `IsCompact.exists_isMinOn`, `IsCompact.exists_isMaxOn` (`Mathlib/Topology/Order/Compact.lean`)
  - `LowerSemicontinuousOn.exists_isMinOn` (`Mathlib/Topology/Semicontinuity/Basic.lean`)
  - `Sion.minimax`, `Sion.exists_isSaddlePointOn` (`Mathlib/Topology/Sion.lean`)
- Checked convex analysis in `lean/AnalysisBase/Convex/`:
  - `AnalysisBase.Convex.IsSubgradientAt`, `AnalysisBase.Convex.subdifferential`, `AnalysisBase.Convex.fenchelConjugate`, `AnalysisBase.Convex.biconjugate` (`lean/AnalysisBase/Spec/Convex/Basic.lean`)
  - `AnalysisBase.Convex.fenchel_moreau`, `AnalysisBase.Convex.biconjugate_eq_of_closed_convex` (`lean/AnalysisBase/Convex/Duality.lean`)
  - `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`, `AnalysisBase.Convex.contDiff_of_continuous_subgradient` (`lean/AnalysisBase/Convex/Subgradient.lean`): proves $C^1$ regularity of convex Hamiltonians with continuous subgradients.

### 2.4 Ordinary Differential Equations, Grönwall's Inequality, and FTC (`Mathlib`)

- **Picard–Lindelöf Existence**: `Mathlib/Analysis/ODE/PicardLindelof.lean`
  - `IsPicardLindelof`
  - `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`
  - `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`
- **ODE Uniqueness and Grönwall Bounds**: `Mathlib/Analysis/ODE/Gronwall.lean` and `Mathlib/Analysis/ODE/ExistUnique.lean`
  - `gronwallBound`, `norm_le_gronwallBound_of_norm_deriv_right_le`, `le_gronwallBound_of_liminf_deriv_right_le`
  - `dist_le_of_trajectories_ODE`, `dist_le_of_approx_trajectories_ODE`
  - `ODE_solution_unique`, `ODE_solution_unique_of_mem_Icc`, `ODE_solution_unique_univ`
- **Fundamental Theorem of Calculus for Interval Integrals**: `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`
  - `intervalIntegral.integral_eq_sub_of_hasDerivAt`
  - `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`
  - `intervalIntegral.integral_eq_sub_of_hasDerivWithinAt`

### 2.5 Fixed-Point and Compactness Tools (`Mathlib`)

- **Banach Contraction Mapping Theorem**: `Mathlib/Topology/MetricSpace/Contracting.lean`
  - `ContractingWith`, `ContractingWith.fixedPoint`, `ContractingWith.fixedPoint_isFixedPt`, `ContractingWith.fixedPoint_unique`, `ContractingWith.exists_fixedPoint'`
- **Arzelà–Ascoli Compactness**: `Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean`
  - `BoundedContinuousFunction.arzela_ascoli`, `BoundedContinuousFunction.arzela_ascoli₁`, `BoundedContinuousFunction.arzela_ascoli₂`
- **Not in Mathlib v4.35.0**: Brouwer's fixed-point theorem, Schauder's fixed-point theorem, and Kakutani's fixed-point theorem are not present in Mathlib v4.35.0. All deliverables below are designed so that Groups 1–5 require **none** of these missing fixed-point theorems.

---

## 3. Proposed Lean 4 Statements (Verified with `lake env lean`)

All definitions and theorem statements below have been compiled together in a standalone scratch file against the pinned toolchain (`leanprover/lean4:v4.35.0`) using `lake env lean` with zero errors.

### 3.1 Proposed New `Spec/` Definitions (`lean/MFG/Spec/FiniteState/Basic.lean`)

> **Owner Approval Flag**: Per `AGENTS.md` and `plan.md`, all definitions in `lean/MFG/Spec/` are part of the challenge contract and require owner approval before creation or modification.

```lean
import Mathlib

open scoped BigOperators
open Set Filter

namespace MFG.FiniteState

/-- The probability simplex on a finite state space `ι`, viewed as a subset of `ι → ℝ`. -/
def ProbSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  { m | (∀ i, 0 ≤ m i) ∧ ∑ i, m i = 1 }

/-- The state-indexed finite difference vector `(Δ_i u)_j = u j - u i`. -/
def stateDiff {ι : Type*} (u : ι → ℝ) (i : ι) : ι → ℝ :=
  fun j => u j - u i

/-- A matrix `Q : ι → ι → ℝ` is a Markov transition rate matrix (infinitesimal generator) if its
off-diagonal entries are nonnegative and every row sums to zero. -/
def IsMarkovRateMatrix {ι : Type*} [Fintype ι] (Q : ι → ι → ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 0

/-- A matrix `P : ι → ι → ℝ` is a discrete-time row-stochastic Markov transition kernel if each
row belongs to `ProbSimplex ι`. -/
def IsMarkovKernel {ι : Type*} [Fintype ι] (P : ι → ι → ℝ) : Prop :=
  ∀ i, P i ∈ ProbSimplex ι

/-- A trajectory `m : ℝ → ι → ℝ` solves the forward Kolmogorov (Markov master) ODE on `[0, T]`
with rate family `Q : ℝ → ι → ι → ℝ` and initial distribution `m₀`. -/
def IsKolmogorovSolution {ι : Type*} [Fintype ι]
    (Q : ℝ → ι → ι → ℝ) (m₀ : ι → ℝ) (T : ℝ) (m : ℝ → ι → ℝ) : Prop :=
  m 0 = m₀ ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
    HasDerivWithinAt (fun s => m s i) (∑ j, m t j * Q t j i) (Icc 0 T) t)

/-- A pair `(u, m)` of trajectories `ℝ → ι → ℝ` solves the continuous-time finite-state
mean-field game ODE system on `[0, T]` with state-dependent Hamiltonians
`H : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ℝ`, effective transition rates
`Q : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ι → ℝ`, initial distribution `m₀`, and terminal cost
`uT : (ι → ℝ) → ι → ℝ`. -/
def IsFiniteStateMFGSolution {ι : Type*} [Fintype ι]
    (H : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ℝ)
    (Q : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (m₀ : ι → ℝ) (uT : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (u m : ℝ → ι → ℝ) : Prop :=
  m 0 = m₀ ∧
  u T = uT (m T) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
    HasDerivWithinAt (fun s => u s i) (H t i (stateDiff (u t) i) (m t)) (Icc 0 T) t) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
    HasDerivWithinAt (fun s => m s i)
      (∑ j, m t j * Q t j (stateDiff (u t) j) (m t) i) (Icc 0 T) t)

/-- A triple `(u, m, Hbar)` solves the stationary ergodic finite-state mean-field game system
with reduced Hamiltonians `H : ι → (ι → ℝ) → ℝ`, transition rates
`Q : ι → (ι → ℝ) → ι → ℝ`, and coupling `F : (ι → ℝ) → ι → ℝ`. -/
def IsStationaryErgodicMFGSolution {ι : Type*} [Fintype ι]
    (H : ι → (ι → ℝ) → ℝ) (Q : ι → (ι → ℝ) → ι → ℝ)
    (F : (ι → ℝ) → ι → ℝ)
    (u m : ι → ℝ) (Hbar : ℝ) : Prop :=
  m ∈ ProbSimplex ι ∧
  (∀ i, H i (stateDiff u i) = F m i + Hbar) ∧
  (∀ i, ∑ j, m j * Q j (stateDiff u j) i = 0)

/-- A pair `(u, m)` solves the stationary discounted (`β > 0`) finite-state mean-field game system
with reduced Hamiltonians `H : ι → (ι → ℝ) → ℝ`, transition rates
`Q : ι → (ι → ℝ) → ι → ℝ`, coupling `F : (ι → ℝ) → ι → ℝ`, and reference measure `m₀`. -/
def IsStationaryDiscountedMFGSolution {ι : Type*} [Fintype ι]
    (β : ℝ) (H : ι → (ι → ℝ) → ℝ) (Q : ι → (ι → ℝ) → ι → ℝ)
    (F : (ι → ℝ) → ι → ℝ) (m₀ : ι → ℝ)
    (u m : ι → ℝ) : Prop :=
  m ∈ ProbSimplex ι ∧
  (∀ i, β * u i + H i (stateDiff u i) = F m i) ∧
  (∀ i, β * (m i - m₀ i) = ∑ j, m j * Q j (stateDiff u j) i)

/-- A triple `(u, m, P)` on horizon `N : ℕ` solves the discrete-time finite-state mean-field game
system (`gomesDiscreteTimeFinite2010` §2) with running transition cost
`c : ℕ → ι → (ι → ℝ) → (ι → ℝ) → ℝ`, initial distribution `m₀`, and terminal cost `uN`. -/
def IsDiscreteTimeMFGSolution {ι : Type*} [Fintype ι]
    (N : ℕ) (c : ℕ → ι → (ι → ℝ) → (ι → ℝ) → ℝ)
    (m₀ : ι → ℝ) (uN : (ι → ℝ) → ι → ℝ)
    (u m : ℕ → ι → ℝ) (P : ℕ → ι → ι → ℝ) : Prop :=
  m 0 = m₀ ∧
  u N = uN (m N) ∧
  (∀ k < N, IsMarkovKernel (P k)) ∧
  (∀ k < N, ∀ i,
    u k i = c k i (P k i) (m k) + ∑ j, P k i j * u (k + 1) j ∧
    ∀ p ∈ ProbSimplex ι,
      u k i ≤ c k i p (m k) + ∑ j, p j * u (k + 1) j) ∧
  (∀ k < N, ∀ j, m (k + 1) j = ∑ i, m k i * P k i j)

/-- Lasry–Lions monotonicity condition on `K : Set (ι → ℝ)` for a finite-state coupling
`F : (ι → ℝ) → ι → ℝ`. -/
def IsLasryLionsMonotoneOn {ι : Type*} [Fintype ι]
    (K : Set (ι → ℝ)) (F : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ ⦃m₁⦄, m₁ ∈ K → ∀ ⦃m₂⦄, m₂ ∈ K →
    0 ≤ ∑ i, (F m₁ i - F m₂ i) * (m₁ i - m₂ i)

/-- Strict Lasry–Lions monotonicity on `K : Set (ι → ℝ)` for a finite-state coupling
`F : (ι → ℝ) → ι → ℝ`. -/
def IsStrictlyLasryLionsMonotoneOn {ι : Type*} [Fintype ι]
    (K : Set (ι → ℝ)) (F : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ ⦃m₁⦄, m₁ ∈ K → ∀ ⦃m₂⦄, m₂ ∈ K → m₁ ≠ m₂ →
    0 < ∑ i, (F m₁ i - F m₂ i) * (m₁ i - m₂ i)

end MFG.FiniteState
```

### 3.2 Compiled Theorem Statements Across the Deliverable Groups

```lean
namespace MFG.FiniteState

/-! ### Group 1: Probability Simplex & Forward Kolmogorov Evolution (`MFG/FiniteState`) -/

/-- The probability simplex `ProbSimplex ι` is compact and convex. -/
theorem isCompact_and_convex_probSimplex (ι : Type*) [Fintype ι] :
    IsCompact (ProbSimplex ι) ∧ Convex ℝ (ProbSimplex ι) := by
  sorry

/-- Discrete-time Markov pushforward preserves `ProbSimplex ι`. -/
theorem markovKernel_pushforward_mem_probSimplex {ι : Type*} [Fintype ι]
    {P : ι → ι → ℝ} (hP : IsMarkovKernel P) {m : ι → ℝ} (hm : m ∈ ProbSimplex ι) :
    (fun j => ∑ i, m i * P i j) ∈ ProbSimplex ι := by
  sorry

/-- Adjoint (weak) generator identity for a Markov rate matrix (`GPV` Eq. (1.16) counterpart):
for any distribution `m` and test vector `φ : ι → ℝ`, the Kolmogorov pairing equals the
state-difference pairing. -/
theorem sum_mul_markovRateMatrix_eq_sum_stateDiff {ι : Type*} [Fintype ι]
    {Q : ι → ι → ℝ} (hQ : IsMarkovRateMatrix Q) (m φ : ι → ℝ) :
    ∑ i, (∑ j, m j * Q j i) * φ i =
      ∑ j, m j * ∑ i, Q j i * stateDiff φ j i := by
  sorry

/-- Mass conservation for the forward Kolmogorov ODE (`GPV` Proposition 4.1 counterpart): if `Q t`
has zero row sums at every `t ∈ [0, T]`, then the total mass `∑ i, m t i` is constant on `[0, T]`. -/
theorem kolmogorov_sum_eq_initial {ι : Type*} [Fintype ι]
    {Q : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {m : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hSol : IsKolmogorovSolution Q m₀ T m)
    (hRow : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, ∑ i, Q t j i = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∑ i, m t i = ∑ i, m₀ i := by
  sorry

/-- Simplex invariance for the forward Kolmogorov ODE (`GPV` Propositions 4.1 & 4.3 counterpart):
if `m₀ ∈ ProbSimplex ι`, `Q t` is a Markov rate matrix on `[0, T]`, and `m` solves the Kolmogorov
ODE with nonnegative components, then `m t ∈ ProbSimplex ι` for all `t ∈ [0, T]`. -/
theorem kolmogorov_mem_probSimplex {ι : Type*} [Fintype ι]
    {Q : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {m : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hm₀ : m₀ ∈ ProbSimplex ι)
    (hSol : IsKolmogorovSolution Q m₀ T m)
    (hQ : ∀ t ∈ Icc (0 : ℝ) T, IsMarkovRateMatrix (Q t))
    (hNonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, 0 ≤ m t i)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    m t ∈ ProbSimplex ι := by
  sorry

/-! ### Group 2: Verification Theorems for Finite-State Optimal Control (`MFG/FiniteState`) -/

/-- Discrete-time Bellman verification theorem (`gomesDiscreteTimeFinite2010` §2): if `u` satisfies
the backward Bellman inequality against a Markov kernel sequence `α` and `m` evolves forward under
`α`, then `∑ i, m 0 i * u 0 i` lower-bounds the total expected cost. -/
theorem discrete_time_verification_le_cost {ι : Type*} [Fintype ι]
    {N : ℕ} {c : ℕ → ι → (ι → ℝ) → ℝ} {u m : ℕ → ι → ℝ} {α : ℕ → ι → ι → ℝ}
    (hα : ∀ k < N, IsMarkovKernel (α k))
    (hm_nonneg : ∀ k ≤ N, ∀ i, 0 ≤ m k i)
    (hm_step : ∀ k < N, ∀ j, m (k + 1) j = ∑ i, m k i * α k i j)
    (hu_le : ∀ k < N, ∀ i, u k i ≤ c k i (α k i) + ∑ j, α k i j * u (k + 1) j) :
    ∑ i, m 0 i * u 0 i ≤
      (∑ k ∈ Finset.range N, ∑ i, m k i * c k i (α k i)) + ∑ i, m N i * u N i := by
  sorry

/-- Verification lower bound for continuous-time finite-state optimal control (`GPV` Theorem 1.1
finite-state counterpart / `gomesContinuousTimeFinite2013` Proposition 1): if `u` solves the
backward Hamilton–Jacobi ODE `u'_i(t) = H_i(t, Δ_i u(t))` on `[0, T]` and `H_i` satisfies the
Legendre–Fenchel inequality `H_i(t, p) + L_i(t, α) + ∑ j, α_j p_j ≥ 0` for every admissible
transition rate `α`, then along any Kolmogorov trajectory `m` driven by Markov rate matrices `α t`,
the initial expected value `∑ i, m₀ i * u 0 i` is bounded above by the running plus terminal cost. -/
theorem verification_le_cost_of_hj_solution {ι : Type*} [Fintype ι]
    {H : ℝ → ι → (ι → ℝ) → ℝ} {L : ℝ → ι → (ι → ℝ) → ℝ}
    {α : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      HasDerivWithinAt (fun s => u s i) (H t i (stateDiff (u t) i)) (Icc 0 T) t)
    (hm : IsKolmogorovSolution α m₀ T m)
    (hα : ∀ t ∈ Icc (0 : ℝ) T, IsMarkovRateMatrix (α t))
    (hm_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, 0 ≤ m t i)
    (hFenchel : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      0 ≤ H t i (stateDiff (u t) i) + L t i (α t i) + ∑ j, α t i j * stateDiff (u t) i j)
    (hCont : ContinuousOn (fun t => ∑ i, m t i * u t i) (Icc 0 T))
    (hCostInt : IntervalIntegrable
      (fun t => ∑ i, m t i * L t i (α t i)) MeasureTheory.volume 0 T)
    (hPairInt : IntervalIntegrable
      (fun t => ∑ i, (m t i * H t i (stateDiff (u t) i) +
        (∑ j, m t j * α t j i) * u t i)) MeasureTheory.volume 0 T) :
    ∑ i, m₀ i * u 0 i ≤
      (∫ t in (0 : ℝ)..T, ∑ i, m t i * L t i (α t i)) + ∑ i, m T i * u T i := by
  sorry

/-! ### Group 3: Lasry–Lions Uniqueness (`MFG/Uniqueness` & `MFG/FiniteState`) -/

/-- Stationary ergodic Lasry–Lions uniqueness (`GPV` §1.1.5 finite-state counterpart): under
convexity of the Hamiltonians (`Q j p = -∇H_j(p)`) and strict Lasry–Lions monotonicity of `F` on
`ProbSimplex ι`, any two stationary ergodic solutions `(u₁, m₁, Hbar₁)` and `(u₂, m₂, Hbar₂)`
have identical probability distribution `m₁ = m₂` and effective Hamiltonian `Hbar₁ = Hbar₂`. -/
theorem stationary_ergodic_unique_distribution_and_hbar {ι : Type*} [Fintype ι]
    {H : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ} {F : (ι → ℝ) → ι → ℝ}
    {u₁ m₁ u₂ m₂ : ι → ℝ} {Hbar₁ Hbar₂ : ℝ}
    (hSol₁ : IsStationaryErgodicMFGSolution H Q F u₁ m₁ Hbar₁)
    (hSol₂ : IsStationaryErgodicMFGSolution H Q F u₂ m₂ Hbar₂)
    (hRow : ∀ j p, ∑ i, Q j p i = 0)
    (hConvex : ∀ j p₁ p₂,
      H j p₂ - H j p₁ + ∑ i, Q j p₁ i * (p₂ i - p₁ i) ≥ 0)
    (hMono : IsStrictlyLasryLionsMonotoneOn (ProbSimplex ι) F) :
    m₁ = m₂ ∧ Hbar₁ = Hbar₂ := by
  sorry

/-- Discrete-time Lasry–Lions uniqueness (`gomesDiscreteTimeFinite2010` Theorem 2): under strict
optimality of the single-step transition minimizer and Lasry–Lions monotonicity of `F k` and `uN`,
any two discrete-time MFG solutions `(u₁, m₁, P₁)` and `(u₂, m₂, P₂)` satisfy `m₁ k = m₂ k` and
`u₁ k = u₂ k` for all `k ≤ N`. -/
theorem discrete_time_mfg_unique_of_lasryLions {ι : Type*} [Fintype ι]
    {N : ℕ} {c₀ : ℕ → ι → (ι → ℝ) → ℝ} {F : ℕ → (ι → ℝ) → ι → ℝ}
    {m₀ : ι → ℝ} {uN : (ι → ℝ) → ι → ℝ}
    {u₁ m₁ u₂ m₂ : ℕ → ι → ℝ} {P₁ P₂ : ℕ → ι → ι → ℝ}
    (hSol₁ : IsDiscreteTimeMFGSolution N (fun k i p m => c₀ k i p + F k m i) m₀ uN u₁ m₁ P₁)
    (hSol₂ : IsDiscreteTimeMFGSolution N (fun k i p m => c₀ k i p + F k m i) m₀ uN u₂ m₂ P₂)
    (hm₀ : m₀ ∈ ProbSimplex ι)
    (hStrictMin : ∀ k < N, ∀ i, ∀ p₁ ∈ ProbSimplex ι, ∀ p₂ ∈ ProbSimplex ι, ∀ w : ι → ℝ,
      p₁ ≠ p₂ →
      (∀ q ∈ ProbSimplex ι, c₀ k i p₁ + ∑ j, p₁ j * w j ≤ c₀ k i q + ∑ j, q j * w j) →
      c₀ k i p₁ + ∑ j, p₁ j * w j < c₀ k i p₂ + ∑ j, p₂ j * w j)
    (hMonoF : ∀ k < N, IsLasryLionsMonotoneOn (ProbSimplex ι) (F k))
    (hMonoN : IsLasryLionsMonotoneOn (ProbSimplex ι) uN) :
    (∀ k ≤ N, m₁ k = m₂ k) ∧ (∀ k ≤ N, u₁ k = u₂ k) := by
  sorry

/-- Continuous-time Lasry–Lions duality identity and uniqueness (`GPV` Theorem 1.3 /
`gomesContinuousTimeFinite2013` Theorem 2): if `(u₁, m₁)` and `(u₂, m₂)` solve the continuous-time
finite-state MFG system on `[0, T]` with separated Hamiltonian `H t i p m = H₀ t i p - F t m i`,
strictly convex `H₀`, and Lasry–Lions monotone `F t` and `uT`, then `m₁ t = m₂ t` and `u₁ t = u₂ t`
for all `t ∈ [0, T]`. -/
theorem continuous_time_mfg_unique_of_lasryLions {ι : Type*} [Fintype ι]
    {H₀ : ℝ → ι → (ι → ℝ) → ℝ} {Q : ℝ → ι → (ι → ℝ) → ι → ℝ}
    {F : ℝ → (ι → ℝ) → ι → ℝ} {m₀ : ι → ℝ} {uT : (ι → ℝ) → ι → ℝ} {T : ℝ}
    {u₁ m₁ u₂ m₂ : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hSol₁ : IsFiniteStateMFGSolution
      (fun t i p m => H₀ t i p - F t m i) (fun t i p _ => Q t i p) m₀ uT T u₁ m₁)
    (hSol₂ : IsFiniteStateMFGSolution
      (fun t i p m => H₀ t i p - F t m i) (fun t i p _ => Q t i p) m₀ uT T u₂ m₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) T, m₁ t ∈ ProbSimplex ι)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) T, m₂ t ∈ ProbSimplex ι)
    (hRow : ∀ t ∈ Icc (0 : ℝ) T, ∀ j p, ∑ i, Q t j p i = 0)
    (hConvex : ∀ t ∈ Icc (0 : ℝ) T, ∀ j p₁ p₂,
      H₀ t j p₂ - H₀ t j p₁ + ∑ i, Q t j p₁ i * (p₂ i - p₁ i) ≥ 0)
    (hStrictConvex : ∀ t ∈ Icc (0 : ℝ) T, ∀ j p₁ p₂,
      H₀ t j p₂ - H₀ t j p₁ + ∑ i, Q t j p₁ i * (p₂ i - p₁ i) = 0 →
      Q t j p₁ = Q t j p₂)
    (hMonoF : ∀ t ∈ Icc (0 : ℝ) T, IsStrictlyLasryLionsMonotoneOn (ProbSimplex ι) (F t))
    (hMonoT : IsLasryLionsMonotoneOn (ProbSimplex ι) uT)
    (hCont : ContinuousOn
      (fun t => ∑ i, (u₁ t i - u₂ t i) * (m₁ t i - m₂ t i)) (Icc 0 T))
    (hInt : IntervalIntegrable
      (fun t => ∑ i, ((H₀ t i (stateDiff (u₁ t) i) - F t (m₁ t) i -
          (H₀ t i (stateDiff (u₂ t) i) - F t (m₂ t) i)) * (m₁ t i - m₂ t i) +
        (u₁ t i - u₂ t i) * (∑ j, m₁ t j * Q t j (stateDiff (u₁ t) j) i -
          ∑ j, m₂ t j * Q t j (stateDiff (u₂ t) j) i)))
      MeasureTheory.volume 0 T) :
    (∀ t ∈ Icc (0 : ℝ) T, m₁ t = m₂ t) ∧ (∀ t ∈ Icc (0 : ℝ) T, u₁ t = u₂ t) := by
  sorry

/-! ### Group 4: Potential Finite-State MFGs & Hamiltonian Conservation (`MFG/Potential`) -/

/-- Existence and first-order variational inequality for a potential finite-state MFG on the
probability simplex (`gomes2011`, `gomesContinuousTimeFinite2013` §7): every continuous potential
`Φ : (ι → ℝ) → ℝ` with directional derivative `∑ i, F m i * (ν i - m i)` along simplex chords
attains its minimum on `ProbSimplex ι` at some `m* ∈ ProbSimplex ι` satisfying the variational
inequality `∑ i, F m* i * (ν i - m* i) ≥ 0` for all `ν ∈ ProbSimplex ι`. -/
theorem exists_potential_minimizer_and_vi {ι : Type*} [Fintype ι] [Nonempty ι]
    {Φ : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ι → ℝ}
    (hCont : ContinuousOn Φ (ProbSimplex ι))
    (hDiff : ∀ m ∈ ProbSimplex ι, ∀ ν ∈ ProbSimplex ι,
      HasDerivWithinAt (fun s : ℝ => Φ (m + s • (ν - m)))
        (∑ i, F m i * (ν i - m i)) (Icc 0 1) 0) :
    ∃ m_star ∈ ProbSimplex ι,
      IsMinOn Φ (ProbSimplex ι) m_star ∧
      ∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, F m_star i * (ν i - m_star i) := by
  sorry

/-- Conservation of the total Hamiltonian in continuous-time potential finite-state MFGs
(`GPV` Proposition 6.14 finite-state counterpart / `gomesContinuousTimeFinite2013` Proposition 7):
along any smooth solution `(u, m)` of an autonomous potential finite-state MFG system where
`F m = ∇Φ(m)` and `Q j p = -∇H₀_j(p)`, the total Hamiltonian energy
`t ↦ ∑ i, m t i * H₀ i (stateDiff (u t) i) - Φ (m t)` has zero time derivative on `[0, T]`. -/
theorem hasDerivWithinAt_totalHamiltonian_zero {ι : Type*} [Fintype ι]
    {H₀ : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ}
    {Φ : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ι → ℝ}
    {m₀ : ι → ℝ} {uT : (ι → ℝ) → ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ}
    (hSol : IsFiniteStateMFGSolution
      (fun _ i p μ => H₀ i p - F μ i) (fun _ i p _ => Q i p) m₀ uT T u m)
    (hRow : ∀ j p, ∑ i, Q j p i = 0)
    (hChainH : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      HasDerivWithinAt (fun s => H₀ i (stateDiff (u s) i))
        (-∑ j, Q i (stateDiff (u t) i) j *
          stateDiff (fun k => H₀ k (stateDiff (u t) k) - F (m t) k) i j) (Icc 0 T) t)
    (hChainΦ : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => Φ (m s))
        (∑ i, F (m t) i * (∑ j, m t j * Q j (stateDiff (u t) j) i)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (fun s => (∑ i, m s i * H₀ i (stateDiff (u s) i)) - Φ (m s)) 0 (Icc 0 T) t := by
  sorry

/-! ### Group 5: Existence via Monotone VI & Contraction Fixed Point (`MFG/FiniteState`) -/

/-- Existence of a stationary / discrete-time monotone finite-state equilibrium on the probability
simplex via `AnalysisBase.Monotone.exists_weak_vi_convexHull` and `strong_vi_of_weak_vi`
(requiring no Brouwer fixed-point theorem): for any continuous monotone operator
`A : (ι → ℝ) → (ι → ℝ)` on `ProbSimplex ι`, there exists `m* ∈ ProbSimplex ι` such that
`∑ i, A m* i * (ν i - m* i) ≥ 0` for all `ν ∈ ProbSimplex ι`. -/
theorem exists_probSimplex_variational_equilibrium {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : (ι → ℝ) → (ι → ℝ)}
    (hCont : ContinuousOn A (ProbSimplex ι))
    (hMono : IsLasryLionsMonotoneOn (ProbSimplex ι) A) :
    ∃ m_star ∈ ProbSimplex ι,
      ∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, A m_star i * (ν i - m_star i) := by
  sorry

/-- Existence and uniqueness of a fixed-point equilibrium on `ProbSimplex ι` for a contractive
best-response / forward-backward map `Φ : (ι → ℝ) → (ι → ℝ)` (`gomesDiscreteTimeFinite2010`
Theorem 1 contractive regime / discounted stationary regime). -/
theorem existsUnique_probSimplex_fixedPoint_of_contractingWith {ι : Type*} [Fintype ι] [Nonempty ι]
    {Φ : (ι → ℝ) → (ι → ℝ)} {K : NNReal}
    (hMap : MapsTo Φ (ProbSimplex ι) (ProbSimplex ι))
    (hK : K < 1)
    (hLip : ∀ m₁ ∈ ProbSimplex ι, ∀ m₂ ∈ ProbSimplex ι,
      dist (Φ m₁) (Φ m₂) ≤ K * dist m₁ m₂) :
    ∃! m_star, m_star ∈ ProbSimplex ι ∧ Φ m_star = m_star := by
  sorry

end MFG.FiniteState
```

---

## 4. Deliverable Groups and Estimated Line Counts

Each deliverable group below contains 3–5 cohesive results mapped to the chapters in `book/structure.toml` (`MFG/FiniteState`, `MFG/Uniqueness`, `MFG/Potential`). All five groups can be proved using only what is already in Mathlib v4.35.0 and `lean/AnalysisBase/`.

### Group 1: Probability Simplex & Forward Kolmogorov Evolution (`MFG/FiniteState`)
- **Chapter in `book/structure.toml`**: `MFG/FiniteState` ("Finite-State Mean-Field Games")
- **Target files**:
  - `lean/MFG/Spec/FiniteState/Basic.lean` (definitions, owner-approved)
  - `lean/MFG/FiniteState/Kolmogorov.lean`
  - `Challenges/MFG/FiniteState/Kolmogorov.lean`
  - `vault/MFG/FiniteState/` (5 notes)
- **Results (5 theorems)**:
  1. `isCompact_and_convex_probSimplex`: `ProbSimplex ι` is compact and convex (reusing `AnalysisBase.Monotone.isCompact_simplex` and `convex_simplex`).
  2. `markovKernel_pushforward_mem_probSimplex`: Discrete-time Markov kernel pushforward preserves `ProbSimplex ι`.
  3. `sum_mul_markovRateMatrix_eq_sum_stateDiff`: Adjoint (weak) generator identity $\sum_i (\sum_j m_j Q_{ji}) \varphi_i = \sum_j m_j \sum_i Q_{ji} (\varphi_i - \varphi_j)$ (`GPV` Eq. (1.16)).
  4. `kolmogorov_sum_eq_initial`: Mass conservation $\sum_i m_i(t) = \sum_i m_{0,i}$ for solutions of the forward Kolmogorov ODE (`GPV` Proposition 4.1).
  5. `kolmogorov_mem_probSimplex`: Simplex invariance $m(t) \in \text{ProbSimplex }\iota$ for solutions of the forward Kolmogorov ODE (`GPV` Propositions 4.1 & 4.3).
- **Dependencies**: Mathlib `HasDerivWithinAt.sum`, `Convex.is_constant_of_hasDerivWithinAt_eq_zero`, and `AnalysisBase.Monotone.VariationalInequality`.
- **Estimated size**: ~220 lines of Lean (`Spec/` + `lean/` + `Challenges/`).

### Group 2: Verification Theorems for Discrete- and Continuous-Time Finite-State Control (`MFG/FiniteState`)
- **Chapter in `book/structure.toml`**: `MFG/FiniteState` ("Finite-State Mean-Field Games")
- **Target files**:
  - `lean/MFG/FiniteState/Verification.lean`
  - `Challenges/MFG/FiniteState/Verification.lean`
  - `vault/MFG/FiniteState/` (4 notes)
- **Results (4 theorems)**:
  1. `discrete_time_verification_le_cost`: Discrete-time Bellman verification lower bound along any Markov kernel sequence (`gomesDiscreteTimeFinite2010` §2).
  2. `discrete_time_verification_eq_cost`: Equality in the discrete-time Bellman verification theorem for an optimal feedback kernel sequence $P^k$.
  3. `verification_le_cost_of_hj_solution`: Continuous-time verification lower bound along any Kolmogorov trajectory (`GPV` Theorem 1.1 p. 11 / `gomesContinuousTimeFinite2013` Proposition 1).
  4. `verification_eq_cost_of_optimal_feedback`: Continuous-time verification equality when the rate matrix $\alpha(t)$ attains the Legendre–Fenchel equality $H_i(t, \Delta_i u(t)) + L_i(t, \alpha_i(t)) + \langle \alpha_i(t), \Delta_i u(t) \rangle = 0$.
- **Dependencies**: Group 1 (`sum_mul_markovRateMatrix_eq_sum_stateDiff`), `HasDerivWithinAt.mul`, `intervalIntegral.integral_eq_sub_of_hasDerivWithinAt`, and `Finset.sum_range_sub`.
- **Estimated size**: ~260 lines of Lean.

### Group 3: Lasry–Lions Monotonicity and Uniqueness (`MFG/Uniqueness` & `MFG/FiniteState`)
- **Chapters in `book/structure.toml`**: `MFG/Uniqueness` ("Monotonicity and Uniqueness") and `MFG/FiniteState`
- **Target files**:
  - `lean/MFG/Uniqueness/FiniteState.lean`
  - `Challenges/MFG/Uniqueness/FiniteState.lean`
  - `vault/MFG/Uniqueness/` (4 notes)
- **Results (4 theorems)**:
  1. `stationary_ergodic_duality_identity` & `stationary_ergodic_unique_distribution_and_hbar`: Cross-testing duality identity and uniqueness of $(m, \overline{H})$ for the stationary ergodic finite-state MFG system (`GPV` §1.1.4–1.1.5; `gomesContinuousTimeFinite2013` §8).
  2. `stationary_discounted_unique_of_lasryLions`: Uniqueness of $(u, m)$ for the discounted stationary system ($\beta > 0$) under Lasry–Lions monotonicity (`FerreiraGomesUcer2025` finite-state counterpart).
  3. `discrete_time_mfg_unique_of_lasryLions`: Uniqueness of $(u, m)$ for the horizon-$N$ discrete-time finite-state MFG system via telescoping summation (`gomesDiscreteTimeFinite2010` Theorem 2).
  4. `continuous_time_mfg_unique_of_lasryLions`: Uniqueness of $(u, m)$ on $[0, T]$ for the continuous-time finite-state MFG ODE system via $\frac{d}{dt}\sum_i (u_{1,i} - u_{2,i})(m_{1,i} - m_{2,i})$ (`GPV` Theorem 1.3 p. 13; `gomesContinuousTimeFinite2013` Theorem 2).
- **Dependencies**: Group 1 (`sum_mul_markovRateMatrix_eq_sum_stateDiff`), `HasDerivWithinAt.mul`, `intervalIntegral.integral_eq_sub_of_hasDerivWithinAt`, `Finset.sum_eq_zero_iff_of_nonneg`.
- **Estimated size**: ~320 lines of Lean.

### Group 4: Potential Finite-State MFGs & Hamiltonian Conservation (`MFG/Potential`)
- **Chapter in `book/structure.toml`**: `MFG/Potential` ("Potential Mean-Field Games")
- **Target files**:
  - `lean/MFG/Potential/FiniteState.lean`
  - `Challenges/MFG/Potential/FiniteState.lean`
  - `vault/MFG/Potential/` (4 notes)
- **Results (4 theorems)**:
  1. `exists_potential_minimizer_and_vi`: Existence of a minimizer $m^* \in \text{ProbSimplex }\iota$ for any continuous potential $\Phi$ on the simplex, together with the first-order variational inequality $\sum_i F_i(m^*)(\nu_i - m^*_i) \ge 0$ (`gomes2011`; `gomesContinuousTimeFinite2013` §7).
  2. `potential_vi_iff_kkt_on_support`: Equivalence between the simplex variational inequality $\sum_i F_i(m^*)(\nu_i - m^*_i) \ge 0$ ($\forall \nu \in \text{ProbSimplex }\iota$) and the KKT condition $F_i(m^*) = \lambda$ on $\{i \mid m^*_i > 0\}$ with $F_i(m^*) \ge \lambda$ on $\{i \mid m^*_i = 0\}$, where $\lambda = \sum_j m^*_j F_j(m^*)$.
  3. `hasDerivWithinAt_totalHamiltonian_zero`: Zero time derivative of the total Hamiltonian $\mathcal{H}(t) = \sum_i m_i(t) H_{0,i}(\Delta_i u(t)) - \Phi(m(t))$ along smooth solutions of autonomous potential finite-state MFGs (`GPV` Proposition 6.14 p. 67; `gomesContinuousTimeFinite2013` Proposition 7).
  4. `totalHamiltonian_eq_initial`: Conservation $\mathcal{H}(t) = \mathcal{H}(0)$ on $[0, T]$ for autonomous potential finite-state MFGs.
- **Dependencies**: Group 1, `IsCompact.exists_isMinOn`, `HasDerivWithinAt.nonneg_of_isMinOn`.
- **Estimated size**: ~240 lines of Lean.

### Group 5: Existence of Finite-State Equilibria via Monotone VI & Contraction Fixed Point (`MFG/FiniteState`)
- **Chapter in `book/structure.toml`**: `MFG/FiniteState` ("Finite-State Mean-Field Games")
- **Target files**:
  - `lean/MFG/FiniteState/Existence.lean`
  - `Challenges/MFG/FiniteState/Existence.lean`
  - `vault/MFG/FiniteState/` (3 notes)
- **Results (3 theorems)**:
  1. `exists_probSimplex_variational_equilibrium`: Existence of a variational equilibrium $m^* \in \text{ProbSimplex }\iota$ satisfying $\sum_i A_i(m^*)(\nu_i - m^*_i) \ge 0$ ($\forall \nu \in \text{ProbSimplex }\iota$) for any continuous Lasry–Lions monotone map $A : (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R})$, proved directly from `AnalysisBase.Monotone.exists_weak_vi_convexHull` and `strong_vi_of_weak_vi`.
  2. `existsUnique_probSimplex_variational_equilibrium_of_strictMono`: Uniqueness of the simplex variational equilibrium when $A$ is strictly Lasry–Lions monotone (`IsStrictlyLasryLionsMonotoneOn (ProbSimplex ι) A`).
  3. `existsUnique_probSimplex_fixedPoint_of_contractingWith`: Existence and uniqueness of a fixed-point equilibrium $m^* \in \text{ProbSimplex }\iota$ for any contractive best-response map $\Phi : \text{ProbSimplex }\iota \to \text{ProbSimplex }\iota$ (`gomesDiscreteTimeFinite2010` Theorem 1 contractive regime), proved via `ContractingWith.fixedPoint_isFixedPt` on the complete metric subspace `ProbSimplex ι`.
- **Dependencies**: `AnalysisBase.Monotone.VariationalInequality`, `Mathlib/Topology/MetricSpace/Contracting.lean`.
- **Estimated size**: ~200 lines of Lean.

---

## 5. Neutral Notes on Source Imprecisions and Hidden Hypotheses

1. **Dependence on State Differences $\Delta_i u$ and Additive Gauge in Stationary Ergodic Solutions (`GPV` §1.1.4 Eq. (1.21), p. 12; `gomesContinuousTimeFinite2013` §2 & §8)**:
   - In continuous-space PDEs on $\mathbb{T}^d$, the Hamiltonian $H(x, Du)$ automatically vanishes on additive constants because $D(u + c) = Du$. On a finite state space $\iota$, the reduced Hamiltonian at state $i$ must be a function of the difference vector $(\Delta_i u)_j = u_j - u_i$ (or satisfy the shift-invariance hypothesis $H_i(u + c\mathbf{1}) = H_i(u)$), which implies $\sum_{j \in \iota} \frac{\partial H_i}{\partial u_j} = 0$.
   - Furthermore, in the stationary ergodic system $H_i(\Delta_i u) = F_i(m) + \overline{H}$, Lasry–Lions monotonicity uniquely determines $m \in \Delta(\iota)$ and $\overline{H} \in \mathbb{R}$, whereas $\Delta_i u$ is uniquely determined only at states $i \in \operatorname{supp}(m) = \{i \in \iota \mid m_i > 0\}$ (and $u$ itself is determined up to an additive constant on each connected component of the transition graph on $\operatorname{supp}(m)$). Our statement of `stationary_ergodic_unique_distribution_and_hbar` therefore concludes `m₁ = m₂ ∧ Hbar₁ = Hbar₂` rather than `u₁ = u₂`.

2. **Strict Convexity of $H_i$ in Difference Variables vs. Full Vector (`GPV` §1.1.5 Eq. (1.23)–(1.24), p. 13; `gomesContinuousTimeFinite2013` Theorem 2)**:
   - Because $(\Delta_i u)_i = u_i - u_i = 0$, the reduced Hamiltonian $H_i(p)$ only depends on the $|\iota| - 1$ off-diagonal coordinates $\{p_j \mid j \ne i\}$. Consequently, $H_i$ cannot be strictly convex on all of $\iota \to \mathbb{R}$ unless its effective domain is restricted to $\{p : \iota \to \mathbb{R} \mid p_i = 0\}$ or strict convexity is stated via equality in the first-order convexity inequality implying equality of the optimal transition rate row $Q_i(p_1) = Q_i(p_2)$ (which in turn determines $H_i(p_1) = H_i(p_2)$ in the backward ODE). In `continuous_time_mfg_unique_of_lasryLions`, we state `hStrictConvex` in the exact form used by the proof: vanishing of the Bregman divergence $H_{0,j}(p_2) - H_{0,j}(p_1) + \langle Q_j(p_1), p_2 - p_1 \rangle = 0$ implies $Q_j(p_1) = Q_j(p_2)$.

3. **Boundary of the Simplex $\partial \Delta(\iota)$ vs. Interior Optima (`gomes2011`; `gomesDiscreteTimeFinite2010` §3; `gomesContinuousTimeFinite2013` §7)**:
   - Informal derivations of potential MFGs often write the Euler–Lagrange condition on $\Delta(\iota)$ as an unconstrained equality $\frac{\partial \mathcal{E}}{\partial m_i}(m^*) = \lambda$ for all $i \in \iota$. On the boundary where $m^*_i = 0$, the inequality constraint $m_i \ge 0$ activates a nonnegative KKT slack multiplier, so the true necessary and sufficient first-order condition on $\Delta(\iota)$ is the variational inequality $\sum_{i \in \iota} \frac{\partial \mathcal{E}}{\partial m_i}(m^*)(\nu_i - m^*_i) \ge 0$ for all $\nu \in \Delta(\iota)$ (unless an entropy/logarithmic barrier $\sum_i m_i \log m_i$ forces $m^*_i > 0$ for all $i$). Group 4 (`exists_potential_minimizer_and_vi` and `potential_vi_iff_kkt_on_support`) states the exact variational inequality on `ProbSimplex ι` and its KKT characterization on $\operatorname{supp}(m^*)$.

4. **Sign Convention in the Backward Hamilton–Jacobi ODE (`GPV` Eq. (1.6) p. 10 & Eq. (1.18) p. 12)**:
   - Literature sources write the Hamilton–Jacobi equation as $-\dot u_i(t) + H_i(t, \Delta_i u(t)) = F_i(t, m(t))$, which is equivalent to $\dot u_i(t) = H_i(t, \Delta_i u(t)) - F_i(t, m(t))$. Stating `HasDerivWithinAt (fun s => u s i) (H t i (stateDiff (u t) i) (m t)) (Icc 0 T) t` directly in `IsFiniteStateMFGSolution` avoids double negation in `HasDerivWithinAt` and `intervalIntegral` manipulations while remaining algebraically identical to `GPV` Eq. (1.18).

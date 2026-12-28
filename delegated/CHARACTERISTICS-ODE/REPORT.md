# Report for `CHARACTERISTICS-ODE`

## 1. Summary of Results Stated and Proved

Both target results from Lawrence C. Evans, *Partial Differential Equations*, 2nd ed. (`Evans2010.pdf`, PDF page offset `+16`), have been stated in `docs/proposals/CHARACTERISTICS-ODE.md` and proved in full without `sorry` or extra axioms:

1. **`PDEBase.HamiltonJacobi.characteristic_ode_structure`** (`lean/PDEBase/HamiltonJacobi/CharacteristicODE.lean`, proposed note `Characteristic-ODE-Structure`):
   - **Source:** Section 3.2.1, Theorem 1 (*Structure of characteristic ODE*), equations (1) and (11)–(12), printed p. 98 (PDF p. 114).
   - **Content:** On an open set $U \subseteq \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), if $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ is $C^1$ on $\mathbb{R}^n \times \mathbb{R} \times U$ (`ContDiffOn ℝ 1 F (Set.univ ×ˢ Set.univ ×ˢ U)`), $u \in C^2(U)$ (`ContDiffOn ℝ 2 u U`) solves $F(Du(y), u(y), y) = 0$ for all $y \in U$, $p(r) = Du(x(r))$ and $z(r) = u(x(r))$ whenever $x(r) \in U$, and at $s$ with $x(s) \in U$ the curve $x$ satisfies $\dot{x}(s) = D_p F(p(s), z(s), x(s))$, then $\dot{p}(s) = -D_x F(p(s), z(s), x(s)) - D_z F(p(s), z(s), x(s))\,p(s)$, $\dot{z}(s) = \langle D_p F(p(s), z(s), x(s)), p(s) \rangle$, and $F(p(s), z(s), x(s)) = 0$.
   - **Proof method:** Coordinate-free multivariable chain rule on $y \mapsto F(\nabla u(y), u(y), y) = 0$ at $x(s) \in U$ combined with symmetry of the second Fréchet derivative (`ContDiffAt.isSymmSndFDerivAt`) and Riesz duality (`InnerProductSpace.toDual` / `innerSL`).

2. **`PDEBase.HamiltonJacobi.envelope_solves_pde`** (`lean/PDEBase/HamiltonJacobi/Envelopes.lean`, proposed note `Envelope-Solves-PDE`):
   - **Source:** Section 3.1.2, Definition and Theorem 1 (*Construction of new solutions*), equations (1) and (10)–(13), printed p. 94 (proof and tangency remark on printed p. 95; PDF pp. 110–111).
   - **Content:** Given open sets $U \subseteq \mathbb{R}^n$ and $A \subseteq \mathbb{R}^m$, a $C^1$ family $u$ on $U \times A$ such that $y \mapsto u(y, a)$ solves $F(D_x u(x, a), u(x, a), x) = 0$ on $U$ for each $a \in A$, and a $C^1$ selector $\varphi : \mathbb{R}^n \to \mathbb{R}^m$ on $U$ with $\varphi(U) \subseteq A$ solving $D_a u(x, \varphi(x)) = 0$ on $U$, any function $v$ agreeing with $x \mapsto u(x, \varphi(x))$ on $U$ is $C^1$ on $U$, has spatial Fréchet derivative $\langle D_x u(x, \varphi(x)), \cdot \rangle$ at every $x \in U$ (so $\nabla v(x) = D_x u(x, \varphi(x))$), and solves $F(\nabla v(x), v(x), x) = 0$ on $U$.

## 2. What Mathlib and `lean/` Already Had

- **Mathlib (`.lake/packages/mathlib`):** Provides `ContDiffOn`, `ContDiffAt`, `HasFDerivAt`, `HasDerivAt`, `HasGradientAt`, `gradient`, `innerSL`, `InnerProductSpace.toDual`, and symmetry of the second Fréchet derivative `ContDiffAt.isSymmSndFDerivAt` (`IsSymmSndFDerivAt`). It has neither the characteristic ODE system for general nonlinear first-order PDEs $F(Du, u, x) = 0$ nor the PDE envelope theorem.
- **Project library (`lean/`):**
  - `lean/PDEBase/Control/EulerLagrange.lean` formalizes Evans §3.3.1 Theorems 1–2 (Euler–Lagrange equations and Legendre transformation to Hamilton's ODEs).
  - `lean/PDEBase/FokkerPlanck/TransportConstant.lean` formalizes Evans §2.1 (constant-coefficient linear transport equations).
  - `lean/PDEBase/HamiltonJacobi/HopfLax*.lean`, `BochnerIdentity.lean`, `HopfCole.lean`, `ClassicalComparison.lean`, and `ViscosityBasics.lean` formalize Evans §3.3.2–§3.3.3, §10.1, and GPV Chapter 3/5 results, using `gradient`, `innerSL`, and `ContDiffAt.isSymmSndFDerivAt`.
  - Neither Evans §3.2.1 Theorem 1 nor Evans §3.1.2 Theorem 1 existed in `lean/`.

## 3. What Is Left Out

Nothing is left out: both assigned theorems are proved completely with exact signature matches against `docs/proposals/CHARACTERISTICS-ODE.md`.

## 4. New Public Definitions (Owner Approval Check)

**None.** No new public `def`, `abbrev`, or `structure` declarations were introduced; both theorems are stated directly using Mathlib primitives.

## 5. Design Choices and Points for Review

- **Non-vacuity of `gradient` vs. `HasFDerivAt`:** In `characteristic_ode_structure`, partial derivatives of $F$ at $(p(s), z(s), x(s))$ are passed via `HasFDerivAt` (`innerSL ℝ dpF`, `dzF • ContinuousLinearMap.id ℝ ℝ`, `innerSL ℝ dxF`) and curve derivatives via `HasDerivAt`, while $Du$ on the open set $U$ is written `gradient u y`, which is guaranteed non-vacuous everywhere on $U$ by `IsOpen U` and `ContDiffOn ℝ 2 u U` (matching `EulerLagrange.lean`, `Verification.lean`, `HopfCole.lean`, and `BochnerIdentity.lean`). Similarly, in `envelope_solves_pde`, `IsOpen U`, `IsOpen A`, and `ContDiffOn ℝ 1 u (U ×ˢ A)` guarantee non-vacuity of `gradient (fun y => u (y, a)) x` for $(x, a) \in U \times A$, the envelope equation (12) is written `HasFDerivAt (fun a => u (x, a)) (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (φ x)`, and the conclusion explicitly includes `HasFDerivAt v (innerSL ℝ (gradient (fun y => u (y, φ x)) x)) x` alongside `ContDiffOn ℝ 1 v U` and `F (gradient v x, v x, x) = 0`.
- **Independent parameter dimension `m` and regularity of `F` in `Envelopes.lean`:** Following the Definition on printed p. 94 ($U \subset \mathbb{R}^n$, $A \subset \mathbb{R}^m$), `envelope_solves_pde` keeps `{n m : ℕ}` independent so both complete-integral envelopes ($m = n$) and general integrals along $C^1$ graphs ($m = n - 1$, p. 95) are covered directly. No regularity hypothesis on `F` is included in `envelope_solves_pde` because the proof only differentiates $v(x) = u(x, \varphi(x))$ and substitutes pointwise into `hu_pde` (adding an unused `ContDiffOn` hypothesis on `F` would trigger Mathlib's `unusedVariables` linter).

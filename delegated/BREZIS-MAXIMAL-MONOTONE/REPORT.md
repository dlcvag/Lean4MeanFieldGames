# Report: `BREZIS-MAXIMAL-MONOTONE` — Maximal Monotone Linear Operators in Hilbert Space

## 1. Summary of Results Stated and Proved

All three target propositions in `TASK.md` from H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, Chapter 7, printed pp. 181–183 and p. 193; PDF pp. 196–198 and p. 208) have been stated and proved in full (implemented and kernel-replayed; no challenges or vault notes created, per task instructions, with proposed note names and exact character-for-character signatures recorded in `docs/proposals/BREZIS-MAXIMAL-MONOTONE.md`):

1. **`lean/AnalysisBase/Monotone/MaximalMonotoneLinear.lean`** (`namespace AnalysisBase.Monotone`):
   - **Brezis Proposition 7.1 (printed p. 181)** — `IsMaximalMonotoneLinear.dense_isClosed_and_resolvent`:
     For a maximal monotone unbounded linear operator `A : H →ₗ.[ℝ] H` on a real Hilbert space `H`:
     - `(a)` `Dense (A.domain : Set H)` ($D(A)$ is dense in $H$);
     - `(b)` `A.IsClosed` ($G(A)$ is closed in $H \times H$, proved via continuity of $(u, f) \mapsto J_1(u + f) - u$);
     - `(c)` for every $\lambda > 0$, `u ↦ (u : H) + lam • A u` is bijective from `A.domain` onto `H`, its two-sided inverse is the continuous linear operator `monotoneResolvent A lam : H →L[ℝ] H`, and `‖monotoneResolvent A lam‖ ≤ 1` (proved via the Banach contraction mapping step for $\lambda > \lambda_0 / 2$ and geometric induction along $(2/3)^n$).
   - **Brezis Proposition 7.2 (printed pp. 182–183)** — `IsMaximalMonotoneLinear.yosidaApprox_properties`:
     For a maximal monotone operator `A : H →ₗ.[ℝ] H` on a real Hilbert space `H`, all seven properties of $J_\lambda = \mathrm{monotoneResolvent}\;A\;\lambda$ and $A_\lambda = \mathrm{yosidaApprox}\;A\;\lambda$:
     - `(a₁)` $\forall v \in H,\; \forall \lambda > 0,\; J_\lambda v \in D(A)$ and $A_\lambda v = A(J_\lambda v)$;
     - `(a₂)` $\forall v \in D(A),\; \forall \lambda > 0,\; A_\lambda v = J_\lambda(A v)$;
     - `(b)` $\forall v \in D(A),\; \forall \lambda > 0,\; \|A_\lambda v\| \le \|A v\|$;
     - `(c)` $\forall v \in H,\; J_\lambda v \to v$ along `𝓝[>] (0 : ℝ)`;
     - `(d)` $\forall v \in D(A),\; A_\lambda v \to A v$ along `𝓝[>] (0 : ℝ)`;
     - `(e)` $\forall v \in H,\; \forall \lambda > 0,\; 0 \le \langle A_\lambda v, v \rangle$;
     - `(f)` $\forall v \in H,\; \forall \lambda > 0,\; \|A_\lambda v\| \le (1 / \lambda) \|v\|$.

2. **`lean/AnalysisBase/Monotone/MaximalMonotoneAdjoint.lean`** (`namespace AnalysisBase.Monotone`):
   - **Brezis Proposition 7.6 (printed p. 193)** — `IsMaximalMonotoneLinear.isSelfAdjoint_of_isFormalAdjoint`:
     Every maximal monotone symmetric unbounded linear operator `A : H →ₗ.[ℝ] H` (`A.IsFormalAdjoint A`) on a real Hilbert space `H` is self-adjoint (`IsSelfAdjoint A`, i.e., `A.adjoint = A`).

---

## 2. What Mathlib and `lean/` Already Had

- **Searched in `lean/`**: Zero existing occurrences of `LinearPMap`, unbounded monotone/accretive operators, monotone resolvents, or Yosida approximations (`lean/AnalysisBase/Monotone/` only covers total dual-valued nonlinear monotone operators `X → StrongDual ℝ X` and bounded Hilbert operators `H → H`).
- **Searched in pinned Mathlib (`v4.35.0`)**:
  - `Mathlib/LinearAlgebra/LinearPMap.lean` and `Mathlib/Topology/Algebra/Module/LinearPMap.lean` provide `LinearPMap` (`H →ₗ.[ℝ] H`), `LinearPMap.graph`, and `LinearPMap.IsClosed`.
  - `Mathlib/Analysis/InnerProductSpace/LinearPMap.lean` provides Hilbert-space symmetry (`LinearPMap.IsFormalAdjoint`), the Hilbert-space unbounded adjoint (`LinearPMap.adjoint`, `LinearPMap.adjoint_isFormalAdjoint`, `LinearPMap.IsFormalAdjoint.le_adjoint`), and `IsSelfAdjoint` (`LinearPMap.instStar`, `LinearPMap.isSelfAdjoint_def`). These are reused directly in `MaximalMonotoneAdjoint.lean` so no custom symmetry or Hilbert-adjoint definition was needed.
  - Mathlib has `_root_.resolvent` in `Mathlib/Algebra/Algebra/Spectrum/Basic.lean` for bounded algebra elements $(\lambda \cdot 1 - a)^{-1}$, but nothing for unbounded monotone/accretive operators, maximal monotone operators, $(I + \lambda A)^{-1}$, Yosida approximations, or Propositions 7.1, 7.2, and 7.6.

---

## 3. What Was Left Out

Nothing was left out: Propositions 7.1, 7.2, and 7.6 are all proved without `sorry` or new axioms.

---

## 4. New Public Definitions (Require Owner Approval)

All four new public definitions live in `lean/AnalysisBase/Monotone/MaximalMonotoneLinear.lean` (never under `Spec/`, per `TASK.md`) and require the owner's approval before promotion to `Spec/` and `vault/`:

1. `AnalysisBase.Monotone.IsMonotoneLinear` — monotonicity `∀ v : A.domain, 0 ≤ ⟪A v, (v : H)⟫` for `A : H →ₗ.[ℝ] H`.
2. `AnalysisBase.Monotone.IsMaximalMonotoneLinear` — `IsMonotoneLinear A ∧ ∀ f : H, ∃ u : A.domain, (u : H) + A u = f`.
3. `AnalysisBase.Monotone.monotoneResolvent` — bundled resolvent $J_\lambda = (I + \lambda A)^{-1} : H \to_{L[\mathbb{R}]} H$ for $\lambda > 0$, taking the junk value `0` when $\lambda \le 0$ or when $I + \lambda A$ has no continuous linear two-sided inverse (mirroring `LinearPMap.adjoint` in Mathlib and `docs/UNBOUNDED_OPERATORS_PLAN.md`).
4. `AnalysisBase.Monotone.yosidaApprox` — bundled Yosida approximation $A_\lambda = \lambda^{-1} \cdot (\mathrm{id}_H - J_\lambda) : H \to_{L[\mathbb{R}]} H$.

(`MaximalMonotoneAdjoint.lean` introduces zero new definitions, reusing Mathlib's `LinearPMap.IsFormalAdjoint` and `IsSelfAdjoint`.)

---

## 5. Design Choices and Points for Owner Review

1. **Naming `monotoneResolvent`**: Mathlib already defines `resolvent` in the `_root_` namespace (`Mathlib/Algebra/Algebra/Spectrum/Basic.lean`) for the spectral resolvent $(r \cdot 1 - a)^{-1}$ on rings/algebras. Naming Brezis's $J_\lambda = (I + \lambda A)^{-1}$ `monotoneResolvent` avoids shadowing `_root_.resolvent`.
2. **Right-hand limits in Proposition 7.2(c)–(d)**: Brezis writes $\lim_{\lambda \to 0} J_\lambda v = v$ and $\lim_{\lambda \to 0} A_\lambda v = A v$ after defining $J_\lambda$ and $A_\lambda$ exclusively for $\lambda > 0$ (p. 182; Remark 2, p. 184). In Lean, where `monotoneResolvent A lam` and `yosidaApprox A lam` take `(lam : ℝ)`, a two-sided limit `𝓝 0` would fail from the left (`lam < 0` gives the junk value `0`), so `(c)` and `(d)` use `𝓝[>] (0 : ℝ)` (`nhdsWithin 0 (Set.Ioi 0)`).
3. **Conjunction packaging vs atomic projections**: Following `Brezis2011-map.csv` rows 133 and 134 and existing Brezis proposals (`FA-ANNIHILATORS.md`, `FA-WEAK-TOPOLOGY.md`, `UNBOUNDED_OPERATORS_PLAN.md`), Proposition 7.1 and Proposition 7.2 are each stated as a single theorem (`IsMaximalMonotoneLinear.dense_isClosed_and_resolvent` and `IsMaximalMonotoneLinear.yosidaApprox_properties`) so each corresponds 1-to-1 to one vault note and book item. If individual projection lemmas are also desired for downstream Hille–Yosida work (Theorem 7.4), they can be extracted as thin projections when promoting to `Spec/` and `vault/`.
4. **Minimal typeclasses on definitions**: `[CompleteSpace H]` is omitted on the four definitions (`IsMonotoneLinear`, `IsMaximalMonotoneLinear`, `monotoneResolvent`, `yosidaApprox`) so elaborating terms never requires synthesizing completeness, while all three theorems assume `[CompleteSpace H]` to match Brezis's Hilbert-space setting (and because completeness is genuinely needed in Proposition 7.1(a), 7.1(c), Proposition 7.2, and `LinearPMap.adjoint` in Proposition 7.6).

---

## 6. Verification Gates Run

- `lake build AnalysisBase.Monotone.MaximalMonotoneLinear AnalysisBase.Monotone.MaximalMonotoneAdjoint check_axioms`: passed with 0 errors and 0 linter warnings.
- `lake exe check_axioms AnalysisBase.Monotone.MaximalMonotoneLinear`: `check_axioms: OK (20 declarations)`.
- `lake exe check_axioms AnalysisBase.Monotone.MaximalMonotoneAdjoint`: `check_axioms: OK (21 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (6859 declarations in 274 modules)`, `check_axioms: OK (6859 declarations)`, `coherence: 430 notes, 0 problems`).

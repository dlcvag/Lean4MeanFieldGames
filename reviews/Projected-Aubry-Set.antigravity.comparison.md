# Fidelity audit: `Projected-Aubry-Set`

- **Note:** `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.projectedAubrySet`
- **Specification module:** `lean/PDEBase/Spec/HamiltonJacobi/AubrySet.lean` (lines 65–68)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Definition 7.32 (`chapter-weakkam.tex`, lines 1510–1516), with owner decisions 1 and 2 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 236–239, 883–884).

## Source definition

Definition 7.32 (`chapter-weakkam.tex`, lines 1510–1516) defines the projected Aubry set corresponding to $P = 0$ as
$$\mathcal{A} = \bigl\{ y \in \mathbb{T}^n : x \mapsto S(x, y) \text{ is a solution to } H(x, Du(x)) = \overline{H}(0) \text{ in } \mathbb{T}^n \bigr\}.$$

## Binder and parameter audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Hamiltonian $H(x, p)$ lifted from $\mathbb{T}^n \times \mathbb{R}^n$ to $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(c : ℝ)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Level parameter $c$ standing in for $\overline{H}(0)$; theorems pin $c = \overline{H}(0)$ via `IsCellConstant H 0 c`. |

## Definition audit

1. **Body:**
   $$\{ y \in \mathbb{R}^n \text{ such that } \mathrm{IsCellSolution}\ H\ 0\ c\ (\lambda x \mapsto \mathrm{periodicMetricSubsolution}\ H\ c\ x\ y) \}.$$
   Since `IsCellSolution H 0 c u` unfolds to `IsStaticViscositySolution Set.univ (fun x _ q => H x (0 + q) - c) u`, this directly expresses that $x \mapsto S(x, y)$ is a viscosity solution of $H(x, Du) = c$ on $\mathbb{R}^n$ (representing $\mathbb{T}^n$). Continuity of $S(\cdot, y)$ holds automatically at $c = \overline{H}(0)$ under `IsPeriodicCoerciveHamiltonian` (`periodicMetricSubsolution_properties`). **Verdict on body:** PASS.
2. **Carrier / type:** `Set (EuclideanSpace ℝ (Fin n))`, representing $\mathcal{A} \subseteq \mathbb{T}^n$ by its $\mathbb{Z}^n$-invariant lift in $\mathbb{R}^n$ (owner decision 1 in `docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 236–239, 883). **Verdict on carrier:** PASS.
3. **Well-definedness independent of representatives:** Because every $v \in \mathrm{periodicLipschitzSubsolutions}\ H\ c$ satisfies `IsPeriodic v`, `periodicMetricSubsolution H c x (y + k) = periodicMetricSubsolution H c x y` identically for all $k \in \mathbb{Z}^n$ (even without assuming $H$ is periodic). Consequently $y \in \mathrm{projectedAubrySet}\ H\ c \iff y + k \in \mathrm{projectedAubrySet}\ H\ c$ unconditionally. **Verdict on representative independence:** PASS.
4. **Exact characterization:** Under `IsPeriodicCoerciveHamiltonian H` and `IsCellConstant H 0 c` ($c = \overline{H}(0)$), `periodicMetricSubsolution H c x y` computes the exact supremum $S(x, y)$, which is continuous and $\mathbb{Z}^n$-periodic in $x$, so $y \in \mathrm{projectedAubrySet}\ H\ c$ holds if and only if $[y] \in \mathcal{A}$ in Definition 7.32. **Verdict on characterization:** PASS.
5. **Arbitrary choice / junk values:** Pure set comprehension with no `Classical.choose` or `Classical.epsilon`. It invokes `periodicMetricSubsolution`, whose `Real.sSup` returns the fallback `0` if $c < \overline{H}(0)$ (empty class) or if $H$ is non-coercive; at $c = \overline{H}(0)$ under `IsPeriodicCoerciveHamiltonian H`, the fallback is never triggered, and even for $c \ne \overline{H}(0)$ under coercivity no constant function is a cell solution unless $c = \overline{H}(0)$, so `projectedAubrySet H c` cannot falsely include points via constant `0`. Both docstring and note document this cleanly. **Verdict on arbitrary choice:** PASS.

## Edge cases and note consistency

- For $n = 0$, $\mathbb{R}^0 = \{0\}$ and `projectedAubrySet H c = {0}` when $c = H\ 0\ 0$.
- `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set.md` prose, metadata, and `## Fidelity` accurately match the Lean definition and Tran's Definition 7.32.

Verdict: PASS

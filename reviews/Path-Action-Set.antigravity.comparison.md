# Fidelity audit: `Path-Action-Set`

- **Note:** `vault/PDEBase/HamiltonJacobi/Path-Action-Set.md`
- **Declaration:** `PDEBase.HamiltonJacobi.pathActionSet` (`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:44–50`)
- **Challenge:** none (library specification definition in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter2-HJ.tex`, the path-action sets in Theorem 2.47 (lines 1719–1727, $K = \{0\}$), Corollary 2.48 (lines 1812–1826, with $L = \tfrac{1}{4}\lvert v \rvert^2 + V(x)^2$), and Theorem 2.53 (lines 1960–1969)
- **Misprints checked:** `paper_registry/misprints/Tran2021.md` (no misprint concerns the definition of `pathActionSet` itself)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `252764fb5e2bc8bb5f001d118eddfccc7f936acf1223541ead972bcc21104c74`
- **Date:** 2026-12-13

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/books/Tran2021/chapter2-HJ.tex`, Section 2.7 (lines 1719–1727, 1812–1826, 1960–1969):
- Given ambient Euclidean space $\mathbb{R}^n$, a Lagrangian $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, a constant level $\mu \in \mathbb{R}$, a starting set $K \subset \mathbb{R}^n$ ($K = \{0\}$ in Theorem 2.47 and Corollary 2.48; general closed $K$ in Theorem 2.53), and a target point $x \in \mathbb{R}^n$, the action set whose infimum gives the representation formula is
  $$\left\{ \int_0^t \bigl(L(\gamma(s), \gamma'(s)) + \mu\bigr)\,ds : t > 0,\ \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n),\ \gamma(0) \in K,\ \gamma(t) = x \right\}.$$

## Binder and hypothesis table

Every binder of `PDEBase.HamiltonJacobi.pathActionSet` (`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:44–50`; no project-defined structures appear in the binders):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `L` | `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Lagrangian $L(y, v)$ (lines 1724, 1965). |
| `μ` | `(μ : ℝ)` | source | Energy level $\mu \in \mathbb{R}$ added to $L$ in the integrand (lines 1724, 1965). |
| `K` | `(K : Set (EuclideanSpace ℝ (Fin n)))` | source | Starting set $K \subseteq \mathbb{R}^n$ ($\{0\}$ in Theorem 2.47 / Corollary 2.48, general $K$ in Theorem 2.53). |
| `x` | `(x : EuclideanSpace ℝ (Fin n))` | source | Target point $x \in \mathbb{R}^n$ (lines 1725, 1967). |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `{A | ∃ t : ℝ, 0 < t ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), AbsolutelyContinuousOnInterval γ 0 t ∧ γ 0 ∈ K ∧ γ t = x ∧ IntervalIntegrable (fun s => L (γ s) (deriv γ s)) volume 0 t ∧ A = ∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + μ)}`.
   - Matches Tran's action sets in Theorems 2.47, 2.53, and Corollary 2.48. Requiring `IntervalIntegrable (fun s => L (γ s) (deriv γ s)) volume 0 t` guarantees `s ↦ L (γ s) (deriv γ s) + μ` is genuinely integrable on `[0, t]` and omits only paths whose classical action is $+\infty$ whenever $L$ is bounded below (explicitly disclosed and justified in `## Statement` and `## Fidelity` item 2).
2. **Carrier / type — PASS:**
   - Returns `Set ℝ`, matching the set of finite real actions whose greatest lower bound is taken in the theorems.
3. **Well-defined independently of representatives — PASS:**
   - Direct set comprehension on `L`, `μ`, `K`, `x`; no quotient representatives are used.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of the set of finite-action admissible trajectories in Section 2.7.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - Uses no `Classical.choose`, no `sInf`, and no division.
   - `IntervalIntegrable` prevents Bochner's junk value `0` on non-integrable integrands from entering the set and falsely lowering the infimum.
   - Because `γ` is `AbsolutelyContinuousOnInterval` on `[0, t]` into finite-dimensional `EuclideanSpace ℝ (Fin n)`, `γ` is differentiable a.e. on `[0, t]`; Lean's `deriv γ s = 0` fallback occurs only on a null set and affects neither `IntervalIntegrable` nor the integral (explicitly disclosed in `## Statement` line 18).

## Vault note and mechanical `mfg.py coherence` check

- `vault/PDEBase/HamiltonJacobi/Path-Action-Set.md` matches the Lean definition and Tran's source accurately and discloses both the `IntervalIntegrable` guard and the null-set derivative convention.
- `python3 tools/mfg.py coherence` reports `coherence: 1400 notes, 0 problems` with zero mechanical warnings on `Path-Action-Set`.

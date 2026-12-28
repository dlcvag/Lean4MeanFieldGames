# Fidelity comparison: Bounded-Variation

Auditor: antigravity (`antigravity-audit-1`). Date: 2026-11-10. Independent fidelity audit.

Fingerprint taken before reading the note or Lean: `82b52773077596b4d039533c9aec8568fde9b1594e6b203666adb1f44d14099b`.

## Source premises and quantifiers reconstructed before reading the note or Lean

Source: Evans and Gariepy (2015), *Measure Theory and Fine Properties of Functions*, Revised Edition, Chapter 5, Section 5.1 ("Definitions, structure theorem"), printed pp. 193–196 (PDF pp. 209–212).

- **Standing setting (p. 193)**: $U \subseteq \mathbb{R}^n$ is an open subset of $\mathbb{R}^n$ equipped with $n$-dimensional Lebesgue measure $\mathcal{L}^n$ and the Euclidean norm $|\cdot|$.
- **Definition 5.1(i) (p. 194)**: A function $f \in L^1(U)$ has bounded variation in $U$ ($f \in BV(U)$) if
  $$\sup\left\{\int_U f\,\operatorname{div}\phi\,dx \;\middle|\; \phi \in C_c^1(U; \mathbb{R}^n),\; |\phi| \le 1\right\} < \infty.$$
- **Remark (i) (p. 194)**: Functions in $BV(U)$ agreeing $\mathcal{L}^n$-a.e. are not identified as equivalence classes.
- **Theorem 5.1 / Notation (pp. 194–196)**: For $f \in BV(U)$, the total variation $\|Df\|(U)$ of the structure measure equals the variational supremum $\sup\{\int_U f\,\operatorname{div}\phi\,dx \mid \phi \in C_c^1(U; \mathbb{R}^n),\; |\phi| \le 1\} < \infty$.

## Binder and hypothesis classification

The note covers `AnalysisBase.BoundedVariation.E`, `AnalysisBase.BoundedVariation.coordDeriv`, `AnalysisBase.BoundedVariation.div`, `AnalysisBase.BoundedVariation.UnitField`, `AnalysisBase.BoundedVariation.variation`, and `AnalysisBase.BoundedVariation.MemBV` in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean` (lines 23–54).

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `d : ℕ` | typing | Euclidean dimension $n$, indexing `E d := EuclideanSpace ℝ (Fin d)`. |
| `f : E d → ℝ` (in `coordDeriv`) | typing | Scalar function differentiated in direction $i$. |
| `i : Fin d` (in `coordDeriv`) | source | Coordinate index $i \in \{1, \dots, d\}$. |
| `x : E d` (in `coordDeriv`, `div`) | typing | Evaluation point in $\mathbb{R}^d$. |
| `φ : E d → E d` (in `div`) | typing | Vector field whose Euclidean divergence is taken. |
| `Ω : Set (E d)` | source | Domain subset $U \subseteq \mathbb{R}^d$. Openness (`IsOpen Ω`) is omitted from the predicate and placed on theorems using it, per `SPEC_CHANGES` (3 November 2026, Decision D4). |
| `u : E d → ℝ` | source | Unquotiented scalar function on $\mathbb{R}^d$ restricted to $\Omega$, matching $f : U \to \mathbb{R}$ in Evans–Gariepy Remark (i) (p. 194). |
| `UnitField.val : E d → E d` | typing | Underlying vector test field $\phi : \mathbb{R}^d \to \mathbb{R}^d$. |
| `UnitField.regular : ContDiff ℝ 1 val` | source | $C^1$ regularity of $\phi \in C_c^1(U; \mathbb{R}^n)$. |
| `UnitField.compact : HasCompactSupport val` | source | Compactness of $\operatorname{supp}(\phi)$ in $\mathbb{R}^d$. |
| `UnitField.inside : tsupport val ⊆ Ω` | source | Topological support $\overline{\{x \mid \phi(x) \ne 0\}} \subseteq \Omega$, matching $\phi \in C_c^1(U; \mathbb{R}^n)$ extended by zero outside $U$. |
| `UnitField.bound : ∀ x, ‖val x‖ ≤ 1` | source | Pointwise Euclidean norm bound $|\phi(x)| \le 1$ on `E d = EuclideanSpace ℝ (Fin d)`. |
| `Integrable u (volume.restrict Ω)` (in `MemBV`) | source | $u \in L^1(\Omega)$ with respect to Lebesgue measure (Definition 5.1(i), p. 194). |
| `variation Ω u < ⊤` (in `MemBV`) | source | Finiteness of the variational supremum $\sup_\phi \int_\Omega u \operatorname{div}\phi\,dx < \infty$ (Definition 5.1(i), p. 194). |

## Source against note; note against Lean

- **Source vs. note**: The note accurately reproduces Evans–Gariepy's Definition 5.1(i) of isotropic bounded variation on Euclidean space, using `EuclideanSpace ℝ (Fin d)` so `‖φ x‖ ≤ 1` is the $\ell^2$ Euclidean norm rather than the sup norm on `Fin d → ℝ`, and documents the representation choices recorded in `SPEC_CHANGES.md` (3 November 2026, Decision D4).
- **Note vs. Lean**: The note's LaTeX formulas and prose match `E`, `coordDeriv`, `div`, `UnitField`, `variation`, and `MemBV` in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean` line for line.

## Five-point definition audit, junk values, and vacuity

1. **Body**: **PASS**. `UnitField`, `variation`, and `MemBV` accurately encode $C_c^1(\Omega; \mathbb{R}^d)$ vector fields with Euclidean norm at most $1$, the extended nonnegative supremum $\sup_\phi \int_\Omega u \operatorname{div}\phi\,dx \in [0, \infty]$, and membership in $BV(\Omega)$ as $u \in L^1(\Omega)$ with finite variation.
2. **Carrier / type**: **PASS**. `E d := EuclideanSpace ℝ (Fin d)` carries the Euclidean $\ell^2$ norm and Lebesgue measure `volume`, avoiding the known vector-valued sup-norm trap on `Fin d → ℝ`. `variation Ω u` takes values in `ℝ≥0∞`, which is a complete lattice with `⊤` so `⨆` is total without boundedness side conditions.
3. **Representative independence**: **PASS**. Following Evans–Gariepy Remark (i) (p. 194), `variation` and `MemBV` take an unquotiented function `u : E d → ℝ`, and both `Integrable u (volume.restrict Ω)` and `∫ x in Ω, u x * div φ.val x` depend on `u` only through its $\mathcal{L}^d\mathbin{\llcorner}\Omega$-a.e. equivalence class and ignore values outside $\Omega$.
4. **Characterizes what the source means**: **PASS**. For any open $\Omega \subseteq \mathbb{R}^d$, `UnitField d Ω` coincides via zero extension with $C_c^1(\Omega; \mathbb{R}^d)$ vector fields satisfying $|\phi| \le 1$. Because `0 ∈ UnitField d Ω` and $\phi \in \text{UnitField } d\,\Omega \implies -\phi \in \text{UnitField } d\,\Omega$, the set of real pairings $\int_\Omega u \operatorname{div}\phi\,dx$ is symmetric around $0$ and contains $0$, so applying `ENNReal.ofReal` inside `⨆` yields the exact nonnegative supremum in $[0, \infty]$.
5. **No arbitrary choice (`Classical.choose` or junk value)**: **PASS**. Neither `variation` nor `MemBV` uses `Classical.choose`. For every `φ : UnitField d Ω`, `φ.regular : ContDiff ℝ 1 φ.val` guarantees every coordinate `y ↦ φ.val y i` is differentiable everywhere, so `fderiv` in `coordDeriv` and `div` never evaluates at a non-differentiable point. Under `Integrable u (volume.restrict Ω)` in `MemBV Ω u`, `u * div φ.val` is always Bochner integrable on `Ω` because `div φ.val` is continuous and compactly supported (hence bounded), so the set integral never takes its junk value `0` on non-integrable data when `MemBV` is used. Non-vacuity is verified by `variation_zero`, `memBV_zero`, `variation_const`, `memBV_const`, and `memBV_one_ball` in `lean/AnalysisBase/BoundedVariation/Examples.lean`.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` reports `0 problems` and no warnings for `Bounded-Variation`. Known traps (compact support on manifolds with boundary, $(L^\infty)^*$, vector-valued sup norm vs. Euclidean norm, $L^1$ weak compactness) are all clean.

Verdict: PASS

# Fidelity comparison: `Torus-Phase-Space`

- **Note:** `vault/PDEBase/Control/Torus-Phase-Space.md`
- **Declarations:** `PDEBase.Control.TorusPhase`, `PDEBase.Control.torusPhaseLift`, `PDEBase.Control.torusPhaseProj` in `lean/PDEBase/Spec/Control/LagrangianFlow.lean` (lines 71–87)
- **Challenge:** none (`Spec/` definitions)
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications*, `literature/books/Tran2021/chapter-weakkam.tex`, Definition 7.8 (lines 327–333, where $\mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ first appears); design ruling in `docs/proposals/TRAN-CH7-STATEMENTS.md` section 1.2 and Owner decision 1 of 13 December 2026
- **Fingerprint:** `dd77ba3e99a7e031ec2758ca75ead254517c59e263ce242c942f9346c4b2d2fc`
- **Auditor:** `antigravity` (`antigravity-audit-1`), 2026-12-13

## 1. Premises from the source

Before inspecting the note and Lean declarations, Tran (2021), `chapter-weakkam.tex`, Definition 7.8 (lines 327–333) introduces Radon probability measures $\mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ on the tangent bundle / phase space of the flat unit $n$-torus $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$, with dimension $n \ge 1$ implicit and $\mathbb{R}^n$ equipped with the Euclidean norm and topology. The book identifies points of $\mathbb{T}^n$ with Euclidean representatives implicitly; the project ruling (`docs/proposals/TRAN-CH7-STATEMENTS.md` section 1.2 and Owner decision 1 of 13 December 2026) places measures on the genuine quotient torus phase space `UnitAddTorus (Fin n) × EuclideanSpace ℝ (Fin n)`, accompanied by the explicit measurable section into the half-open unit cell `(0, 1]^n × ℝ^n` and the quotient projection back.

## 2. Mechanical checks

- `python3 tools/mfg.py coherence` in the worktree reports `coherence: 1544 notes, 0 problems` (zero warnings).
- `git branch --show-current` is `statements/tran-ch7-c`; `lean/PDEBase/Spec/Control/LagrangianFlow.lean` and `vault/PDEBase/Control/Torus-Phase-Space.md` are untouched by the auditor.
- No misprint in `paper_registry/misprints/Tran2021.md` concerns these definitions.

## 3. Binder and argument classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(n : ℕ)` (in `TorusPhase`, `torusPhaseLift`, `torusPhaseProj`) | typing | Dimension $n \ge 0$ indexing `Fin n`; the book takes $n \ge 1$ implicitly ($n = 0$ yields a singleton phase space and is harmless). |
| `(q : TorusPhase n)` (in `torusPhaseLift`) | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md section 1.2 and Owner decision 1 of 13 December 2026) | Point $(q, v)$ in `UnitAddTorus (Fin n) × EuclideanSpace ℝ (Fin n)`, representing $\mathbb{T}^n \times \mathbb{R}^n$. |
| `(z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` (in `torusPhaseProj`) | source | Point $(x, v) \in \mathbb{R}^n \times \mathbb{R}^n$ in the universal cover projected to $\mathbb{T}^n \times \mathbb{R}^n$. |

## 4. Definition checks

1. **Body:** PASS. `TorusPhase n := UnitAddTorus (Fin n) × EuclideanSpace ℝ (Fin n)` defines $\mathbb{T}^n \times \mathbb{R}^n$ directly; `torusPhaseLift n q := (AnalysisBase.Domains.torusSection n q.1, q.2)` maps $(q, v)$ to $(x, v)$ with $x \in (0, 1]^n$ the half-open unit-cell representative of $q$; and `torusPhaseProj n z := (AnalysisBase.Domains.torusQuotient n z.1, z.2)` maps $(x, v)$ to $([x], v)$. All three match the note's Statement verbatim, and `torusPhaseProj n (torusPhaseLift n q) = q` holds identically.
2. **Carrier and type:** PASS. `TorusPhase n : Type` is the product of Mathlib's unit $n$-torus `UnitAddTorus (Fin n)` (compact, metrizable, second-countable) and `EuclideanSpace ℝ (Fin n)` (Polish, second-countable), so `TorusPhase n` is a Polish space whose product Borel σ-algebra matches its topological Borel σ-algebra and supports the Radon probability measures of Tran's $\mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$. `torusPhaseLift` and `torusPhaseProj` have the exact matching domain and codomain types.
3. **Well-defined independently of representatives:** PASS. `TorusPhase n` is an intrinsic quotient type, and `torusPhaseProj n` is $\mathbb{Z}^n$-invariant in position since `torusQuotient n (x + k) = torusQuotient n x` for every $k \in \mathbb{Z}^n$. `torusPhaseLift n` is well-defined as a map on the quotient `UnitAddTorus (Fin n)` via Mathlib's measurable equivalence `UnitAddTorus.measurableEquivPiIoc 0`, which picks the unique representative in `(0, 1]^n` for each coset; the note explicitly discloses that `torusPhaseLift` fixes the `(0, 1]^n` representative (making it measurable, and discontinuous for $n \ge 1$, continuous for $n = 0$), while downstream uses with $\mathbb{Z}^n$-periodic functions do not depend on the cell choice.
4. **Characterizes what the source means:** PASS. Captures Tran's $\mathbb{T}^n \times \mathbb{R}^n$ (Definition 7.8, lines 327–333) faithfully, ensuring that minimizing flow-invariant probability measures exist (e.g., $\operatorname{Haar}_{\mathbb{T}^n} \otimes \delta_V$ for $L(x, v) = \frac{1}{2}\lVert v - V\rVert^2$, whereas no minimizing flow-invariant probability exists on $\mathbb{R}^n \times \mathbb{R}^n$ for $V \ne 0$), and supplies the covering projection and measurable section linking periodic Euclidean functions and lifted sets (`Mather-Set`) to the torus phase space.
5. **Arbitrary choice / junk values:** PASS. None of the three definitions uses `Classical.choose`, fallback conditionals, or junk values; the fundamental domain $(0, 1]^n$ in `torusPhaseLift` is explicitly specified via `AnalysisBase.Domains.torusSection` and documented in the note.

## 5. Note and cross-reference fidelity

The note's front matter (`type: "definition"`, `lean: ["PDEBase.Control.TorusPhase", "PDEBase.Control.torusPhaseLift", "PDEBase.Control.torusPhaseProj"]`, `sources: ["tranHamiltonJacobiEquationsTheory2021"]`, `authored_by: ["claude"]`), Statement (including the exact $n \ge 1$ vs. $n = 0$ discontinuity distinction and the links to `[[Smooth-Periodic-Function]]` and `[[Torus-Measure]]`), Why it matters (including the mathematically accurate $L(x, v) = \frac{1}{2}\lVert v - V\rVert^2$ example), and Fidelity sections all match the Lean definitions and Tran (2021).

Verdict: PASS

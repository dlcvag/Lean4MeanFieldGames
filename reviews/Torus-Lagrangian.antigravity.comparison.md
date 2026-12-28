# Fidelity comparison: `Torus-Lagrangian`

- **Note:** `vault/PDEBase/Control/Torus-Lagrangian.md`
- **Declaration:** `PDEBase.Control.torusLagrangian` in `lean/PDEBase/Spec/Control/LagrangianFlow.lean` (lines 91–93)
- **Challenge:** none (`Spec/` definition)
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications*, `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.9 (lines 337–343, `eq: H bar at 0 Mather`) and standing assumptions `eq: L weak KAM`; design ruling in `docs/proposals/TRAN-CH7-STATEMENTS.md` section 1.2 and Owner decision 1 of 13 December 2026
- **Fingerprint:** `11765b86029329fc74333e7ea7e955714f9f11200da556a567615dab0f7c9b7e`
- **Auditor:** `antigravity` (`antigravity-audit-1`), 2026-12-13

## 1. Mechanical checks

- `python3 tools/mfg.py coherence` in the worktree reports `coherence: 1544 notes, 0 problems` (zero warnings).
- `git branch --show-current` is `statements/tran-ch7-c`; `lean/PDEBase/Spec/Control/LagrangianFlow.lean` and `vault/PDEBase/Control/Torus-Lagrangian.md` are untouched by the auditor.
- No misprint in `paper_registry/misprints/Tran2021.md` concerns this definition.

## 2. Binder and argument classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | typing | Dimension $n \ge 0$ indexing `Fin n`; the book takes $n \ge 1$ implicitly ($n = 0$ is harmless and degenerate). |
| `L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | source | Curried Euclidean representation of the Lagrangian $L(x, v)$ on $\mathbb{R}^n \times \mathbb{R}^n$; $\mathbb{Z}^n$-periodicity in $x$ is kept outside the definition and assumed by every theorem that integrates `torusLagrangian L`. |
| `q : TorusPhase n` | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md section 1.2 and Owner decision 1 of 13 December 2026) | Point $(q, v)$ in `UnitAddTorus (Fin n) × EuclideanSpace ℝ (Fin n)`, representing $\mathbb{T}^n \times \mathbb{R}^n$. |

## 3. Definition checks

1. **Body:** PASS. `torusLagrangian L q := L (AnalysisBase.Domains.torusSection n q.1) q.2` evaluates `L` at `(x, v)`, where `x = torusSection n q.1` is the representative of `q.1 ∈ UnitAddTorus (Fin n)` in the half-open unit cell `(0, 1]^n` and `v = q.2`. This matches the note's Statement verbatim and provides the integrand `L(x, v)` on $\mathbb{T}^n \times \mathbb{R}^n$ used in Theorem 7.9 (lines 337–343) and Theorem 7.18.
2. **Carrier and type:** PASS. Maps a curried Lagrangian `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` and a phase-space point `q : TorusPhase n` to `ℝ`, matching `AnalysisBase.Domains.SmoothPeriodic.toTorus` and the ruled torus phase-space representation (`docs/proposals/TRAN-CH7-STATEMENTS.md` section 1.2, Owner decision 1).
3. **Well-defined independently of representatives:** PASS. `AnalysisBase.Domains.torusSection n` is defined via Mathlib's measurable equivalence `UnitAddTorus.measurableEquivPiIoc 0`, which assigns to each coset `q.1 ∈ UnitAddTorus (Fin n)` its unique representative in `(0, 1]^n`, so `torusLagrangian` is well-defined on the quotient. Whenever `L` is $\mathbb{Z}^n$-periodic in position (in particular under `IsPeriodicTonelli L θ`), any two lifts $x, x' \in \mathbb{R}^n$ of `q.1` differ by an integer lattice vector $k \in \mathbb{Z}^n$, so $L(x, v) = L(x', v) = \operatorname{torusLagrangian}\ L\ (q.1, v)$ is completely independent of the choice of fundamental domain. For non-periodic `L`, the value depends on `(0, 1]^n`, which the note's Statement and Fidelity sections state explicitly, and no theorem applies `torusLagrangian` without periodicity.
4. **Characterizes what the source means:** PASS. Tran (2021) integrates a $\mathbb{Z}^n$-periodic $C^2$ Lagrangian $L(x, v)$ over $\mathbb{T}^n \times \mathbb{R}^n$ against probability measures $\mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ in Theorem 7.9 (`eq: H bar at 0 Mather`) and Theorem 7.18. Since periodic Lagrangians are formalized on $\mathbb{R}^n \times \mathbb{R}^n$ (`IsPeriodicTonelli`), evaluating `L` via `torusSection n` yields the exact induced function on `TorusPhase n`, which is continuous (hence Borel measurable) whenever `L` is continuous and $\mathbb{Z}^n$-periodic.
5. **Arbitrary choice / junk values:** PASS. There is no `Classical.choose`, no conditional fallback, and no junk value. For the free Lagrangian $L(x, v) = \frac{1}{2} \lVert v \rVert^2$, `torusLagrangian L (q, v) = (1/2) \lVert v \rVert^2`, confirming non-vacuity and agreement with the book.

## 4. Note and cross-reference fidelity

The note's front matter (`type: "definition"`, `lean: ["PDEBase.Control.torusLagrangian"]`, `sources: ["tranHamiltonJacobiEquationsTheory2021"]`, `authored_by: ["claude"]`), Statement, Why it matters, and Fidelity sections accurately describe `PDEBase.Control.torusLagrangian`, its dependence on `(0, 1]^n` for non-periodic `L`, its continuity and agreement with Tran's $L(x, v)$ for periodic `L`, and its role in Theorems 7.9 and 7.18.

Verdict: PASS

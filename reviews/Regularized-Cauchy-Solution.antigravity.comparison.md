# Fidelity audit: `Regularized-Cauchy-Solution`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Regularized-Cauchy-Solution.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsRegularizedCauchySolution` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:99-103`)
- **Challenge:** none (library specification definition in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex`, problems `eq:C1` and `eq:C2` (lines 1193–1205) and Remark 7.27 (lines 1329–1333)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `288954a405c702f09d71cb0ca3b4ad0dff31d929bc0a6fa226aa94df2095cd31`
- **Date:** 2026-12-13

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.2 (lines 1193–1205, 1329–1333):
- For $\varepsilon > 0$ and a given $\mathbb{Z}^n$-periodic initial datum $g$ ($u^{\varepsilon^4}$ in `eq:C1`, $u$ in `eq:C2`), Tran considers classical (smooth) $\mathbb{Z}^n$-periodic solutions $w^\varepsilon$ of the regularized Cauchy problem
  $$\varepsilon w^\varepsilon_t + H(x, Dw^\varepsilon) = \varepsilon^4 \Delta w^\varepsilon \quad \text{in } \mathbb{T}^n \times (0, 1), \qquad w^\varepsilon(\cdot, 0) = g.$$
- Estimates and solutions are used on the compact time interval $\mathbb{T}^n \times [0, 1]$ (Remark 7.27, Lemma 7.25, Lemma 7.26).

## Binder and parameter table

Every binder of `PDEBase.HamiltonJacobi.IsRegularizedCauchySolution` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:99-103`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Static Hamiltonian $H(x, p)$ (`eq:C1` / `eq:C2`, lines 1195, 1202). |
| `(ε : ℝ)` | `source` | Viscosity parameter $\varepsilon$ (totalized outside $\varepsilon > 0$; $\varepsilon = 0$ degeneracy disclosed in `## Statement`). |
| `(g : EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Initial datum $g$ (`u^{ε⁴}` in `eq:C1`, `u` in `eq:C2`). |
| `(w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)` | `source` | Candidate solution $w(x, t)$ (`chapter-weakkam.tex`, lines 1195, 1202). |

## Separate definition verdicts

1. **Body — PASS:**
   `PDEBase.Parabolic.IsViscousHJSolutionL (ε ^ 3) 0 (fun x p => ε⁻¹ * H x p) 1 w ∧ (∀ t ∈ Icc (0 : ℝ) 1, IsPeriodic (fun x => w (x, t))) ∧ ∀ x, w (x, 0) = g x`.
   Unfolding `IsViscousHJSolutionL` (`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:132-145`) requires:
   - `C²` in $x$ and `C¹` in $t$ on `univ ×ˢ Ioc 0 1`, continuous on `univ ×ˢ Icc 0 1`, uniformly bounded on `univ ×ˢ Icc 0 1` with uniformly bounded spatial gradient on `univ ×ˢ Ioc 0 1`;
   - PDE `derivWithin (fun s => w (x, s)) (Ioc 0 1) t - ε ^ 3 * Δw (x, t) + ε⁻¹ * H x (Dw (x, t)) = 0` on `univ ×ˢ Ioc 0 1`;
   - Spatial $\mathbb{Z}^n$-periodicity on `Icc 0 1` and initial value `w (x, 0) = g x`.
   For $\varepsilon > 0$ (indeed any $\varepsilon \ne 0$), multiplying by $\varepsilon$ gives $\varepsilon w_t + H(x, Dw) = \varepsilon^4 \Delta w$ identically on $\mathbb{R}^n \times (0, 1]$.
2. **Carrier / type — PASS:**
   `Prop` predicate on `(H, ε, g, w)` lifting torus functions to $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$, constraining `w` only on `ℝⁿ × [0, 1]`.
3. **Well-defined independently of representatives — PASS:**
   Direct Euclidean predicate with explicit spatial periodicity `∀ t ∈ Icc 0 1, IsPeriodic (fun x => w (x, t))`; no quotient representatives involved.
4. **Characterizes what the source means — PASS:**
   For $\varepsilon > 0$, faithfully characterizes bounded-gradient classical periodic solutions of `eq:C1` and `eq:C2` on `𝕋ⁿ × [0, 1]` (evaluating the PDE on `(0, 1]` with one-sided left time derivative at `t = 1`, matching Tran's smooth-up-to-`t=1` solution and `[0, 1]` bounds). Transparently discloses the $\varepsilon = 0$ degeneracy (`0⁻¹ = 0`) in `## Statement` line 24.
5. **Dependence on arbitrary choice / junk values — PASS:**
   No `Classical.choose` is used. Values of `w` outside `ℝⁿ × [0, 1]` are ignored (`derivWithin` uses `Ioc 0 1`); classical `C²`/`C¹` regularity on `(0, 1]` ensures all spatial/time derivatives are genuine; the $\varepsilon = 0$ `0⁻¹ = 0` junk behavior is explicitly disclosed in `## Statement`, and all downstream targets assume `0 < ε`.

## Vault note and mechanical `mfg.py coherence` check

- `vault/PDEBase/HamiltonJacobi/Regularized-Cauchy-Solution.md` matches the Lean definition accurately and discloses both the division-by-$\varepsilon$ convention at $\varepsilon = 0$ and the restriction to `[0, 1]` (minor non-blocking line offset in `## Fidelity` item 1: cites lines `1186–1201` vs actual lines `1193–1205` in `chapter-weakkam.tex`).
- `python3 tools/mfg.py coherence` reports `coherence: 1531 notes, 0 problems` with zero mechanical warnings on `Regularized-Cauchy-Solution`.

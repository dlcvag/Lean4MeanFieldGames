# Fidelity audit: `Viscous-Cell-Solution`

- **Note:** `vault/PDEBase/HamiltonJacobi/Viscous-Cell-Solution.md` (`Viscous-Cell-Solution`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsViscousCellSolution` in `lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:53-59`
- **Challenge:** none (`Spec/` definition)
- **Fingerprint:** `ae00b11f01548ed8c5afb861e069f15a633450e69977f2e46a54630be70b661b`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, lines 938–960 (`eq: cell 0 ep` at lines 941–943; unknowns $(u^\varepsilon, \overline{H}^\varepsilon(0)) \in C(\mathbb{T}^n) \times \mathbb{R}$ at line 944)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Exact Lean signature and body

```lean
def IsViscousCellSolution {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (ε c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ IsPeriodic u ∧
    ∀ x, H x (gradient u x) =
      ε * (∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)) + c
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $n$ of $\mathbb{T}^n$ (lifted to $\mathbb{R}^n$). |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Hamiltonian $H(x, p)$ in `eq: cell 0 ep`. |
| `(ε : ℝ)` | `source` | Viscosity parameter $\varepsilon$ in `eq: cell 0 ep` (positivity $\varepsilon > 0$ is imposed by theorems using this predicate, not needed to define the PDE identity). |
| `(c : ℝ)` | `source` | Effective constant $c = \overline{H}^\varepsilon(0)$ in `eq: cell 0 ep`. |
| `(u : EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Candidate periodic cell-problem solution $u^\varepsilon$. |

## Definition verdicts

1. **Body:** `ContDiff ℝ 2 u ∧ IsPeriodic u ∧ ∀ x, H x (gradient u x) = ε * (∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) + c` matches `eq: cell 0 ep` (`chapter-weakkam.tex:941-943`, $H(x, Du^\varepsilon(x)) = \varepsilon \Delta u^\varepsilon(x) + \overline{H}^\varepsilon(0)$ in $\mathbb{T}^n$) verbatim under owner decision 7 (`docs/proposals/TRAN-CH7-STATEMENTS.md:329-332, 889`) and finding `TRAN-THM-7-22-SOLUTION-NOTION` (`paper_registry/Tran2021.toml:130-135`), which settles classical $C^2$ periodic solutions because Tran writes $u^\varepsilon \in C(\mathbb{T}^n)$ without naming a second-order solution notion and immediately asserts smoothness. PASS.
2. **Carrier / type:** `Prop` predicate on `(H, ε, c, u)` over `EuclideanSpace ℝ (Fin n)` with explicit $\mathbb{Z}^n$-periodicity `IsPeriodic u`, matching the project's standard periodic lift of $\mathbb{T}^n$. PASS.
3. **Well-defined independently of representatives:** Direct predicate on functions on `EuclideanSpace ℝ (Fin n)` with explicit `IsPeriodic u`; no quotient representatives are chosen. PASS.
4. **Characterizes what the source means:** Faithfully characterizes classical $C^2$ periodic solutions of the viscous cell problem `eq: cell 0 ep`. Non-vacuous / satisfiable: e.g. for $H(x, p) = \lVert p \rVert^2$, $u \equiv 0$, $c = 0$, and any $\varepsilon \in \mathbb{R}$, $u$ is $C^2$, $\mathbb{Z}^n$-periodic, has zero gradient and zero Laplacian, and satisfies $0 = \varepsilon \cdot 0 + 0$; also populated for periodic Tonelli Hamiltonians by `Viscous-Cell-Problem-Properties`. PASS.
5. **Arbitrary choice / junk values:** No `Classical.choose` or arbitrary witness selection. Because `ContDiff ℝ 2 u` is part of the predicate, both `gradient u` and the second partial derivatives `fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)` are genuine derivatives everywhere, so Lean's zero-fallback values for `fderiv`/`gradient` cannot trigger. PASS.

## Note and coherence checks

- `vault/PDEBase/HamiltonJacobi/Viscous-Cell-Solution.md` accurately states the definition, cites owner decision 7 and `TRAN-THM-7-22-SOLUTION-NOTION`, and has no blocking discrepancy (non-blocking observation: `## Fidelity` item 1 cites lines 932 / 934–935 of `chapter-weakkam.tex`, whereas `eq: cell 0 ep` and its unknowns appear at lines 941–944 — a minor 9-line offset).
- `python3 tools/mfg.py coherence`: verified `1531 notes, 0 problems`.

Verdict: PASS
